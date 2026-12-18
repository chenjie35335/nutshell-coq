From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortTrapLogic CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CSRPortWindow CSRPortIRQPolicy.
Module CSRPortValuePolicy.
Import CSRPortData.CSRPortData CSRPortALU.CSRPortALU CSRPortWindow.CSRPortWindow.
(* Exception payloads use the fault address or instruction inputs, before
   their selection by the architectural tval write ports. *)
Inductive command := Software (req:request) | Fault (source:bits).
Definition candidate cmd := match cmd with Software req => data req | Fault x => x end.
Definition branch (condition:bool) (l r:option command) := if condition then l else r.
Lemma route s c condition l r x y :
 condition = active s c -> option_map candidate l = x -> option_map candidate r = y ->
 option_map candidate (branch condition l r) = choose s c x y.
Proof. move=> -> <- <-. unfold branch,choose. by case: (active s c). Qed.
Lemma through s c l r : option_map candidate (choose s c l r) =
 choose s c (option_map candidate l) (option_map candidate r).
Proof. unfold choose. by case: (active s c). Qed.
Definition previous (q:option Store.t) (f:Store.t -> option command) :=
 match q with None => None | Some s => f s end.
Definition corresponds q v f wr :=
 previous q f = wr \/
 (exists (prior:Store.t) req, q = Some prior /\ f prior = Some (Software req) /\
    CSRPortIRQPolicy.unchanged (read prior v) req /\ wr = None) \/
 (* A data-page fault can still be registered on an EX bubble.  Only
    the actual selected register's pre-edge value is a silent write. *)
 (exists prior, q = Some prior /\ f prior = Some (Fault (read prior v)) /\ wr = None).
Section Phase.
Variable facts : Store.t -> Prop.
Definition valid q := match q with None => True | Some s => facts s end.
Lemma effect q v f wr port out :
 valid q -> corresponds q v f wr ->
 (forall x, facts x -> option_map candidate (f x) = issue x port) ->
 option_map candidate wr = out ->
 compatible q v port out.
Proof.
 move=> Good Cases Issue <-.
 case:Cases=>[Same|[[prior [req [Eq [Port [Silent NoneSelected]]]]]|[prior [Eq [Port NoneSelected]]]]].
 - left. subst wr. destruct q as [x|]; last reflexivity.
   exact (Logic.eq_sym (Issue x Good)).
 - subst q wr. right. exists prior. split; first reflexivity.
   split; last reflexivity.
   change (issue prior port = Some (read prior v)).
   rewrite -(Issue prior Good) Port. cbn [option_map candidate].
   by rewrite (CSRPortIRQPolicy.unchanged_data (Store.acc v prior) req Silent).
 - subst q wr. right. exists prior. split;first reflexivity.
   split;last reflexivity.
   change (issue prior port = Some (read prior v)).
   by rewrite -(Issue prior Good) Port.
Qed.
End Phase.
Print Assumptions effect.
End CSRPortValuePolicy.
