From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutUpdated Require Import CSRPortReserved CSRPortALU CSRPortData CSRPortArithmetic CSRPortDecode CSRPortSilent CSRPortTrapLogic.
Module CSRPortGuardPolicy.
Import CSRPortALU.CSRPortALU CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortReserved.CSRPortReserved CSRPortArithmetic.CSRPortArithmetic CSRPortTrapLogic.CSRPortTrapLogic.
(* Match control flow and source operands before the write-data ALU.
   The reference decode tests the instruction's opcode and funct3.
   Valid, legality, CSR presence and write suppression are control inputs. *)
Inductive command := Software (req:request) | Trap (source:bits).
Inductive region := EPC | VEC | IRQ | EXC.
Definition candidate (r:region) prior cmd :=
 match cmd with
 | Trap x => x
 | Software req =>
   let x := data req in
   match r with
   | EPC | VEC => x
   | IRQ => direct irq_mask irq_keep prior x
   | EXC => direct exc_mask exc_keep prior x
   end
 end.
Definition reference (r:region) prior cmd :=
 match cmd with
 | Trap x => x
 | Software req =>
   let mask := match r with EPC => epc_mask | VEC => vec_mask | IRQ => irq_mask | EXC => exc_mask end in
   merge mask prior (data req)
 end.
(* Internal obligations for software writes only. EPC and VEC must preserve
   the single bit excluded from the reference write mask. Delegation needs
   the invariant that unused bits in each old register are clear. *)
Definition permitted r d prior cmd : Prop :=
 match cmd with
 | Trap _ => True
 | Software req =>
   match r with
   | EPC => nth false prior 0 = nth false (data req) 0
   | VEC => nth false prior 1 = nth false (data req) 1
   | IRQ => inter d irq_keep = zeros 64 /\ inter prior (invert irq_mask) = zeros 64
   | EXC => inter d exc_keep = zeros 64 /\ inter prior (invert exc_mask) = zeros 64
   end
 end.
Definition retained_silent r d :=
 match r with
 | EPC | VEC => True
 | IRQ => inter d irq_keep = zeros 64 /\ inter (norm d) irq_mask = norm d
 | EXC => inter d exc_keep = zeros 64 /\ inter (norm d) exc_mask = norm d
 end.
Lemma candidate_safe r d prior cmd : size prior = 64 -> permitted r d prior cmd ->
 candidate r d cmd = reference r prior cmd.
Proof.
 move=> Wide. case: cmd => [req|pc]; last reflexivity.
 have W : size (data req) = 64 by case: req => a b c d' e f; apply width.
 destruct r; cbn [candidate reference permitted].
 - move=> H. symmetry. exact (epc_preserved _ _ Wide W H).
 - move=> H. symmetry. exact (vec_preserved _ _ Wide W H).
 - move=> [A B]. by rewrite (direct_mask _ _ _ _ A) (reference_mask _ _ _ B).
 - move=> [A B]. by rewrite (direct_mask _ _ _ _ A) (reference_mask _ _ _ B).
Qed.
Lemma candidate_silent r d req : retained_silent r d ->
 CSRPortSilent.CSRPortSilent.silent (norm d) req -> candidate r d (Software req) = norm d.
Proof.
 move=> W H. have E := CSRPortSilent.CSRPortSilent.silent_data _ _ H.
 destruct r; cbn [candidate]; rewrite E; try reflexivity;
 destruct W as [A B]; by rewrite (direct_mask _ _ _ _ A).
Qed.
Definition branch (condition:bool) (l r:option command) := if condition then l else r.
Lemma route (result_of:command -> bits) s c condition l r x y :
 condition = active s c -> option_map result_of l = x -> option_map result_of r = y ->
 option_map result_of (branch condition l r) = choose s c x y.
Proof. move=> -> <- <-. unfold branch,choose. by case: (active s c). Qed.


Import CSRPortSilent.CSRPortSilent CSRPortTrapLogic.CSRPortTrapLogic.
Definition previous (q:option Store.t) (f:Store.t -> option command) :=
 match q with None => None | Some s => f s end.
(* The two stores here are distinct evaluation results, two edges apart.
   The request slots are instruction forms and pre-ALU source operands. *)
(* A suppressed reference write is accepted for an idempotent DUT set/clear.
   The extra case checks a zero register/immediate operand and the CSR read
   at the issuing cycle. It places no condition on the resulting write bus. *)
Definition corresponds q v r old f wr :=
 (previous q f = wr /\
 match q,wr with Some x,Some cmd => permitted r (Store.acc v x) old cmd | _,_ => True end) \/
 exists (prior:Store.t) req, q = Some prior /\ f prior = Some (Software req) /\
    silent (read prior v) req /\ retained_silent r (Store.acc v prior) /\ wr = None.
Section Phase.
Variable facts : Store.t -> Prop.
Definition valid q := match q with None => True | Some s => facts s end.
Lemma effect q v f wr en bus out r old :
 valid q -> corresponds q v r old f wr ->
 (forall x, facts x -> option_map (candidate r (Store.acc v x)) (f x) = issue x en bus) ->
 (option_map (reference r old) wr = out /\ size old = 64) ->
 compatible q v en bus out.
Proof.
 move=> Good [[Same Perm]|[prior [req [Eq [Port [Silent [Stable NoneSelected]]]]]]] Issue [<- Wide].
 - left. subst wr. destruct q as [x|]; last reflexivity.
   change (issue x en bus = option_map (reference r old) (f x)).
   rewrite -(Issue x Good).
   change (match f x with Some cmd => permitted r (Store.acc v x) old cmd | None => True end) in Perm.
   case: (f x) Perm => [cmd|] //= P. by rewrite (candidate_safe _ _ _ _ Wide P).
 - subst q wr. right. exists prior. split; first reflexivity.
   split; last reflexivity.
   change (issue prior en bus = Some (read prior v)).
   rewrite -(Issue prior Good) Port. cbn [option_map].
   by rewrite (candidate_silent r (Store.acc v prior) req Stable Silent).
Qed.
End Phase.
Print Assumptions effect.
End CSRPortGuardPolicy.
