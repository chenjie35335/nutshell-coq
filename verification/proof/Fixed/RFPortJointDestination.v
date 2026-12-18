From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortJointDestFull RFPortJointDestPrime RFPortJointDestBits RFPortJointBits ForwardNodes.
Module RFJointDestination.
Definition valid_row r:=
 if row_destination r is Some x then (x==19664%num) ||
    ForwardNodes.CSRRead.hit x (@Eprim_binop VarOrder.T Bcat
      (@Econst VarOrder.T (Fuint 2) [::true;false]) (@Eref VarOrder.T 52249%num))
 else true.
Lemma all_valid:all valid_row writes.
Proof. vm_compute;reflexivity. Qed.
(* Full indices may route through the shared rs1 column. Prime indices
   use the selected 3-bit slice with a fixed binary 01 prefix. *)
Definition destination s r :=
 match row_destination r with
 | Some x=>to_nat (if x==19664%num then RFJointDestFull.value s
                   else RFJointDestPrime.value s++[::true;false])
 | None=>row_fixed_destination r
 end.
Definition active s r:=all (fun id=> ~~is_zero (Store.acc id s)) (row_flags r).
Fixpoint select_for s i (rows:seq write_row) : option VarOrder.T :=
 match rows with
 | [::]=>None
 | r::tail=>if active s r && (i==destination s r) then Some (row_data r) else select_for s i tail
 end.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes RFJointDestFull.value RFJointDestPrime.value.
Section Runtime.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Hypothesis live:is_zero (Store.acc 11610%num s)=false.
Lemma routed e r:valid_row r ->
 row_active (config e) s r = active s r && (index e==destination s r).
Proof.
 unfold valid_row, row_active, active, destination.
 case:(row_destination r)=>[x|];last reflexivity.
 move/orP=>[/eqP Same|Prime].
 - subst x. rewrite eqxx. by rewrite (proj1 (proj2 (RFJointDestFull.actual snap live))).
 - case E:(x==19664%num).
   + have X:=elimT eqP E. rewrite X. by rewrite (proj1 (proj2 (RFJointDestFull.actual snap live))).
   + have P:=RFJointDestBits.prime snap _ Prime _ (RFJointDestPrime.actual snap live).
     by rewrite (proj1 (proj2 P)).
Qed.
Lemma scanned e rows:all valid_row rows ->
 RFEffect.winner (config e) s rows=select_for s (index e) rows.
Proof.
 elim:rows=>[|r tail IH];first reflexivity.
 move/andP=>[V Rest]. cbn [RFEffect.winner select_for].
 by rewrite (routed e r V) (IH Rest).
Qed.
Theorem actual e:RFLocalStep.selected e s=select_for s (index e) writes.
Proof. rewrite /RFLocalStep.selected live. exact (scanned _ _ all_valid). Qed.
End Runtime.
Print Assumptions actual.
End RFJointDestination.
