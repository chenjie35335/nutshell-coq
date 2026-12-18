From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes.
Import ReferenceTypes.
From NutUpdated Require Import RFPortCSRLogic.
Module CSRBank.
Import CSRRead.
Record row := R { tag:bits; decision:id; driver:id; data:field }.
Definition start (xs:seq row) := if xs is r::_ then Some (driver r) else None.
Fixpoint bound adr xs :=
 if xs is r::rs then
 (branch adr (tag r) (decision r) &&
  hit (driver r) (gate (ref (decision r)) (body (data r)) (mux_rhs (start rs)))) &&
 bound adr rs else true.
Fixpoint lookup (a:bits) xs :=
 if xs is r::rs then if a == target (tag r) then Some (data r) else lookup a rs else None.
Definition pick s y := if y is Some f then low 64 (field_val s f) else zeros64.
Lemma low_pick s y : low 64 (pick s y)=pick s y.
Proof. case:y=> [f|]; last reflexivity. by rewrite /pick -!T.fit_uint_low T.fit_idempotent. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem decode adr xs :
 TE.vtyp adr te=Fuint 12 -> size (Store.acc adr s) = 12 ->
 bound adr xs -> List.Forall (fun r=>valid64 te (body (data r))) xs ->
 trailing te (start xs) /\ arm_val s (start xs)=pick s (lookup (Store.acc adr s) xs).
Proof.
 move=> A B. induction xs as [|r rs IH]; first by split.
 cbn [bound]. move/andP=> [/andP [Eq Gate] Tail] Types.
 have [W Data]:=IH Tail (List.Forall_inv_tail Types).
 have [Width V]:=mux snap _ _ _ _ Gate (List.Forall_inv Types) W.
 have E:=cmp snap _ _ _ Eq A B.
 split; first exact Width.
 cbn [start arm_val lookup]. rewrite V E Data /predicate.
 case: (_ == _); first reflexivity. apply low_pick.
Qed.
End Runtime.
End CSRBank.
