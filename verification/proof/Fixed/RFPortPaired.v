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
From NutFixed Require Import RFPortJoint RFPortStorage RFPortIMC.
From NutFixed Require Import RFPortLogical.
Module RFPaired.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Lemma from_lane choices initial xs states prev past origin l :
 logged choices initial xs states (prev::past) ->
 owner past = Some origin ->
 Store.acc 8279%num prev = from_nat 3 (code l) ->
 low 64 (Store.acc 8425%num prev) = low 64 (Store.acc (commit_port l) origin).
Proof.
 move=> Log Owner Select.
 have Spec := List.Forall_inv (recorded _ _ _ _ _ Log).
 have Current := proj1 (proj1 (captured_history _ _ _ _ _ Log)).
 rewrite (Spec l Select) (Current _ Owner l) -!P.fit_uint_low.
 by rewrite !P.fit_idempotent.
Qed.
Lemma from_alu choices initial xs states prev past origin :
 logged choices initial xs states (prev::past) ->
 owner past = Some origin ->
 Store.acc 8279%num prev = from_nat 3 0 ->
 exists phase old sample final (v:edge_view choices phase old sample final),
 origin = lane_store v /\ low 64 (Store.acc 8425%num prev) = low 64 (Store.acc 76393%num origin).
Proof.
 move=> Log Owner Select.
 have Data := from_lane _ _ _ _ _ _ _ AluLane Log Owner Select.
 have [ys [prior History]] := RFProduct.suffix _ _ _ _ _ Log [::prev] past Logic.eq_refl.
 clear Log. revert ys prior History Owner.
 induction past as [|s tail IH]; move=> ys prior History Owner; first discriminate.
 have [p [before [sample [v [Rest [Eq _]]]]]] := RFProduct.peel _ _ _ _ _ _ History.
 cbn [owner] in Owner.
 destruct (is_zero (Store.acc 8856%num s)); first exact (IH _ _ Rest Owner).
 have Same := Some_inj Owner. subst s.
 exists (F.Cycle (size p)), before, sample, prior, v. split; first exact (Logic.eq_sym Same).
 have Wire := path_value (RFStorage.snapshot v) _ _ _ _ RFLogical.route.
 rewrite Data -Same. cbn [commit_port]. unfold lane_store.
 by rewrite Wire -!P.fit_uint_low P.fit_idempotent.
Qed.
Section Family.
Context {K:Type} (output:K->VarOrder.T) (tag:K->nat) (operands:K->Store.t->Store.t->Prop).
Inductive accepts e s prev past : Prop :=
 | commit k origin :
   selected e s = Some (output k) -> wrote (index e) prev = true ->
   owner past = Some origin -> Store.acc 8279%num prev = from_nat 3 0 ->
   Store.acc 76115%num origin = from_nat 7 (tag k) ->
   operands k s origin -> accepts e s prev past.
Theorem checked :
 (forall choices phase0 old0 sample0 states0 phase1 old1 sample1 states1
    (dut:edge_view choices phase0 old0 sample0 states0)
    (reference:edge_view choices phase1 old1 sample1 states1) k,
    Store.acc 76115%num (lane_store dut) = from_nat 7 (tag k) ->
    operands k (lane_store reference) (lane_store dut) ->
    low 64 (Store.acc (output k) (lane_store reference)) =
    low 64 (Store.acc 76393%num (lane_store dut))) ->
 RFJoint.proved accepts.
Proof.
 move=> Local choices initial xs states e prev past phase sample final v Log Event.
 destruct Event as [k origin Sel Hit Own Unit Op Data].
 have [p [old [i [st [d [Eq Wire]]]]]] := from_alu _ _ _ _ _ _ _ Log Own Unit.
 subst origin. rewrite ref_select Sel local_write Hit Wire.
 exact (Local _ _ _ _ _ _ _ _ _ d v k Op Data).
Qed.
End Family.
End RFPaired.
