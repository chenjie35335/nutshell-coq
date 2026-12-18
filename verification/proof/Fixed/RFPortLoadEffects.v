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
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutFixed Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutFixed Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutFixed Require Import RFPortLoadValues RFPortLoadReference.
Module RFLSU.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary.
Lemma route : chain S.table S.base regs 64 8859%num 76392%num [::23188].
Proof. vm_compute. reflexivity. Qed.
Section Family.
Context {K:Type} (output:K->VarOrder.T) (tag:K->nat) (conditions:K->Store.t->Store.t->seq Store.t->Prop).
Inductive accepts e s prev past : Prop :=
 | commit k d stalls older :
 selected e s = Some (output k) -> wrote (index e) prev=true ->
 past=stalls++d::older -> owner past=Some d -> Store.acc 8279%num prev=from_nat 3 (code LsuLane) ->
 Store.acc 80169%num d=from_nat 7 (tag k) -> conditions k s d older ->
 accepts e s prev past.
Theorem checked :
 (forall choices initial xs states older p0 old0 i0 p1 old1 i1 states1
 (d:edge_view choices p0 old0 i0 states) (r:edge_view choices p1 old1 i1 states1) k,
 logged choices initial xs states (lane_store d::older) ->
 Store.acc 80169%num (lane_store d)=from_nat 7 (tag k) ->
 conditions k (lane_store r) (lane_store d) older ->
 Store.acc (output k) (lane_store r) = Store.acc 76392%num (lane_store d)) ->
 RFJoint.proved accepts.
Proof.
 move=> Local choices initial xs states e prev past phase sample final v Log Event.
 destruct Event as [k origin stalls older Sel Hit Eq Own Unit Op Data].
 have Wire:=RFPaired.from_lane _ _ _ _ _ _ _ LsuLane Log Own Unit.
 subst past.
 have [ys [prior History]]:=RFProduct.suffix _ _ _ _ _ Log (prev::stalls) (origin::older) Logic.eq_refl.
 have [p [old [i [d [Past [Same _]]]]]]:=RFProduct.peel _ _ _ _ _ _ History.
 subst origin.
 have Value:=Local _ _ _ _ _ _ _ _ _ _ _ _ d v k History Op Data.
 have Path:=path_value (RFStorage.snapshot d) _ _ _ _ route.
 rewrite ref_select Sel local_write Hit Wire Value. cbn [commit_port].
 unfold lane_store. by rewrite Path -!P.fit_uint_low P.fit_idempotent.
Qed.
End Family.
End RFLSU.
Module RFLoads.
Definition conditions (op:ReferenceLoads.operation) s d (_:seq Store.t) :=
 RFLoadValues.controls op d /\ RFLoadValues.inputs op s d.
Definition accepts := RFLSU.accepts ReferenceLoads.output ReferenceLoads.tag conditions.
Theorem checked : RFJoint.proved accepts.
Proof.
 apply(RFLSU.checked ReferenceLoads.output ReferenceLoads.tag conditions).
 move=>choices initial xs states older p0 old0 i0 p1 old1 i1 states1 d r op Log Function [Controls Inputs].
 exact(RFLoadValues.actual_value d r op Function Controls Inputs).
Qed.
Print Assumptions checked.
End RFLoads.
