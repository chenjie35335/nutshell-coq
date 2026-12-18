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
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortForwardOperands RFPortForwardHazard RFPortForwardIssue RFPortForwardLedger RFPortForwardSchedule RFPortCSRHistory.
From NutFixed Require Import RFPortForwardBank ForwardNodes.
From NutFixed Require Import RFPortJointBus RFPortJointImmValue RFPortJointImmPacket.
From NutFixed Require RFPortCSRRight RFPortCSRInputs CSRPortDecoderPaths CSRPortOpcode
 CSRPortQueueRead CSRPortQueuePush CSRPortQueueOrigin.
From NutFixed Require Import RFPortJointPacket RFPortJointFormat.
Module RFJointFormatOwner.
Import CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush CSRPortOpcode.CSRPortOpcode.
Module Q:=CSRPortQueueOrigin.CSRPortQueueOrigin.
Module O:=RFJointBus.
Module Y:=RFJointFormat.
Module X:=RFPortCSRInputs.RFCSRInputs.
Module D:=CSRPortDecoderPaths.CSRPortDecoderPaths.
(* Source type, register number and decode control are tied to the
   earlier packet supplying this instruction. Immediate data is derived. *)
Definition decoded_as k issue tail :=
 forall choices start prefix prev f p packet,
 logged choices start prefix prev tail ->
 Q.pushed choices start prefix f p packet ->
 Store.acc 8978%num issue=decoded Instruction p packet ->
 decoded SrcKind p packet=[::true] /\ decoded RfSrc p packet=zeros 5 /\
 RFJointPacket.path p k packet.
Definition source k u older :=
 exists stalls issue tail,
 older=stalls++issue::tail /\ RFCSRIssue.issued older=Some issue /\
 Store.acc 8978%num issue<>zeros 64 /\
 Store.acc 19145%num u=instruction (Store.acc 8978%num issue) /\
 decoded_as k issue tail.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Lemma size_word k u older : source k u older -> size (Store.acc 19145%num u)=32.
Proof. move=> [stalls [issue [tail [_ [_ [_ [-> _]]]]]]]. by rewrite /instruction O.T.fit_uint_low size_low. Qed.
Theorem actual choices init start xs final u w newer x older k :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::newer++x::older) ->
 source k u older ->
 Store.acc 76116%num x=Y.value k (Store.acc 19145%num u) /\
 exists issue, RFCSRIssue.issued older=Some issue /\ Store.acc 8488%num issue=Y.value k (Store.acc 19145%num u).
Proof.
 move=> Init Log [stalls [issue [tail [Eq [Pulse [NZ [Inst Mode]]]]]]].
 subst older.
 have [px [sx AtX]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::stalls++issue::tail) Logic.eq_refl.
 have [prior [before [sample [v [Older [EqX [st [env [VX X1]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ AtX.
 have Fwd:=RFCSRIssue.history choices start _ _ Pulse _ _ _ _ _ v Older RFCSRIssue.G.Right.
 change (Store.acc 8355%num (lane_store v)=C.fit (Fuint 64) (Store.acc 8925%num issue)) in Fwd.
 rewrite -EqX in Fwd.
 have Cut:=O.value VX false true. cbn zeta in Cut. rewrite X1 in Cut.
 change (Store.acc 76116%num x=low 64 (Store.acc 8355%num x)) in Cut.
 have [pi [si AtI]]:=RFProduct.suffix _ _ _ _ _ Older stalls (issue::tail) Logic.eq_refl.
 have [pre [pr [i [iv [Tail [EqI [sti [ti [VI I]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ AtI.
 subst issue.
 have [f [p [packet [_ [Push Fields]]]]]:=Q.provenance _ _ _ pre Init _ _ _ _ iv (O.execution _ _ _ _ _ Tail) NZ.
 have [K [Z Sel]]:=Mode _ _ _ _ _ _ _ Tail Push (Fields Instruction).
 have [prefix [input [suffix [initial [after [pv [_ [_ [_ [_ [_ At]]]]]]]]]]]:=Push.
 subst packet.
 have M:=RFJointPacket.packet (RFStorage.snapshot pv) p k Sel.
 have Bypass:=RFPortCSRRight.RFCSRRight.immediate (RFStorage.snapshot iv)
   (Logic.eq_trans (Fields SrcKind) K) (Logic.eq_trans (Fields RfSrc) Z).
 have L:Store.acc 8488%num (lane_store iv)=Y.value k (Store.acc 19145%num u).
 { rewrite Inst. change (Store.acc (output Immediate) (lane_store iv)=
    Y.value k (instruction (Store.acc (output Instruction) (lane_store iv)))).
   rewrite !Fields. exact M. }
 split; last exact (ex_intro _ (lane_store iv) (conj Pulse L)).
 by rewrite Cut Fwd Bypass L O.T.fit_uint_low !(low_low _ (leqnn 64)) -O.T.fit_uint_low (O.T.fit_at_width _ _ (Y.width _ _)).
Qed.
Print Assumptions actual.
End RFJointFormatOwner.
