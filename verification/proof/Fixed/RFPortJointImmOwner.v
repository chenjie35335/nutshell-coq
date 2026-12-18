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
Module RFJointImmOwner.
Import CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush CSRPortOpcode.CSRPortOpcode.
Module Q:=CSRPortQueueOrigin.CSRPortQueueOrigin.
Module O:=RFJointBus.
Module A:=RFJointImmValue.
Module X:=RFPortCSRInputs.RFCSRInputs.
Module D:=CSRPortDecoderPaths.CSRPortDecoderPaths.
(* The only decode precondition is on earlier pushes capable of supplying
   this particular issued instruction. It does not fix the immediate bus. *)
Definition decoded_i issue tail :=
 forall choices start prefix prev f p packet,
 logged choices start prefix prev tail ->
 Q.pushed choices start prefix f p packet ->
 Store.acc 8978%num issue=decoded Instruction p packet ->
 Store.acc (X.kind p) packet=from_nat 4 4 /\
 extract 1 0 (Store.acc (D.word p) packet)=[::true;true].
Definition source u older :=
 A.active u /\ exists stalls issue tail,
 older=stalls++issue::tail /\ RFCSRIssue.issued older=Some issue /\
 Store.acc 8978%num issue<>zeros 64 /\
 Store.acc 19145%num u=instruction (Store.acc 8978%num issue) /\
 decoded_i issue tail.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Lemma finish (r x f b i:bits) word :
 r=A.immediate word -> x=low 64 f -> f=C.fit (Fuint 64) b ->
 b=low 64 i -> i=A.immediate word -> r=x.
Proof.
 move=> -> -> -> -> ->.
 have Trim t:low 64 (low 64 t)= low 64 t:=low_low t (leqnn 64).
 have Len:size (A.immediate word)=64 by rewrite /A.immediate size_sext size_extract.
 rewrite O.T.fit_uint_low !Trim. by rewrite -Len low_size.
Qed.
Theorem actual choices init start xs final u w newer x older :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::newer++x::older) ->
 source u older ->
 Store.acc 52564%num u=Store.acc 76116%num x.
Proof.
 move=> Init Log [Live [stalls [issue [tail [Eq [Pulse [NZ [Inst Mode]]]]]]]].
 subst older.
 have [a [b [c [d [_ [_ [r [t [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have V:=A.actual Snap ltac:(by rewrite U). rewrite U in V.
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
 have [Tag Bytes]:=Mode _ _ _ _ _ _ _ Tail Push (Fields Instruction).
 have [prefix [input [suffix [initial [after [pv [_ [_ [_ [_ [_ At]]]]]]]]]]]:=Push.
 subst packet.
 have [K [Z M]]:=RFJointImmPacket.packet (RFStorage.snapshot pv) p Tag Bytes.
 have Bypass:=RFPortCSRRight.RFCSRRight.immediate (RFStorage.snapshot iv)
   (Logic.eq_trans (Fields SrcKind) K) (Logic.eq_trans (Fields RfSrc) Z).
 have L:Store.acc 8488%num (lane_store iv)=A.immediate (Store.acc 19145%num u).
 { rewrite Inst. change (Store.acc (output Immediate) (lane_store iv)=
    A.immediate (instruction (Store.acc (output Instruction) (lane_store iv)))).
   rewrite !Fields. exact M. }
 exact (finish _ _ _ _ _ _ V Cut Fwd Bypass L).
Qed.
Print Assumptions actual.
End RFJointImmOwner.
