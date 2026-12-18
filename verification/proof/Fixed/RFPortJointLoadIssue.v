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
From NutFixed Require Import RFPortJointImmOwner RFPortLoadHistoryIssue RFPortLoadHistoryOffset
 RFPortLoadReference RFPortLoadHistoryLow RFPortJointOperands RFPortJointCycle RFPortLoadISAName.
Module RFJointLoadIssue.
Import RFJointImmOwner CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Import RFLoadOffset ReferenceLoads.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Lemma immediate choices init start xs final u w newer x older :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::newer++x::older) ->
 RFJointImmOwner.source u older ->
 low 3 (Store.acc 7570%num x)=low 3 (Store.acc 52564%num u).
Proof.
 move=> Init Log [Live [stalls [issue [tail [Eq [Pulse [NZ [Inst Mode]]]]]]]].
 subst older.
 have [a [b [c [d [_ [_ [r [t [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have V:=RFJointImmValue.actual Snap ltac:(by rewrite U). rewrite U in V.
 have [px [sx AtX]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::stalls++issue::tail) Logic.eq_refl.
 have [prior [before [sample [v [Older [EqX [st [env [VX X1]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ AtX.
 have [_ [_ Low]]:=RFLoadIssue.joint _ _ _ _ _ _ _ AtX Pulse.
 have [pi [si AtI]]:=RFProduct.suffix _ _ _ _ _ Older stalls (issue::tail) Logic.eq_refl.
 have [pre [pr [i [iv [Tail [EqI [sti [ti [VI I]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ AtI.
 subst issue.
 have [f [p [packet [_ [Push Fields]]]]]:=Q.provenance _ _ _ pre Init _ _ _ _ iv (O.execution _ _ _ _ _ Tail) NZ.
 have [Tag Bytes]:=Mode _ _ _ _ _ _ _ Tail Push (Fields Instruction).
 have [prefix [input [suffix [initial [after [pv [_ [_ [_ [_ [_ At]]]]]]]]]]]:=Push.
 subst packet.
 have [K [Z M]]:=RFJointImmPacket.packet (RFStorage.snapshot pv) p Tag Bytes.
 have L:Store.acc 8488%num (lane_store iv)=RFJointImmValue.immediate (Store.acc 19145%num u).
 { rewrite Inst. change (Store.acc (CSRPortQueueRead.CSRPortQueueRead.output Immediate) (lane_store iv)=
    RFJointImmValue.immediate (CSRPortOpcode.CSRPortOpcode.instruction (Store.acc (CSRPortQueueRead.CSRPortQueueRead.output Instruction) (lane_store iv)))).
   rewrite !Fields. exact M. }
 by rewrite Low L V.
Qed.
Definition normal op := 4<=idx op.
Definition rs op:=RFLoadOffset.A.operand (row op).
Lemma node op : normal op -> CSRRead.hit (rs op) (CSRRead.ref 30773%num).
Proof. destruct op;move=>H;try discriminate H;vm_compute;reflexivity. Qed.
Lemma read {choices phase states st te} (snap:S.snapshot choices phase states st te) op :
 normal op -> base op (C.current_values st)=C.fit (Fuint 64) (Store.acc 30773%num (C.current_values st)).
Proof.
 move=>In. have [_ [_ Op]]:=includes _ _ (row_ok op).
 have Ty:=RFLoadOffset.A.Types.typed snap (RFLoadOffset.A.operand (row op)) ltac:(rewrite RFLoadOffset.A.layout;apply List.in_or_app;right;apply List.in_or_app;by right).
 have [X [y [Ey V]]]:=S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ (node _ In)).
 change (Some (Store.acc 30773%num (C.current_values st))=Some y) in Ey. have Y:=Some_inj Ey. subst y. unfold base. unfold rs in X,V. by rewrite V -X Ty.
Qed.
Theorem derived old (Valid:RFJoint.proved old) choices init start xs final u w newer x older op :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs final (u::w::newer++x::older) ->
 RFJointCycle.all_before old (w::newer++x::older) ->
 normal op -> RFJointOperands.issued false u w newer x older -> RFJointImmOwner.source u older ->
 Store.acc 80153%num x=zeros 3 -> RFLoadLow.operands op u x.
Proof.
 move=> Init Log Earlier Normal Acc Off Idle.
 have L:Store.acc 30773%num u=Store.acc 76117%num x:=
   RFJointOperands.operand _ Valid _ _ _ _ _ _ _ _ _ _ false false Init Log Earlier Acc.
 have [p [s [i [v [_ [_ [st [te [Snap U]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [px [sx AtX]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::older) Logic.eq_refl.
 have [a [b [c [vx [_ [_ [r [t [VX X1]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ AtX.
 have Cut:=RFJointBus.value VX false false. cbn zeta in Cut. rewrite X1 in Cut.
 change (Store.acc 76117%num x=low 64 (Store.acc 8356%num x)) in Cut.
 have W:=path_value VX _ _ _ _ RFLoadIssue.left. rewrite X1 in W.
 have B:=read Snap op Normal. rewrite U in B.
 split;first exact Idle. split;last exact (immediate _ _ _ _ _ _ _ _ _ _ Init Log Off).
 by rewrite B L Cut W !RFLoadOffset.T.fit_uint_low !(low_low _ (Logic.eq_refl true : 3<=64)).
Qed.
Print Assumptions derived.
End RFJointLoadIssue.
