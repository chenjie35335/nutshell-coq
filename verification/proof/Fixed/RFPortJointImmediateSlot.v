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
From NutFixed Require Import RFPortStorage RFPortCSRHistory CSRPortHistoryExtras.
From NutFixed Require PCPortQueue RFPortJointWBQueueRead RFPortJointWBQueuePush RFPortJointWBQueueStep.
From NutFixed Require Import RFPortJointPCOrigin RFPortJointWBResult RFPortJointTicket RFPortJointDestinationISA
 CSRPortThreeView EventPortSignals CSRPortQueueRead CSRPortDecoderPaths.
From NutFixed Require Import RFPortJointLoadFU RFPortJointLoadPattern RFPortJointWBSource RFPortLoadReference
 CSRPortIssueRegisters CSRPortDecoderFault RFPortLoadHistoryControl RFPortJointActive.
From NutFixed Require Import RFPortJointSignatureOne RFPortJointRegisterKind RFPortJointRegisterTags
 RFPortJointRegisterDecode RFPortJointUnitCapture.
From NutFixed Require Import RFPortJointImmediateTags RFPortJointImmediateRouting
 RFPortForwardQueueFields RFPortJointImmOwner RFPortJointBus RFPortCSRRight RFPortJointOperands CSRPortLoggedPacket.
From NutFixed Require RFPortForwardQueueRead.
Module RFJointImmediateSlot.
Import RFPortForwardQueueRead.RFPortForwardQueueRead.


Lemma alu : chain S.table S.base CheckerWiring.regs 7 76115%num 8366%num [::23469].
Proof. vm_compute;reflexivity. Qed.
Lemma mdu : chain S.table S.base CheckerWiring.regs 7 76045%num 8366%num [::23535].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Lemma finish (r x f b i:bits):
 size r=64 -> x=low 64 f -> f=C.fit (Fuint 64) b ->
 b=low 64 i -> i=r -> r=x.
Proof.
 move=> Len -> -> -> ->.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !low_low //.
 by rewrite -Len low_size.
Qed.
Theorem decoded choices inputs start xs states u w x past row:
 ProtocolRun.initial_run choices inputs start ->
 logged choices start xs states (u::w::x::past) ->
 RFJointActive.valid u -> RFJointActive.fired x -> RFJointTicket.rd u (RFJointDestinationISA.format u)<>0 ->
 RFJointSignatureOne.writer u=Some row -> row_data row \in RFJointImmediateTags.outputs ->
 (forall issue f pkt n src,RFJointPCOrigin.packet past issue f pkt n src ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear true pkt) ->
 Store.acc 8279%num w=from_nat 3 0 /\
 Store.acc 76115%num x=from_nat 7 (RFJointImmediateTags.op (row_data row)) /\
 Store.acc 52564%num u=Store.acc 76116%num x /\
 exists issue, RFCSRIssue.issued past=Some issue /\
 Store.acc 8503%num issue=[::false] /\ Store.acc 8499%num issue=Store.acc 26367%num u.
Proof.
 move=> Init Log Live Fire NZ Writer Reg Normal.
 have [issue [f [pkt [n [src [Origin Eq]]]]]]:=RFJointWBSource.origin _ _ _ _ _ _ _ _ _ Init Log Live NZ.
 have OK:=Normal _ _ _ _ _ Origin.
 have [Issued [Push [Pos _]]]:=Origin.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev [k [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
   (RFCSRInstruction.issued _ _ _ _ Push) _ _ Old.
 subst pkt u x.
 have [Kind [Idx [T1 [T2 [Imm [Unit Func]]]]]]:=RFJointImmediateRouting.actual (RFStorage.snapshot uv) snap row Live NZ Writer Reg Eq OK.
 have Fields:=RFLoadDispatch.fields _ _ _ _ _ _ _ Issued Push Pos _ _ Old.
 have IE:=RFCSRIssue.history choices start _ _ Issued _ _ _ _ _ v Old.
 have A:Store.acc 8367%num (lane_store v)=C.fit (Fuint 3) (Store.acc (CSRPortQueueRead.CSRPortQueueRead.output CSRPortQueueRead.CSRPortQueueRead.FunctionalUnit) issue):=IE CSRPortIssueRegisters.CSRPortIssueRegisters.Unit.
 have B:Store.acc 8366%num (lane_store v)=C.fit (Fuint 7) (Store.acc (CSRPortQueueRead.CSRPortQueueRead.output CSRPortQueueRead.CSRPortQueueRead.Op) issue):=IE CSRPortIssueRegisters.CSRPortIssueRegisters.Func.
 rewrite (Fields CSRPortQueueRead.CSRPortQueueRead.FunctionalUnit) Unit in A. rewrite (Fields CSRPortQueueRead.CSRPortQueueRead.Op) Func in B.
 have Cap:=RFPortJointUnitCapture.RFPortJointUnitCapture.unit_at_wb v wv Fire.
 have F3:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3
  _ (size_from_nat 3 0).
 have F7:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 7
  _ (size_from_nat 7 (RFJointImmediateTags.op (row_data row))).
 split;first by rewrite W0 Cap A !F3.
 split.
 - unfold lane_store in B |- *.
   by rewrite (path_value (RFStorage.snapshot v) _ _ _ _ alu) B !F7.
 have FF:=RFForwardFields.fields choices start _ _ _ _ _ Issued Push Pos _ _ Old.
 split;last exact (ex_intro _ issue (conj Issued (conj (Logic.eq_trans (FF Kind1) Kind) (Logic.eq_trans (FF Src1) Idx)))).
 have [stalls [tail [Split Quiet]]]:=CSRPortLoggedPacket.CSRPortLoggedPacket.latest _ _ Issued.
 have [pi [si AtI]]:=RFProduct.suffix _ _ _ _ _ Old stalls (issue::tail) Split.
 have [pre [pr [j0 [iv [_ [EqI _]]]]]]:=RFProduct.peel _ _ _ _ _ _ AtI.
 subst issue.
 have By:=RFPortCSRRight.RFCSRRight.immediate (RFStorage.snapshot iv)
   (Logic.eq_trans (Fields CSRPortQueueRead.CSRPortQueueRead.SrcKind) T1) (Logic.eq_trans (Fields CSRPortQueueRead.CSRPortQueueRead.RfSrc) T2).
 have Source:Store.acc 8488%num (lane_store iv)=Store.acc 52564%num (lane_store uv):=Logic.eq_trans (Fields CSRPortQueueRead.CSRPortQueueRead.Immediate) Imm.
 have Cut:=RFJointBus.value (RFStorage.snapshot v) false true.
 change (Store.acc 76116%num (lane_store v)=low 64 (Store.acc 8355%num (lane_store v))) in Cut.
 have Fwd:Store.acc 8355%num (lane_store v)=C.fit (Fuint 64) (Store.acc 8925%num (lane_store iv)):=IE CSRPortIssueRegisters.CSRPortIssueRegisters.Right.
 have Len:size (Store.acc 52564%num (lane_store uv))=64.
 { rewrite -Imm. change (size (C.fit (Fuint 64) (Store.acc 3333%num (C.current_values st)))=64).
   by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 exact (finish _ _ _ _ _ Len Cut Fwd By Source).
Qed.
Print Assumptions decoded.
End RFJointImmediateSlot.
