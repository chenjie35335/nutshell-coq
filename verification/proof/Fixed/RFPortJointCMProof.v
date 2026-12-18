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
From NutFixed Require Import RFPortJointBus RFPortJointCycle RFPortJointActive.
From NutFixed Require Import RFPortJointTicket RFPortJointWindow.
From NutFixed Require Import RFPortJointDispatch RFPortJointDestination RFPortJointSignatureOne RFPortJointSignatureWinner.
From NutFixed Require Import RFPortJointWBResolution RFPortJointSignaturePort RFPortJointDestinationISA.
From NutFixed Require Import CSRPortHistoryExtras RFPortJointWBChoice RFPortJointPCOrigin RFPortJointWBSource
 RFPortJointWBDispatch CSRPortDecoderFault RFPortCSRHistory.
From NutFixed Require Import RFPortJointRecognized RFPortJointCMTags RFPortJointCMKind
 RFPortJointCMSlot RFPortJointCMAccess RFPortJointCMPorts RFPortJointBus RFPortJointRouted RFPortJointOperands RFPortJointMixed RFPortJointCycle RFPortJointPairALU RFPortLink RFPortJointImmediateOps
 RFPortJointWide.
Module RFJointCMProof.
Import RFJointCMKind.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Theorem accept old (Checked:RFJoint.proved old) choices init start xs states u w x older lane out :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs states (u::w::x::older) ->
 RFJointCycle.all_before old (w::x::older) ->
 List.In out outputs ->
 selected lane u=Some out -> wrote (index lane) w=true ->
 RFCommit.owner (x::older)=Some x ->
 Store.acc 8279%num w=from_nat 3 (RFJointCMTags.fu out) ->
 Store.acc 76115%num x=from_nat 7 (RFJointCMTags.op out) ->
 (forall r,RFJointOperands.access (to_nat (RFJointCMPorts.index r out u)) r w [::] x older) ->
 RFJointImmediateOps.rules lane u w (x::older).
Proof.
 move=> Init Log Earlier. unfold outputs. move=> [<-|[<-|[]]] Sel Hit Own FU Tag Pair.
 - left. apply (RFJointWide.verified _ Checked choices init start xs states u w (x::older) Init Log Earlier lane).
   have Op:RFJointWide.operation 54827%num 64 (RFJointPairALU.column 0) (RFJointWide.Regular (RFJointRouted.Direct true)).
   { apply (RFJointWide.alu (nth (RFArithmetic.Family RFArithmetic.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num) RFArithmetic.families 6));try reflexivity.
     do 6 right. by left. }
   apply (RFJointWide.commit _ _ _ _ 54827%num 64 x [::] older (RFJointPairALU.column 0)
     (RFJointWide.Regular (RFJointRouted.Direct true)) Op Sel Hit Logic.eq_refl Own FU Tag).
   + split;first by left. exact (Pair false).
   + split;first exact I. exact (Pair true).
 - have Src:RFJointRouted.issued (RFJointRouted.Direct true) false u w [::] x older:=conj I (Pair false).
   have Left:=RFJointMixed.operand old Checked choices init start xs states u w [::] x older (RFJointRouted.Direct true) false Init Log Earlier Src.
   have Right:=RFJointBus.bus choices init start xs states u w [::] x older false true 0 Init Log (Pair true).
   do 8 left. right. apply (RFUpper.commit _ _ _ _ RFUpper.CMV x Sel Hit Own FU Tag).
   right. exact (conj Right (Logic.eq_sym Left)).
Qed.
Theorem actual old (Checked:RFJoint.proved old) choices inputs start xs states u w x older lane row :
 ProtocolRun.initial_run choices inputs start ->
 logged choices start xs states (u::w::x::older) ->
 RFJointActive.valid u -> RFJointActive.fired x ->
 RFCommit.owner (x::older)=Some x ->
 RFJointRecognized.fronts u x older ->
 List.In lane lanes -> index lane=RFJointTicket.rd u (RFJointDestinationISA.format u) ->
 RFJointSignatureOne.writer u=Some row -> selected lane u=Some (row_data row) ->
 wrote (index lane) w=true -> row_data row \in outputs ->
 RFJointCycle.all_before old (w::x::older) ->
 RFJointImmediateOps.rules lane u w (x::older).
Proof.
 move=> Init Log Valid Fire Own Front In Id Writer Sel Hit RR Earlier.
 have NZ:RFJointTicket.rd u (RFJointDestinationISA.format u)<>0
   by rewrite -Id;exact (RFJointTicket.nonzero lane In).
 unfold RFJointRecognized.fronts in Front. rewrite (introF eqP NZ) in Front.
 have [FU [ALU MDU]]:=RFJointCMSlot.decoded choices inputs start xs states u w x older row Init Log Valid Fire NZ Writer RR (proj2 Front).
 have Both:=RFJointCMAccess.actual choices inputs start xs states u w x older row lane Init Log Valid NZ Writer RR (proj2 Front) Hit.
 have Pair:=Both [::] x older Logic.eq_refl (List.Forall_nil _).
 exact (accept old Checked choices _ start xs states u w x older lane _ Init Log Earlier (LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ RR) Sel Hit Own FU ALU Pair).
Qed.
Print Assumptions actual.
End RFJointCMProof.
