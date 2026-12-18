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
From NutFixed Require Import RFPortJointLoadSlot RFPortJointReadRows RFPortJointReadMask
 RFPortJointWBMatch RFPortLoadHistoryPattern RFPortJointGuardLink RFPortJointSignatureOne.
From NutFixed Require Import RFPortJointReportActive RFPortJointReportTree RFPortJointReportStep
 RFPortJointReportRows RFPortJointFaultBlock CSRPortData.
Module RFJointReportPermit.
Import RFJointReportRows.
Lemma correspondence :
 map (fun a=>(decode a,permit a)) rows =
 map (fun o=>(RFJointReadRows.gate o,RFJointReadRows.guard o)) RFJointReadRows.lanes.
Proof. reflexivity. Qed.
Lemma load a : List.In a rows ->
 exists op,decode a=RFJointReadRows.gate op /\ permit a=RFJointReadRows.guard op.
Proof.
 move=> H. have Mem:List.In (decode a,permit a) (map (fun z=>(decode z,permit z)) rows)
   :=@List.in_map _ _ (fun z=>(decode z,permit z)) _ _ H.
 rewrite correspondence in Mem.
 apply List.in_map_iff in Mem. destruct Mem as [op [Eq _]]. exists op. by inversion Eq.
Qed.
Lemma absent x u: Store.acc 8367%num x=from_nat 3 1 ->
 RFJointFaultBlock.blocks u x=false ->
 is_zero (Store.acc 70649%num u)=true /\ is_zero (Store.acc 72336%num u)=true.
Proof.
 rewrite /RFJointFaultBlock.blocks /RFJointFaultBlock.memory /CSRPortData.CSRPortData.active.
 move=> ->. rewrite eqxx.
 case:(is_zero (Store.acc 70649%num u));case:(is_zero (Store.acc 72336%num u));
 case:(is_zero (Store.acc 70675%num u));case:(is_zero (Store.acc 70629%num u));by [].
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes rows.
Theorem allowed choices start xs states u w x past issue f pkt n src a:
 logged choices start xs states (u::w::x::past) ->
 RFJointActive.valid u -> is_zero (Store.acc 75730%num u)=false ->
 RFJointPCOrigin.packet past issue f pkt n src ->
 CSRPortDecoderFault.CSRPortDecoderFault.clear true pkt ->
 RFJointFaultBlock.blocks u x=false ->
 List.In a rows -> ~RFJointReportStep.blocked u a.
Proof.
 move=> Log Live Fetch Origin OK Good M Off.
 have [op [D _]]:=load _ M.
 have G:=proj1 Off. rewrite D in G.
 have Unit:=RFJointReportActive.unit choices start xs states u w x past issue f pkt n src op
    Log Live Fetch Origin OK G.
 have [NoAlign NoPage]:=absent _ _ Unit Good.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst u. exact (RFJointReportTree.effective (RFStorage.snapshot uv) Live NoAlign NoPage a M Off).
Qed.
Print Assumptions allowed.
End RFJointReportPermit.
