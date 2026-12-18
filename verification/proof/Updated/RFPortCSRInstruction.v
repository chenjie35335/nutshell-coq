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
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutUpdated Require Import RFPortJoint RFPortStorage RFPortIMC.
From NutUpdated Require Import RFPortLogical.
From NutUpdated Require Import RFPortPaired RFPortCSRLogic RFPortCSRColumns RFPortCSRPrefix
 RFPortCSRVisible RFPortCSRRead.
From NutUpdated Require Import RFPortCSR RFPortCSRBank RFPortCSRDUT RFPortCSRBinding
 RFPortCSRXLen RFPortCSRIALign RFPortCSRHas.
From NutProof Require ValueFlowCertificates.
From NutUpdated Require Import RFPortCSR64 RFPortCSRAddress RFPortCSRHistory RFPortCSRUnit.
From NutUpdated Require Import RFPortCSROwned RFPortCSRRight.
From NutUpdated Require CSRPortQueueRead PCPortQueue.
From NutUpdated Require Import RFPortCSRQueue.
From NutUpdated Require CSRPortQueuePush CSRPortQueueStep.
From NutUpdated Require Import RFPortCSRPush RFPortCSRInputs.
From NutUpdated Require CSRPortDecoderPaths CSRPortDecoderFault CSRPortDecoderOverride CSRPortOpcode.
Module RFCSRInstruction.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Import CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortOpcode.CSRPortOpcode CSRPortDecoderFault.CSRPortDecoderFault.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Lemma stored past f packet p : RFCSRPush.written f past=Some (packet,p) -> List.In packet past.
Proof.
 induction past as [|s ss IH]; first discriminate.
 cbn [RFCSRPush.written]. case:(is_zero _); last discriminate.
 case:(RFCSRPush.select f s)=>[q|].
 - move=> Eq. injection Eq as Val P. by left.
 - move=> Eq. right. exact (IH Eq).
Qed.
Lemma issued past f packet p : RFCSRPush.issued f past=Some (packet,p) -> List.In packet past.
Proof.
 induction past as [|s ss IH]; first discriminate.
 cbn [RFCSRPush.issued]. case:(is_zero _); move=> Eq; right.
 - exact (IH Eq).
 - exact (stored _ _ _ _ Eq).
Qed.
Lemma logged_snap choices initial past packet :
 List.In packet past ->
 forall xs states, logged choices initial xs states past ->
 exists phase st te end_states, S.snapshot choices phase end_states st te /\ C.current_values st=packet.
Proof.
 induction past as [|s ss IH]; first by [].
 move=> In xs states Log.
 have [p [pre [i [w [Tail [_ [st [te [Snap Val]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 case:In=>Eq.
 - subst s. exists (F.Cycle (size p)), st, te, states. by split.
 - exact (IH Eq _ _ Tail).
Qed.
Lemma packet {choices phase states st te} (snap:S.snapshot choices phase states st te) p f :
 let s:=C.current_values st in
 pattern f (Store.acc (word p) s) -> clear p s -> RFCSRPush.input_packet s p.
Proof.
 move=> s Code Clear.
 have [Unit Decode]:=CSRPortDecoderOverride.CSRPortDecoderOverride.overrides snap p f Code.
 have [Kind _]:=Decode (normal snap p Clear).
 have [A [B D]]:=RFCSRInputs.packet snap p f Kind Code.
 exact (conj A (conj B (conj Unit D))).
Qed.
Inductive accepts e s prev : seq Store.t -> Prop :=
 | commit k origin rest issue slot packet p f :
   selected e s = Some (RFCSR.output k) -> wrote (index e) prev = true ->
   RFCSRIssue.issued rest=Some issue ->
   Store.acc 312%num issue=PCPortQueue.PCPortQueue.index slot ->
   RFCSRPush.issued slot rest=Some (packet,p) ->
   pattern f (Store.acc (word p) packet) -> clear p packet -> CSRXLen.rv64 s ->
   CSRVisible.coherent (RFCSR64.old_state k s) (CSRActual.dut_source (Store.acc 19671%num s) origin) ->
   accepts e s prev (origin::rest).
Theorem checked : RFJoint.proved accepts.
Proof.
 move=> choices initial xs states e prev past phase sample final u Log Event.
 destruct Event as [k origin rest issue slot pkt p f Sel Hit Issued Pos Write Code Clear Mode Align].
 have [ys [prior Prior]]:=RFProduct.suffix _ _ _ _ _ Log [::prev;origin] rest Logic.eq_refl.
 have [ph [st [te [last [Snap Eq]]]]]:=logged_snap _ _ _ _ (issued _ _ _ _ Write) _ _ Prior.
 subst pkt.
 apply (RFCSRPush.checked _ _ _ _ _ _ _ _ _ _ u Log).
 exact (RFCSRPush.commit _ _ _ k _ _ _ _ _ _ Sel Hit Issued Pos Write (packet Snap p f Code Clear) Mode Align).
Qed.
Print Assumptions packet.
Print Assumptions checked.
End RFCSRInstruction.
