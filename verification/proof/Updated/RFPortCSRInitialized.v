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
From NutUpdated Require Import RFPortCSRInstruction RFPortCSRReadonly RFPortCSRIdentity RFPortCSRIds.
Module RFCSRInitialized.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Import CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortOpcode.CSRPortOpcode CSRPortDecoderFault.CSRPortDecoderFault.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.pending C.type_env regs R.eval_module.
(* These four fields are invariant from Initial. Keep the rule usable
   alongside any other instruction family, including loads. *)
Definition agreement k s origin :=
 (exists i,Store.acc 19671%num s=RFCSRIdentity.address i) \/
 CSRVisible.coherent (RFCSR64.old_state k s) (CSRActual.dut_source (Store.acc 19671%num s) origin).
Inductive accepts e s prev : seq Store.t -> Prop :=
 | commit k origin rest issue slot packet p f :
   selected e s = Some (RFCSR.output k) -> wrote (index e) prev = true ->
   RFCSRIssue.issued rest=Some issue ->
   Store.acc 312%num issue=PCPortQueue.PCPortQueue.index slot ->
   RFCSRPush.issued slot rest=Some (packet,p) ->
   pattern f (Store.acc (word p) packet) -> clear p packet -> CSRXLen.rv64 s ->
   agreement k s origin ->
   accepts e s prev (origin::rest).
Section Rule.
Variable other:RFJoint.rule.
Definition weak := RFJoint.union other accepts.
Definition full := RFJoint.union other RFCSRInstruction.accepts.
Context {choices:LoFormalExpr.LoFormalExpr.invalid_choices} {initial:C.circuit_state} (Init:RFCSRIds.before initial).
Lemma step xs states e s stores :
 logged choices initial xs states (s::stores) ->
 RFJoint.aligned_step weak e s stores -> RFJoint.aligned_step full e s stores.
Proof.
 case:stores=>[|prev past] Log; first exact (fun h=>h).
 move=> [No|[Other|CSR]].
 - by left.
 - right. by left.
 - right. right. destruct CSR as [k origin rest issue slot pkt p f Sel Hit Issued Pos Write Code Clear Mode Align].
   refine (RFCSRInstruction.commit _ _ _ k _ _ _ _ _ _ f Sel Hit Issued Pos Write Code Clear Mode _).
   case:Align=>[[i Addr]|Agreement]; last exact Agreement.
   exact (RFCSRReadonly.readable _ _ _ _ _ _ _ _ k i Init Log Addr).
Qed.
Lemma prefix e stores : forall xs states,
 logged choices initial xs states stores ->
 RFJoint.controls weak e stores -> RFJoint.controls full e stores.
Proof.
 induction stores as [|s past IH]; move=> xs states Log; first exact (fun h=>h).
 move=> [Tail Next].
 have [ys [prior Earlier]]:=RFProduct.suffix _ _ _ _ _ Log [::s] past Logic.eq_refl.
 split; first exact (IH _ _ Earlier Tail).
 move=> A B. exact (step _ _ _ _ _ Log (Next A B)).
Qed.
End Rule.
Lemma refine_controls other e choices inputs result :
 RFJoint.obligation (weak other) e choices inputs result ->
 RFJoint.obligation (full other) e choices inputs result.
Proof.
 move=> Rule st stores Root Actual Enabled.
 have [Prior Final]:=Rule st stores Root Actual Enabled.
 have [start [Init Log]]:=Actual. clear Actual.
 have Ok:=RFCSRIds.initialized _ _ _ Init.
 case:stores Log Prior Final=>[|s stores] Log Prior Final; first exact (conj Prior Final).
 have [ys [prior Earlier]]:=RFProduct.suffix _ _ _ _ _ Log [::s] stores Logic.eq_refl.
 have [_ [ph [state [te [Snap Eq]]]]]:=RFCSRReadonly.recorded _ _ _ _ _ _ Ok Log.
 rewrite (S.root Snap) in Root. have Same:=Some_inj Root. subst state. subst s.
 exact (conj (prefix other Ok e _ _ _ Earlier Prior) (step other Ok _ _ e _ _ Log Final)).
Qed.
Theorem generated other (Valid:RFJoint.proved other) e choices inputs result :
 List.In e lanes -> generated_lo_run choices inputs=Some result ->
 RFJoint.obligation (weak other) e choices inputs result ->
 property (target (path e)) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (C.final_state result).
Proof.
 move=> Member Run Obl.
 exact (RFJoint.generated _ (RFJoint.combine _ _ Valid RFCSRInstruction.checked)
        e choices inputs result Member Run (refine_controls _ _ _ _ _ Obl)).
Qed.
Print Assumptions generated.
End RFCSRInitialized.
