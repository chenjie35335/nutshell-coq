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
From NutFixed Require Import RFPortRun CheckerRows CheckerRoutes CheckerWiring.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import MemoryPayloadWalkStep RFPortJointExitRun RFPortJointTokenHistory
 RFPortJointWalkLaunch RFPortJointWalkLedger RFPortJointWalkHistory RFPortJointWalkWait
 RFPortJointWalkMark RFPortJointWalkSelect RFPortObservation RFPortJointWindow
 RFPortStorage ForwardNodes CheckerSnapshot TLBAddressPath.
From NutFixed Require Import RFPortJointBus RFPortJointExitProtocol.
From NutProof Require MscratchWriteOwnerZero.
From NutFixed Require Import TLBReadMuxGeneral.
Module MemoryPayloadRespond.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone LoRunPrefixSamples.LoRunPrefixSamples
 ForwardNodes.CSRRead MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Lemma gates:
 hit 5381%num (bin Band (ref 4936%num) (ref 5382%num)) &&
 (hit 5243%num (bin Band (ref 5381%num) (ref 5380%num)) &&
 hit 4947%num (bin Band (ref 5243%num) (ref 5242%num))).
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma off {choices phase states st te} (snap:S.snapshot choices phase states st te)
 n v r:hit n (bin Band (ref v) (ref r)) ->
 is_zero (Store.acc v (C.current_values st))=true ->
 is_zero (Store.acc n (C.current_values st))=true.
Proof.
 move=> Hit In. have [_ V]:=ForwardNodes.CSRRead.read snap _ _ Hit Logic.eq_refl.
 rewrite V /bin /ref LoExpressionFacts.value_binary value_ref.
 apply zero_fit. apply zero_band_left. exact In.
Qed.
Local Notation readout:=TLBReadMuxGeneral.TLBReadMuxGeneral.selected.
Section Actual.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (initial:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Hypothesis Along:lo_assumptions_along choices inputs.
Local Notation Active:=(RFJointExitProtocol.contract choices inputs initial Init Along).
Theorem actual xs rest before i prev (v:edge_view choices (F.Cycle (size xs)) before i prev):
 samples inputs=xs++i::rest -> ProtocolRun.execute choices initial xs before ->
 R.eval_module choices (F.Cycle (size xs)) 1 [::lo_module_0] 0%num [::] before i false=Some prev ->
 readout (lane_store v)=true -> TLBAddressPath.bit (lane_store v) 4947%num=false.
Proof.
 move=> Full Exec Eval /andP[/andP[_ Wait] _].
 have Snap:=RFStorage.snapshot v.
 have Width:=RFJointWalkWait.width choices _ initial xs _ _ _ _ v Init Exec.
 have Clean:=RFJointWalkMark.clean choices inputs initial Init Along Active.
 have Two:=RFJointWalkSelect.detects5059 Snap Width (negbTE Wait).
 have [_ [_ Miss]]:=RFJointWalkHistory.history choices inputs initial Init Along Clean xs (i::rest)
    _ _ _ _ v Full Exec (or_intror Two).
 have /andP[A /andP[B D]]:=gates.
 have No:is_zero (Store.acc 4936%num (lane_store v))=true by rewrite Miss.
 have Stop:=off Snap _ _ _ D (off Snap _ _ _ B (off Snap _ _ _ A No)).
 unfold TLBAddressPath.bit,lane_store. by rewrite Stop.
Qed.
Theorem history xs final stores:
 RFObservation.logged choices initial xs final stores ->
 forall rest,samples inputs=xs++rest -> forall r,List.In r stores -> readout r=true -> TLBAddressPath.bit r 4947%num=false.
Proof.
 move=> Log. induction Log as [|p prev tail sample states st Log IH Eval Root].
 - move=> rest Split r In. contradiction.
 move=> rest Split r In Pulse.
 have Full:samples inputs=p++sample::rest by rewrite Split -cats1 -catA.
 case:In=> [Eq|In];last exact (IH _ Full _ In Pulse).
 subst r.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. injection Root as Same.
 subst st.
 exact (actual _ _ _ _ _ v Full (RFJointBus.execution _ _ _ _ _ Log) Eval Pulse).
Qed.
End Actual.
Print Assumptions history.
End MemoryPayloadRespond.
