From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRExceptionCapturedPayload CSRExceptionCaptureFields DUTQueueNoSecondCapture CSRReferenceDestination CSRResetBubbles DUTTrapRedirect WBRedirectStep.
Module CSRCapturedFaultHistory.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module H:=CSRExceptionEXHistory.CSRExceptionEXHistory.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env Store.acc.
(* The original owner ledger transports faults as well as instruction/function.
   In particular this does not start by assuming function=op or fault-clear. *)
Theorem same_owner_frontend_faults choices k states tokens stores previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 exists enqueue source,
 enqueue<owner /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 Store.acc 7678%num(A.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source) /\
 Store.acc 41539%num(A.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num source) /\
 Store.acc(H.sink 3)(A.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 48372%num source) /\
 Store.acc(H.sink 14)(A.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 48497%num source).
Proof.
 move=>History Slot.
 have[issue[enqueue[second[source[At[Issue[Earlier[Capture[Word[Fun Payload]]]]]]]]]]:=CSRExceptionCapturedPayload.CSRExceptionCapturedPayload.same_history_captured_source choices k states tokens stores previous inputs view owner History Slot.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Capture.
 subst second. have Saved:=Capture.
 destruct Capture as[older[samples[past[origins[capture[Prefix[Same Event]]]]]]]. subst source.
 exists enqueue,(A.lane_store capture).
 split;first exact Earlier. split;first exact Saved. split;first exact Word. split;first exact Fun.
 split.
 - rewrite(Payload 3(erefl true))(CSRExceptionCaptureFields.CSRExceptionCaptureFields.actual_inputs capture 3(erefl true)).
   cbn[CSRExceptionCaptureFields.CSRExceptionCaptureFields.remaining].
   exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
 - rewrite(Payload 14(erefl true))(CSRExceptionCaptureFields.CSRExceptionCaptureFields.actual_inputs capture 14(erefl true)).
   cbn[CSRExceptionCaptureFields.CSRExceptionCaptureFields.remaining].
   exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.
(* A trap is a separate actual branch. Observation of a CSR raw instruction
   does not in itself contradict that branch: its redirect is visible at WB. *)
Theorem observed_csr_trap_next_flush choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (ex:V.edge_view choices p0 older i0 s0)(wb:V.edge_view choices p1 s0 i1 s1)
 (reference:V.edge_view choices p2 s1 i2 s2)op:
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(A.lane_store reference)) ->
 Store.acc 42680%num(A.lane_store ex)=[::true] ->
 Store.acc 7951%num(A.lane_store wb)=[::true].
Proof.
 move=>Class Pattern Trap.
 have[Valid _]:=CSRReferenceDestination.CSRReferenceDestination.active_instruction reference op Class Pattern.
 have Formula:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 ex wb reference.
 have Gates:is_zero(Store.acc 41544%num(A.lane_store ex))=true /\
 is_zero(Store.acc 8320%num(A.lane_store ex))=true /\
 is_zero(Store.acc 8256%num(A.lane_store ex))=false.
 { rewrite Formula in Valid.
   destruct(is_zero(Store.acc 41544%num(A.lane_store wb))),
   (is_zero(Store.acc 41544%num(A.lane_store ex))),
   (is_zero(Store.acc 8320%num(A.lane_store ex))),
   (is_zero(Store.acc 8256%num(A.lane_store ex)));cbn in Valid;try discriminate Valid;repeat split;reflexivity. }
 destruct Gates as[Reset[Flush Consume]].
 have[R _]:=WBRedirectStep.WBRedirectStep.redirect_next_flush choices p0 p1 older i0 s0 i1 s1 ex wb Consume(DUTTrapRedirect.DUTTrapRedirect.trap_redirect ex Trap).
 have Equal:=MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal ex.
 rewrite Equal in Reset.
 rewrite Reset Flush in R. exact R.
Qed.
Print Assumptions same_owner_frontend_faults.
Print Assumptions observed_csr_trap_next_flush.
End CSRCapturedFaultHistory.
