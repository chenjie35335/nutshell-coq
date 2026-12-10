From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRFunctionPriorityFields CSRCaptureFunctionFaultSplit CSRCapturedFaultHistory CSRRegisterSourceKindRoute CSRProofSupportMscratchEncodedZero CSRTrapMscratchHold.
Module CSRCapturedFunctionCause.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Definition capture_clear(source:Store.t):Prop:=
 is_zero(Store.acc 48349%num source)=true /\
 is_zero(Store.acc 48372%num source)=true /\
 is_zero(Store.acc 48497%num source)=true.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
(* Raw CSR decode is linked to its actual same-owner capture. Both normal
   function=op and substituted function=0 remain in the result. *)
Theorem same_owner_function_cause choices k states tokens stores previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner op:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 List.In op D.operations ->D.pattern op(Store.acc 7678%num(A.lane_store view)) ->
 exists enqueue source,
 enqueue<owner /\DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 D.pattern op(Store.acc 3388%num source) /\
 Store.acc 41539%num(A.lane_store view)=
 (if is_zero(Store.acc 50659%num source)then from_nat 7 op else from_nat 7 0) /\
 (Store.acc 41539%num(A.lane_store view)=from_nat 7 op <->capture_clear source).
Proof.
 move=>History Slot Class Pattern.
 have[enqueue[source[Earlier[Capture[Word[Fun[PF Access]]]]]]]:=
 CSRCapturedFaultHistory.CSRCapturedFaultHistory.same_owner_frontend_faults choices k states tokens stores previous inputs view owner History Slot.
 rewrite Word in Pattern.
 apply(proj1(CSRProofSupportMscratchEncodedZero.CSRProofSupportMscratchEncodedZero.pattern_fit op _))in Pattern.
 have Saved:=Capture.
 destruct Capture as[older[samples[past[origins[capture[Prefix[Same Event]]]]]]]. subst source.
 have Base:=CSRFunctionPriorityFields.CSRFunctionPriorityFields.base_fields capture op Class Pattern.
 have[Function _]:=CSRCaptureFunctionFaultSplit.CSRCaptureFunctionFaultSplit.complete_fields capture op Class Base.
 have Route:=CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function capture false.
 change(LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(A.lane_store capture))=Store.acc 49908%num(A.lane_store capture))in Route.
 have Observed:Store.acc 41539%num(A.lane_store view)=Store.acc 49908%num(A.lane_store capture) by rewrite Fun Route.
 have Cause:=CSRCaptureFunctionFaultSplit.CSRCaptureFunctionFaultSplit.function_selected_iff_source_clear capture op Class Base.
 exists enqueue,(A.lane_store capture).
 split;first exact Earlier. split;first exact Saved. split;first exact Pattern.
 rewrite Observed. exact(conj Function Cause).
Qed.
(* In the existing actual-write branch, fault-clear and function=op are
   consequences, rather than additional caller cuts. Write-inactive and
   trap cases have not been discarded from same_owner_function_cause. *)
Theorem same_owner_active_write_function choices k states tokens stores previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner op:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 List.In op D.operations ->D.pattern op(Store.acc 7678%num(A.lane_store view)) ->
 is_zero(Store.acc 43834%num(A.lane_store view))=false ->
 Store.acc 41539%num(A.lane_store view)=from_nat 7 op /\
 exists enqueue source,
 enqueue<owner /\DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 D.pattern op(Store.acc 3388%num source) /\capture_clear source.
Proof.
 move=>History Slot Class Pattern Write.
 have[enqueue[source[Earlier[Capture[Raw[Function Cause]]]]]]:=
 same_owner_function_cause choices k states tokens stores previous inputs view owner op History Slot Class Pattern.
 case Clear:(is_zero(Store.acc 50659%num source))in Function.
 - split;first exact Function. exists enqueue,source.
   exact(conj Earlier(conj Capture(conj Raw(proj1 Cause Function)))).
 - have Disabled:=CSRTrapMscratchHold.CSRTrapMscratchHold.default_function_disables_write view Function.
   rewrite Disabled in Write. discriminate Write.
Qed.
Print Assumptions same_owner_function_cause.
Print Assumptions same_owner_active_write_function.
End CSRCapturedFunctionCause.
