From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MscratchJointEffectHistory EXFunctionHistory EXControlInputOrigin EXWBCheckerTokenStep MscratchWDataBindings MscratchDataTypes ParameterizedRFTransitionCone.
Module CSRFunctionHistoryJoin.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Theorem csr_has_function_history choices k states tokens origin events :
 MscratchJointEffectHistory.MscratchJointEffectHistory.history choices k states tokens origin events ->
 exists stores, EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin events v0 v1 History IH Evaluate].
 - exists (fun _=>None).
   exact (EXFunctionHistory.EXFunctionHistory.origin_first choices initial_inputs initial k inputs states view Initialize Evaluate).
 - destruct IH as [stores Functions].
   exists (EXFunctionHistory.EXFunctionHistory.record_issue k (ActualRegisterLane.ActualRegisterLane.lane_store v0) stores).
   exact (EXFunctionHistory.EXFunctionHistory.origin_next choices k older i0 s0 i1 s1 tokens stores v0 v1 Functions Evaluate).
Qed.
Theorem actual_csr_function_origin choices k states tokens origin events previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) id :
 MscratchJointEffectHistory.MscratchJointEffectHistory.history choices k states tokens origin events ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 exists stores enqueue second source,
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores /\
 enqueue < id /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue second source /\
 Store.acc (7678%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (if second then (2999%num) else (3388%num)) source) /\
 Store.acc (41539%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (if second then (2915%num) else (3346%num)) source).
Proof.
 move=>History Owner.
 have [stores Functions]:=csr_has_function_history choices k states tokens origin events History.
 have [enqueue [second [source [Earlier [Event [Word [Raw [Observed Rest]]]]]]]]:=
 EXControlInputOrigin.EXControlInputOrigin.actual_ex_input_origin choices k states tokens stores Functions
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state view) (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) id Owner.
 exists stores,enqueue,second,source.
 split;first exact Functions. split;first exact Earlier. split;first exact Event. split;first exact Word.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (41539%num) (7966%num) 7
 ltac:(apply MscratchWDataBindings.MscratchWDataBindings.pending;unfold MscratchWDataBindings.MscratchWDataBindings.statements;do 28 right;left;reflexivity)
 (MscratchDataTypes.MscratchDataTypes.wire_type view (41539%num) (Fuint 7) ltac:(unfold MscratchDataTypes.MscratchDataTypes.wires;left;reflexivity)).
 by rewrite Alias Observed ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Print Assumptions csr_has_function_history.
Print Assumptions actual_csr_function_origin.
End CSRFunctionHistoryJoin.
