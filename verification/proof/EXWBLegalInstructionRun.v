From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion EXLegalIssueWitnessHistory EXFunctionJointHistory EXFunctionHistoryRaw EXTokenHistoryValidity WBIssueStoreOrigin EXFunctionPacketOrigin LoExecuteLastEdge.
Module EXWBLegalInstructionRun.



Definition legal_instruction choices (word:bits) : Prop :=
 exists frontend_id frontend_store,
 DUTFrontendPipelineWitness.DUTFrontendPipelineWitness.capture_event choices frontend_id frontend_store /\
 Store.acc (46224%num) frontend_store=[::true] /\
 word=OX_C.fit (Fuint 64)(Store.acc (47213%num) frontend_store).
Local Opaque lo_module_0_stmts OX_R.eval_module.
Theorem history_legal_values choices k states tokens stores :
 NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 (forall id store,stores id=Some store -> legal_instruction choices (Store.acc (8378%num) store)) ->
 forall state,OX_C.state_at [::] states=Some state ->
 (forall id,NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id -> legal_instruction choices (Store.acc (7678%num)(OX_C.current_values state))) /\
 (forall id,NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some id -> legal_instruction choices (Store.acc (7920%num)(OX_C.current_values state))).
Proof.
 move=> History Legal state Root.
 have [words [Words Projection]]:=NutProof.EXFunctionHistory.EXFunctionHistory.history_instruction_projection _ _ _ _ _ History.
 have [EX [WB Checker]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence _ _ _ _ _ Words state Root.
 split; move=> id Slot.
 - have [origin_store At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store _ _ _ _ _ History id Slot.
   have [source_id [source [Capture [Allowed Word]]]]:=Legal id origin_store At.
   have Value:=EX id Slot. rewrite (Projection id) At in Value. cbn [NutProof.EXFunctionHistory.EXFunctionHistory.field_value] in Value.
   exists source_id,source. split; first exact Capture. split; first exact Allowed.
   rewrite Value Word ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
 - have [origin_store At]:=WBIssueStoreOrigin.WBIssueStoreOrigin.wb_has_recorded_issue_store _ _ _ _ _ History id Slot.
   have [source_id [source [Capture [Allowed Word]]]]:=Legal id origin_store At.
   have Value:=WB id Slot. rewrite (Projection id) At in Value. cbn [NutProof.EXFunctionHistory.EXFunctionHistory.field_value] in Value.
   exists source_id,source. split; first exact Capture. split; first exact Allowed.
   rewrite Value Word ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Theorem execute_legal_instructions choices inputs initial sample samples future final :
 NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 OX_R.eval_module choices OX_F.Initial 1 [::lo_module_0] (0%num) [::] [::] (head (OX_C.zero_sample lo_module_0_ports) (NutProof.LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 lo_assumptions_along choices inputs ->
 OX_R.execute_samples choices 0 [::lo_module_0] (0%num) (sample::samples) initial=Some final ->
 exists last tokens stores state,OX_C.state_at [::] final=Some state /\ NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices last final tokens stores /\ NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.slot_validity (OX_C.current_values state) tokens /\
 (forall id,NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id -> legal_instruction choices (Store.acc (7678%num)(OX_C.current_values state))) /\
 (forall id,NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some id -> legal_instruction choices (Store.acc (7920%num)(OX_C.current_values state))).
Proof.
 move=> Samples Initialize Along Run.
 have [last [tokens [stores [History Legal]]]]:=EXLegalIssueWitnessHistory.EXLegalIssueWitnessHistory.execute_legal_sources _ _ _ _ _ _ _ Samples Initialize Along Run.
 have [index [previous [input Evaluate]]]:=LoExecuteLastEdge.LoExecuteLastEdge.nonempty_last_evaluation choices [::lo_module_0] (0%num) samples 0 sample initial final Run.
 have [view _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
 exists last,tokens,stores,(ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 split; first exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root view). split; first exact History.
 split.
 - exact (EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity _ _ _ _ (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ History) _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view)).
 - exact (history_legal_values _ _ _ _ _ History Legal _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view)).
Qed.
Print Assumptions history_legal_values.
Print Assumptions execute_legal_instructions.
End EXWBLegalInstructionRun.
