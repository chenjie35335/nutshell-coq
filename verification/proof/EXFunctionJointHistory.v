From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import EXFunctionPacketOrigin.
Module EXFunctionJointHistory.
Lemma word_history_tokens choices k states tokens words :
 EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.origin_history choices k states tokens words ->
 EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.token_history choices k states tokens.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens words v0 v1 History IH Evaluate].
 - exact (EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.history_first
     choices initial_inputs initial k inputs states view Initialize Evaluate).
 - exact (EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.history_next
     choices k older i0 s0 i1 s1 tokens v0 v1 IH Evaluate).
Qed.
Lemma word_history_correspondence choices k states tokens words :
 EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.origin_history choices k states tokens words ->
 forall state, LoCircuit.LoCircuit.state_at [::] states=Some state ->
 EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.instruction_correspondence
   (LoCircuit.LoCircuit.current_values state) tokens words.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens words v0 v1 History IH Evaluate]; intros state Root.
 - unfold EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.instruction_correspondence,
   EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens.
   repeat split; cbn; intros; discriminate.
 - have Same : state=ActualFlatEdgeView.ActualFlatEdgeView.view_state v1.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v1. rewrite Root in Other. exact (Some_inj Other). }
   subst state.
   have [last Order]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order
     choices k s0 tokens (word_history_tokens choices k s0 tokens words History).
   exact (EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.advance_instruction_correspondence
     choices (LoFormalExpr.LoFormalExpr.Cycle k) (LoFormalExpr.LoFormalExpr.Cycle k.+1)
     older i0 s0 i1 s1 v0 v1 k last tokens words Order
     (IH _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root v0))).
Qed.
Theorem actual_ex_instruction_function_common_origin choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall state, LoCircuit.LoCircuit.state_at [::] states=Some state ->
 forall id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 exists origin,
 Store.acc (7678%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value 0 origin) /\
 Store.acc (7594%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit(Fuint 7)(DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value origin) /\
 Store.acc (7966%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit(Fuint 7)(DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value origin).
Proof.
 intros History state Root id Slot.
 have [store [origin [At [Word Function]]]]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_same_packet_origin
   choices k states tokens stores History id Slot.
 have [words [Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection
   choices k states tokens stores History.
 have [Instructions _]:=word_history_correspondence choices k states tokens words Words state Root.
 have Instruction:=Instructions id Slot.
 have [Raw Observed]:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_raw_functions
   choices k states tokens stores History state Root id Slot.
 rewrite (Projection id) At in Instruction.
 rewrite At in Raw Observed.
 cbn [EXFunctionHistory.EXFunctionHistory.field_value] in Instruction, Raw, Observed.
 exists origin. rewrite Instruction Raw Observed Word Function. repeat split; reflexivity.
Qed.
Theorem execute_common_origin choices initial_inputs initial k sample samples final :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::NutCoreModel.lo_module_0]
 (0%num) [::] [::] initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::NutCoreModel.lo_module_0]
 (0%num) (sample::samples) initial=Some final ->
 exists cycle tokens state,
 EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.token_history choices cycle final tokens /\
 LoCircuit.LoCircuit.state_at [::] final=Some state /\
 forall id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 exists origin,
 Store.acc (7678%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value 0 origin) /\
 Store.acc (7594%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit(Fuint 7)(DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value origin) /\
 Store.acc (7966%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit(Fuint 7)(DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value origin).
Proof.
 intros Initialize Run.
 have [cycle [tokens [state [stores [Tokens [Root [Valid [History Functions]]]]]]]]:=
 EXFunctionHistory.EXFunctionHistory.execute_nonempty_samples_function_correspondence
   choices initial_inputs initial k sample samples final Initialize Run.
 exists cycle,tokens,state. split; first exact Tokens. split; first exact Root.
 exact (actual_ex_instruction_function_common_origin choices cycle final tokens stores History state Root).
Qed.
Print Assumptions execute_common_origin.
Print Assumptions actual_ex_instruction_function_common_origin.
End EXFunctionJointHistory.
