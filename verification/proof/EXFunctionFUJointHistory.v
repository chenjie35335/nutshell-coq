From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import EXFunctionJointHistory EXFunctionFUHistory DUTQueueFUFunctionOriginIssue.
Module EXFunctionFUJointHistory.
Theorem actual_ex_common_origin_fu choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall state, LoCircuit.LoCircuit.state_at [::] states=Some state ->
 forall id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 exists origin,
 Store.acc (7678%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit(Fuint 64)(DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value 0 origin) /\
 Store.acc (7594%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit(Fuint 7)(DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value origin) /\
 Store.acc (7966%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit(Fuint 7)(DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value origin) /\
 Store.acc (7967%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit(Fuint 3)(DUTQueueFUOrigin.DUTQueueFUOrigin.field_value origin).
Proof.
 intros History state Root id Slot.
 have [store At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store
 choices k states tokens stores History id Slot.
 have [origins [_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources
 choices k states tokens stores History.
 have [older [inputs [past [pastorigins [view [Past [Same Capture]]]]]]]:=Witness id store At.
 have [position [Bound [Index [Word [Function InputFU]]]]]:=
 DUTQueueFUFunctionOriginIssue.DUTQueueFUFunctionOriginIssue.same_origin_instruction_function_fu
 choices id older inputs past pastorigins view Past.
 have [words [Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection
 choices k states tokens stores History.
 have [Instructions _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence
 choices k states tokens words Words state Root.
 have Instruction:=Instructions id Slot.
 have [Raw Observed]:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_raw_functions
 choices k states tokens stores History state Root id Slot.
 have CurrentFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu
 choices k states tokens stores History state Root id Slot.
 rewrite (Projection id) At in Instruction.
 rewrite At in Raw Observed CurrentFU.
 cbn [EXFunctionHistory.EXFunctionHistory.field_value] in Instruction, Raw, Observed, CurrentFU.
 rewrite Same in Instruction Raw Observed CurrentFU.
 exists (pastorigins position).
 rewrite Instruction Raw Observed CurrentFU Word Function InputFU.
 repeat split; reflexivity.
Qed.
Theorem execute_common_origin_fu choices initial_inputs initial k sample samples final :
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
 LoCircuit.LoCircuit.fit(Fuint 7)(DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value origin) /\
 Store.acc (7967%num)(LoCircuit.LoCircuit.current_values state)=
 LoCircuit.LoCircuit.fit(Fuint 3)(DUTQueueFUOrigin.DUTQueueFUOrigin.field_value origin).
Proof.
 intros Initialize Run.
 have [cycle [tokens [state [stores [Tokens [Root [Valid [History Functions]]]]]]]]:=
 EXFunctionHistory.EXFunctionHistory.execute_nonempty_samples_function_correspondence
 choices initial_inputs initial k sample samples final Initialize Run.
 exists cycle,tokens,state. split; first exact Tokens. split; first exact Root.
 exact (actual_ex_common_origin_fu choices cycle final tokens stores History state Root).
Qed.
Print Assumptions actual_ex_common_origin_fu.
Print Assumptions execute_common_origin_fu.
End EXFunctionFUJointHistory.
