From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ActualFlatEdgeView ActualRegisterLane DUTFrontendPipelineBits DUTFrontendPipelineStep DUTFrontendPipelineBindings DUTFrontendPipelineControl MDUResetFrontendFields MDUResetRegisterZero FetchQueueRegisterBindings FetchQueueFields.
Module MDUResetFrontendWarmup.
Theorem empty_invalid_stays_invalid {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 46314%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 46314%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=>Old Empty.
 have[iv[ir[c[f[r[Front Reset]]]]]]:=DUTFrontendPipelineBits.DUTFrontendPipelineBits.actual_frontier view false Old.
 have[_ Input]:=DUTFrontendPipelineStep.DUTFrontendPipelineStep.field_fact _ _ _ 46226%num(Fuint 1)[::iv] Front ltac:(cbn[DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier List.In];tauto).
 rewrite Empty in Input. inversion Input;subst iv.
 have Next:=DUTFrontendPipelineStep.DUTFrontendPipelineStep.actual_next_valid view false false ir c f r Front Reset.
 destruct r,f;exact Next.
Qed.
Theorem no_input_two_views choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 46314%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::false] ->
 Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::false] ->
 Store.acc 2223%num(ActualRegisterLane.ActualRegisterLane.lane_store v0)=[::false] /\
 Store.acc 2223%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::false].
Proof.
 move=>Old Empty. split;first exact(MDUResetFrontendFields.MDUResetFrontendFields.pipeline_invalid_disables_idu v0 Old).
 apply(MDUResetFrontendFields.MDUResetFrontendFields.pipeline_invalid_disables_idu v1).
 rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 46314%num 1 1344%num DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_prefix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_suffix (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_split DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_after DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_pending_frame).
 exact(empty_invalid_stays_invalid v0 Old Empty).
Qed.
Theorem reset_next_valid {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 46314%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 1.
Proof.
 move=>Reset. have[Front Queue]:=MDUResetFrontendFields.MDUResetFrontendFields.reset_aliases view.
 have LocalReset:is_zero(Store.acc 1343%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Front.
 exact(MDUResetRegisterZero.MDUResetRegisterZero.zero_reset_next view 46314%num 1 1344%num 1343%num 46313%num
 DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_prefix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_suffix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_drive_prefix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_drive_suffix
 DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_split DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_drive_split DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_reg_member DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_before DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_after DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_drive_after LocalReset).
Qed.
Print Assumptions reset_next_valid.
Theorem reset_next_head {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 47263%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 2.
Proof.
 move=>Reset. have[Front Queue]:=MDUResetFrontendFields.MDUResetFrontendFields.reset_aliases view.
 have LocalReset:is_zero(Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Queue.
 exact(MDUResetRegisterZero.MDUResetRegisterZero.zero_reset_next view 47263%num 2 46400%num 46399%num 47262%num
 FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_suffix FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_drive_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_drive_suffix
 FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_drive_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_reg_member FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_before FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_after FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_drive_after LocalReset).
Qed.
Print Assumptions reset_next_head.
Theorem reset_next_tail {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 47261%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 2.
Proof.
 move=>Reset. have[Front Queue]:=MDUResetFrontendFields.MDUResetFrontendFields.reset_aliases view.
 have LocalReset:is_zero(Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Queue.
 exact(MDUResetRegisterZero.MDUResetRegisterZero.zero_reset_next view 47261%num 2 46400%num 46399%num 47260%num
 FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_suffix FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_drive_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_drive_suffix
 FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_drive_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_reg_member FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_before FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_after FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_drive_after LocalReset).
Qed.
Print Assumptions reset_next_tail.
Theorem reset_next_full {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 47259%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=zeros 1.
Proof.
 move=>Reset. have[Front Queue]:=MDUResetFrontendFields.MDUResetFrontendFields.reset_aliases view.
 have LocalReset:is_zero(Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Queue.
 exact(MDUResetRegisterZero.MDUResetRegisterZero.zero_reset_next view 47259%num 1 46400%num 46399%num 47258%num
 FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_suffix FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_drive_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_drive_suffix
 FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_drive_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_reg_member FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_before FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_after FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_drive_after LocalReset).
Qed.
Print Assumptions reset_next_full.
Theorem reset_following_frontend choices p0 p1 older i0 s0 i1 s1
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 Store.acc 46314%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::false] /\
 Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::false].
Proof.
 move=>Reset.
 have V:Store.acc 46314%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::false].
 { rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 46314%num 1 1344%num DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_prefix DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_suffix (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_split DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_decl_after DUTFrontendPipelineBindings.DUTFrontendPipelineBindings.valid_pending_frame).
   exact(reset_next_valid v0 Reset). }
 have H:Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=zeros 2.
 { rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 47263%num 2 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_suffix (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.head_decl_after (FetchQueueFields.FetchQueueFields.register_pending_frame 47263%num ltac:(cbn[FetchQueueFields.FetchQueueFields.registers List.In];tauto))).
   exact(reset_next_head v0 Reset). }
 have T:Store.acc 47261%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=zeros 2.
 { rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 47261%num 2 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_suffix (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.tail_decl_after (FetchQueueFields.FetchQueueFields.register_pending_frame 47261%num ltac:(cbn[FetchQueueFields.FetchQueueFields.registers List.In];tauto))).
   exact(reset_next_tail v0 Reset). }
 have F:Store.acc 47259%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::false].
 { rewrite(ActualRegisterLane.ActualRegisterLane.lane_current_carry v1 47259%num 1 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_suffix (ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0) FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.full_decl_after (FetchQueueFields.FetchQueueFields.register_pending_frame 47259%num ltac:(cbn[FetchQueueFields.FetchQueueFields.registers List.In];tauto))).
   exact(reset_next_full v0 Reset). }
 exact(conj V(proj2(MDUResetFrontendFields.MDUResetFrontendFields.empty_fetch_disables_ibf v1 H T F))).
Qed.
Theorem reset_two_idu_bubbles choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2):
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store v0))=false ->
 Store.acc 2223%num(ActualRegisterLane.ActualRegisterLane.lane_store v1)=[::false] /\
 Store.acc 2223%num(ActualRegisterLane.ActualRegisterLane.lane_store v2)=[::false].
Proof.
 move=>Reset. have[V Empty]:=reset_following_frontend choices p0 p1 older i0 s0 i1 s1 v0 v1 Reset.
 exact(no_input_two_views choices p1 p2 s0 i1 s1 i2 s2 v1 v2 V Empty).
Qed.
Print Assumptions reset_following_frontend.
Print Assumptions reset_two_idu_bubbles.
Print Assumptions empty_invalid_stays_invalid.
Print Assumptions no_input_two_views.
End MDUResetFrontendWarmup.
