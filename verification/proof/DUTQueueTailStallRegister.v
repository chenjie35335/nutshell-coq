From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTQueueTailBindings DUTQueueTailStallFlow DUTQueueTailStallView RFWriteCone.
Module QueueTailStallRegister.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTQueueTailBindings.DUTQueueTailBindings.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module Q:=RFWriteCone.RFWriteCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma next_tail_stall choices phase previous inputs states(view:V.edge_view choices phase previous inputs states)
 p0 p1 ready0 ready1 valid0 valid1 f0 f2 f3 :
 (valid0 && ready0)=false -> (valid1 && ready1)=false ->
 (forall identifier typ word, List.In (identifier,(typ,word)) (queue_tail_stall_frontier p0 p1 ready0 ready1 valid0 valid1 f0 f2 f3) ->
 Store.acc identifier (L.lane_store view)=word) ->
 Store.acc (2%num) (L.lane_store view)=[::false] ->
 Store.acc (312%num) (C.next_registers(V.view_state view))=[::p0;p1].
Proof.
 move=> No0 No1 Values Reset.
 have Gen:=queue_tail_stall_in_view choices phase previous inputs states view p0 p1 ready0 ready1 valid0 valid1 f0 f2 f3 No0 No1 Values.
 have [word [Value Next]]:=L.lane_driver_value view (312%num) 2 (60%num) B.tail_decl_prefix B.tail_decl_suffix B.tail_drive_prefix B.tail_drive_suffix B.tail_driver_body B.tail_decl_split B.tail_drive_split B.tail_reg_member B.tail_decl_before B.tail_decl_after B.tail_drive_after.
 rewrite(F.invalid_free_value B.tail_driver_body choices phase [::](F.ConnectionBody (312%num))(L.lane_store view)(V.view_types view) Logic.eq_refl) in Value.
 unfold B.tail_driver_body in Value. rewrite Q.value_mux in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (proj1 Gen) !Q.value_ref Reset in Value.
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change(Some(Store.acc (311%num)(L.lane_store view))=Some word) in Value.
 have Word:=Some_inj Value. rewrite -Word (proj2 Gen) in Next. exact Next.
Qed.
Print Assumptions next_tail_stall.
End QueueTailStallRegister.
