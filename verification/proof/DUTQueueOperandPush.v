From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTQueueOperandBindings DUTQueueOperandPushFlow DUTQueueOperandPushView RFWriteCone.
Module QueueOperandPush.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTQueueOperandBindings.DUTQueueOperandBindings.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module Q:=RFWriteCone.RFWriteCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Ltac push_member := cbn[queue_operand_slot0_push_targets List.In];tauto.
Lemma next_src1 choices phase previous inputs states(view:V.edge_view choices phase previous inputs states) (w842 w845 w854 w857 w2911 w2913 w2919 w2921:bits) :
 (forall identifier typ word,List.In(identifier,(typ,word))(queue_operand_slot0_push_frontier w842 w845 w854 w857 w2911 w2913 w2919 w2921)->Store.acc identifier(L.lane_store view)=word) ->
 Store.acc (2%num)(L.lane_store view)=[::false] ->
 Store.acc (857%num)(C.next_registers(V.view_state view))=from_nat 1 0.
Proof.
 move=> Values Reset.
 have Decoded:=queue_operand_slot0_push_in_view choices phase previous inputs states view w842 w845 w854 w857 w2911 w2913 w2919 w2921 Values.
 have Gen : TE.vtyp (855%num)(V.view_types view)=Fuint 1 /\ Store.acc (855%num)(L.lane_store view)=from_nat 1 0.
 {apply Decoded. push_member. }
 have Zero : TE.vtyp (856%num)(V.view_types view)=Fuint 1 /\ Store.acc (856%num)(L.lane_store view)=from_nat 1 0.
 {apply Decoded. push_member. }
 have [word [Value Next]]:=L.lane_driver_value view (857%num) 1 (60%num) B.src1_decl_prefix B.src1_decl_suffix B.src1_drive_prefix B.src1_drive_suffix B.src1_driver_body B.src1_decl_split B.src1_drive_split B.src1_reg_member B.src1_decl_before B.src1_decl_after B.src1_drive_after.
 rewrite(F.invalid_free_value B.src1_driver_body choices phase [::](F.ConnectionBody (857%num))(L.lane_store view)(V.view_types view) Logic.eq_refl) in Value.
 unfold B.src1_driver_body in Value. rewrite Q.value_mux in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (proj1 Gen)(proj1 Zero) !Q.value_ref Reset in Value.
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change(Some(Store.acc (855%num)(L.lane_store view))=Some word) in Value.
 have Word:=Some_inj Value. rewrite -Word (proj2 Gen) in Next. exact Next.
Qed.
Lemma next_src2 choices phase previous inputs states(view:V.edge_view choices phase previous inputs states) (w842 w845 w854 w857 w2911 w2913 w2919 w2921:bits) :
 (forall identifier typ word,List.In(identifier,(typ,word))(queue_operand_slot0_push_frontier w842 w845 w854 w857 w2911 w2913 w2919 w2921)->Store.acc identifier(L.lane_store view)=word) ->
 Store.acc (2%num)(L.lane_store view)=[::false] ->
 Store.acc (854%num)(C.next_registers(V.view_state view))=from_nat 1 0.
Proof.
 move=> Values Reset.
 have Decoded:=queue_operand_slot0_push_in_view choices phase previous inputs states view w842 w845 w854 w857 w2911 w2913 w2919 w2921 Values.
 have Gen : TE.vtyp (852%num)(V.view_types view)=Fuint 1 /\ Store.acc (852%num)(L.lane_store view)=from_nat 1 0.
 {apply Decoded. push_member. }
 have Zero : TE.vtyp (853%num)(V.view_types view)=Fuint 1 /\ Store.acc (853%num)(L.lane_store view)=from_nat 1 0.
 {apply Decoded. push_member. }
 have [word [Value Next]]:=L.lane_driver_value view (854%num) 1 (60%num) B.src2_decl_prefix B.src2_decl_suffix B.src2_drive_prefix B.src2_drive_suffix B.src2_driver_body B.src2_decl_split B.src2_drive_split B.src2_reg_member B.src2_decl_before B.src2_decl_after B.src2_drive_after.
 rewrite(F.invalid_free_value B.src2_driver_body choices phase [::](F.ConnectionBody (854%num))(L.lane_store view)(V.view_types view) Logic.eq_refl) in Value.
 unfold B.src2_driver_body in Value. rewrite Q.value_mux in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (proj1 Gen)(proj1 Zero) !Q.value_ref Reset in Value.
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change(Some(Store.acc (852%num)(L.lane_store view))=Some word) in Value.
 have Word:=Some_inj Value. rewrite -Word (proj2 Gen) in Next. exact Next.
Qed.
Lemma next_rs1 choices phase previous inputs states(view:V.edge_view choices phase previous inputs states) (w842 w845 w854 w857 w2911 w2913 w2919 w2921:bits) :
 (forall identifier typ word,List.In(identifier,(typ,word))(queue_operand_slot0_push_frontier w842 w845 w854 w857 w2911 w2913 w2919 w2921)->Store.acc identifier(L.lane_store view)=word) ->
 Store.acc (2%num)(L.lane_store view)=[::false] ->
 Store.acc (845%num)(C.next_registers(V.view_state view))=from_nat 5 2.
Proof.
 move=> Values Reset.
 have Decoded:=queue_operand_slot0_push_in_view choices phase previous inputs states view w842 w845 w854 w857 w2911 w2913 w2919 w2921 Values.
 have Gen : TE.vtyp (843%num)(V.view_types view)=Fuint 5 /\ Store.acc (843%num)(L.lane_store view)=from_nat 5 2.
 {apply Decoded. push_member. }
 have Zero : TE.vtyp (844%num)(V.view_types view)=Fuint 5 /\ Store.acc (844%num)(L.lane_store view)=from_nat 5 0.
 {apply Decoded. push_member. }
 have [word [Value Next]]:=L.lane_driver_value view (845%num) 5 (60%num) B.rs1_decl_prefix B.rs1_decl_suffix B.rs1_drive_prefix B.rs1_drive_suffix B.rs1_driver_body B.rs1_decl_split B.rs1_drive_split B.rs1_reg_member B.rs1_decl_before B.rs1_decl_after B.rs1_drive_after.
 rewrite(F.invalid_free_value B.rs1_driver_body choices phase [::](F.ConnectionBody (845%num))(L.lane_store view)(V.view_types view) Logic.eq_refl) in Value.
 unfold B.rs1_driver_body in Value. rewrite Q.value_mux in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (proj1 Gen)(proj1 Zero) !Q.value_ref Reset in Value.
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change(Some(Store.acc (843%num)(L.lane_store view))=Some word) in Value.
 have Word:=Some_inj Value. rewrite -Word (proj2 Gen) in Next. exact Next.
Qed.
Lemma next_rs2 choices phase previous inputs states(view:V.edge_view choices phase previous inputs states) (w842 w845 w854 w857 w2911 w2913 w2919 w2921:bits) :
 (forall identifier typ word,List.In(identifier,(typ,word))(queue_operand_slot0_push_frontier w842 w845 w854 w857 w2911 w2913 w2919 w2921)->Store.acc identifier(L.lane_store view)=word) ->
 Store.acc (2%num)(L.lane_store view)=[::false] ->
 Store.acc (842%num)(C.next_registers(V.view_state view))=from_nat 5 3.
Proof.
 move=> Values Reset.
 have Decoded:=queue_operand_slot0_push_in_view choices phase previous inputs states view w842 w845 w854 w857 w2911 w2913 w2919 w2921 Values.
 have Gen : TE.vtyp (840%num)(V.view_types view)=Fuint 5 /\ Store.acc (840%num)(L.lane_store view)=from_nat 5 3.
 {apply Decoded. push_member. }
 have Zero : TE.vtyp (841%num)(V.view_types view)=Fuint 5 /\ Store.acc (841%num)(L.lane_store view)=from_nat 5 0.
 {apply Decoded. push_member. }
 have [word [Value Next]]:=L.lane_driver_value view (842%num) 5 (60%num) B.rs2_decl_prefix B.rs2_decl_suffix B.rs2_drive_prefix B.rs2_drive_suffix B.rs2_driver_body B.rs2_decl_split B.rs2_drive_split B.rs2_reg_member B.rs2_decl_before B.rs2_decl_after B.rs2_drive_after.
 rewrite(F.invalid_free_value B.rs2_driver_body choices phase [::](F.ConnectionBody (842%num))(L.lane_store view)(V.view_types view) Logic.eq_refl) in Value.
 unfold B.rs2_driver_body in Value. rewrite Q.value_mux in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (proj1 Gen)(proj1 Zero) !Q.value_ref Reset in Value.
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change(Some(Store.acc (840%num)(L.lane_store view))=Some word) in Value.
 have Word:=Some_inj Value. rewrite -Word (proj2 Gen) in Next. exact Next.
Qed.
Print Assumptions next_src1.
Print Assumptions next_src2.
Print Assumptions next_rs1.
Print Assumptions next_rs2.
End QueueOperandPush.
