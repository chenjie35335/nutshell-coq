From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTQueueSlot0Bindings DUTQueueSlot0Flow DUTQueueSlot0View RFWriteCone.
Module QueueSlot0Push.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module B:=DUTQueueSlot0Bindings.DUTQueueSlot0Bindings.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module Q:=RFWriteCone.RFWriteCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Ltac push_member := cbn[queue_slot0_push_targets List.In];tauto.
Lemma next_func choices phase previous inputs states(view:V.edge_view choices phase previous inputs states) (w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999:bits) :
 (forall identifier typ word,List.In(identifier,(typ,word))(queue_slot0_push_frontier w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999)->Store.acc identifier(L.lane_store view)=word) ->
 Store.acc (2%num)(L.lane_store view)=[::false] ->
 Store.acc (848%num)(C.next_registers(V.view_state view))=from_nat 7 64.
Proof.
 move=> Values Reset.
 have Decoded:=queue_slot0_push_in_view choices phase previous inputs states view w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999 Values.
 have Gen : TE.vtyp (846%num)(V.view_types view)=Fuint 7 /\ Store.acc (846%num)(L.lane_store view)=from_nat 7 64.
 {apply Decoded. push_member. }
 have Zero : TE.vtyp (847%num)(V.view_types view)=Fuint 7 /\ Store.acc (847%num)(L.lane_store view)=from_nat 7 0.
 {apply Decoded. push_member. }
 have [word [Value Next]]:=L.lane_driver_value view (848%num) 7 (60%num) B.func_decl_prefix B.func_decl_suffix B.func_drive_prefix B.func_drive_suffix B.func_driver_body B.func_decl_split B.func_drive_split B.func_reg_member B.func_decl_before B.func_decl_after B.func_drive_after.
 rewrite(F.invalid_free_value B.func_driver_body choices phase [::](F.ConnectionBody (848%num))(L.lane_store view)(V.view_types view) Logic.eq_refl) in Value.
 unfold B.func_driver_body in Value. rewrite Q.value_mux in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (proj1 Gen)(proj1 Zero) !Q.value_ref Reset in Value.
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change(Some(Store.acc (846%num)(L.lane_store view))=Some word) in Value.
 have Word:=Some_inj Value. rewrite -Word (proj2 Gen) in Next. exact Next.
Qed.
Lemma next_fu choices phase previous inputs states(view:V.edge_view choices phase previous inputs states) (w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999:bits) :
 (forall identifier typ word,List.In(identifier,(typ,word))(queue_slot0_push_frontier w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999)->Store.acc identifier(L.lane_store view)=word) ->
 Store.acc (2%num)(L.lane_store view)=[::false] ->
 Store.acc (851%num)(C.next_registers(V.view_state view))=from_nat 3 0.
Proof.
 move=> Values Reset.
 have Decoded:=queue_slot0_push_in_view choices phase previous inputs states view w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999 Values.
 have Gen : TE.vtyp (849%num)(V.view_types view)=Fuint 3 /\ Store.acc (849%num)(L.lane_store view)=from_nat 3 0.
 {apply Decoded. push_member. }
 have Zero : TE.vtyp (850%num)(V.view_types view)=Fuint 3 /\ Store.acc (850%num)(L.lane_store view)=from_nat 3 0.
 {apply Decoded. push_member. }
 have [word [Value Next]]:=L.lane_driver_value view (851%num) 3 (60%num) B.fu_decl_prefix B.fu_decl_suffix B.fu_drive_prefix B.fu_drive_suffix B.fu_driver_body B.fu_decl_split B.fu_drive_split B.fu_reg_member B.fu_decl_before B.fu_decl_after B.fu_drive_after.
 rewrite(F.invalid_free_value B.fu_driver_body choices phase [::](F.ConnectionBody (851%num))(L.lane_store view)(V.view_types view) Logic.eq_refl) in Value.
 unfold B.fu_driver_body in Value. rewrite Q.value_mux in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (proj1 Gen)(proj1 Zero) !Q.value_ref Reset in Value.
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change(Some(Store.acc (849%num)(L.lane_store view))=Some word) in Value.
 have Word:=Some_inj Value. rewrite -Word (proj2 Gen) in Next. exact Next.
Qed.
Lemma next_dest choices phase previous inputs states(view:V.edge_view choices phase previous inputs states) (w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999:bits) :
 (forall identifier typ word,List.In(identifier,(typ,word))(queue_slot0_push_frontier w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999)->Store.acc identifier(L.lane_store view)=word) ->
 Store.acc (2%num)(L.lane_store view)=[::false] ->
 Store.acc (836%num)(C.next_registers(V.view_state view))=from_nat 5 1.
Proof.
 move=> Values Reset.
 have Decoded:=queue_slot0_push_in_view choices phase previous inputs states view w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999 Values.
 have Gen : TE.vtyp (834%num)(V.view_types view)=Fuint 5 /\ Store.acc (834%num)(L.lane_store view)=from_nat 5 1.
 {apply Decoded. push_member. }
 have Zero : TE.vtyp (835%num)(V.view_types view)=Fuint 5 /\ Store.acc (835%num)(L.lane_store view)=from_nat 5 0.
 {apply Decoded. push_member. }
 have [word [Value Next]]:=L.lane_driver_value view (836%num) 5 (60%num) B.dest_decl_prefix B.dest_decl_suffix B.dest_drive_prefix B.dest_drive_suffix B.dest_driver_body B.dest_decl_split B.dest_drive_split B.dest_reg_member B.dest_decl_before B.dest_decl_after B.dest_drive_after.
 rewrite(F.invalid_free_value B.dest_driver_body choices phase [::](F.ConnectionBody (836%num))(L.lane_store view)(V.view_types view) Logic.eq_refl) in Value.
 unfold B.dest_driver_body in Value. rewrite Q.value_mux in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (proj1 Gen)(proj1 Zero) !Q.value_ref Reset in Value.
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change(Some(Store.acc (834%num)(L.lane_store view))=Some word) in Value.
 have Word:=Some_inj Value. rewrite -Word (proj2 Gen) in Next. exact Next.
Qed.
Lemma next_wen choices phase previous inputs states(view:V.edge_view choices phase previous inputs states) (w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999:bits) :
 (forall identifier typ word,List.In(identifier,(typ,word))(queue_slot0_push_frontier w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999)->Store.acc identifier(L.lane_store view)=word) ->
 Store.acc (2%num)(L.lane_store view)=[::false] ->
 Store.acc (839%num)(C.next_registers(V.view_state view))=from_nat 1 1.
Proof.
 move=> Values Reset.
 have Decoded:=queue_slot0_push_in_view choices phase previous inputs states view w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999 Values.
 have Gen : TE.vtyp (837%num)(V.view_types view)=Fuint 1 /\ Store.acc (837%num)(L.lane_store view)=from_nat 1 1.
 {apply Decoded. push_member. }
 have Zero : TE.vtyp (838%num)(V.view_types view)=Fuint 1 /\ Store.acc (838%num)(L.lane_store view)=from_nat 1 0.
 {apply Decoded. push_member. }
 have [word [Value Next]]:=L.lane_driver_value view (839%num) 1 (60%num) B.wen_decl_prefix B.wen_decl_suffix B.wen_drive_prefix B.wen_drive_suffix B.wen_driver_body B.wen_decl_split B.wen_drive_split B.wen_reg_member B.wen_decl_before B.wen_decl_after B.wen_drive_after.
 rewrite(F.invalid_free_value B.wen_driver_body choices phase [::](F.ConnectionBody (839%num))(L.lane_store view)(V.view_types view) Logic.eq_refl) in Value.
 unfold B.wen_driver_body in Value. rewrite Q.value_mux in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (proj1 Gen)(proj1 Zero) !Q.value_ref Reset in Value.
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change(Some(Store.acc (837%num)(L.lane_store view))=Some word) in Value.
 have Word:=Some_inj Value. rewrite -Word (proj2 Gen) in Next. exact Next.
Qed.
Lemma next_instr choices phase previous inputs states(view:V.edge_view choices phase previous inputs states) (w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999:bits) :
 (forall identifier typ word,List.In(identifier,(typ,word))(queue_slot0_push_frontier w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999)->Store.acc identifier(L.lane_store view)=word) ->
 Store.acc (2%num)(L.lane_store view)=[::false] ->
 Store.acc (974%num)(C.next_registers(V.view_state view))=from_nat 64 3211443.
Proof.
 move=> Values Reset.
 have Decoded:=queue_slot0_push_in_view choices phase previous inputs states view w836 w839 w848 w851 w974 w2907 w2909 w2915 w2917 w2999 Values.
 have Gen : TE.vtyp (972%num)(V.view_types view)=Fuint 64 /\ Store.acc (972%num)(L.lane_store view)=from_nat 64 3211443.
 {apply Decoded. push_member. }
 have Zero : TE.vtyp (973%num)(V.view_types view)=Fuint 64 /\ Store.acc (973%num)(L.lane_store view)=from_nat 64 0.
 {apply Decoded. push_member. }
 have [word [Value Next]]:=L.lane_driver_value view (974%num) 64 (60%num) B.instr_decl_prefix B.instr_decl_suffix B.instr_drive_prefix B.instr_drive_suffix B.instr_driver_body B.instr_decl_split B.instr_drive_split B.instr_reg_member B.instr_decl_before B.instr_decl_after B.instr_drive_after.
 rewrite(F.invalid_free_value B.instr_driver_body choices phase [::](F.ConnectionBody (974%num))(L.lane_store view)(V.view_types view) Logic.eq_refl) in Value.
 unfold B.instr_driver_body in Value. rewrite Q.value_mux in Value. cbn[LoFirrtl.type_of_fexpr] in Value.
 rewrite (proj1 Gen)(proj1 Zero) !Q.value_ref Reset in Value.
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change(Some(Store.acc (972%num)(L.lane_store view))=Some word) in Value.
 have Word:=Some_inj Value. rewrite -Word (proj2 Gen) in Next. exact Next.
Qed.
Print Assumptions next_func.
Print Assumptions next_fu.
Print Assumptions next_dest.
Print Assumptions next_wen.
Print Assumptions next_instr.
End QueueSlot0Push.
