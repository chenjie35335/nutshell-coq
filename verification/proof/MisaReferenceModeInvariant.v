From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.

(* Archived register and wire facts for this module only. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoRFRegisterFacts TLBRegisterProjection OriginalX0Assertion.
From NutProof Require MscratchHistoryFrames NutCoreValidIfTypeTable.
From NutProof Require Import DUTAdd64Membership.
Module MisaReferenceModeBindings.
Strategy -100 [nut_pending nut_initial_known].
Definition mode_driver_body : fexpr VarOrder.T := @Emux VarOrder.T (@Eref VarOrder.T 8902%num)(@Eref VarOrder.T 9783%num)(@Eref VarOrder.T 9782%num).
Definition mode_decl_prefix := take 54210 lo_module_0_stmts.
Definition mode_decl_suffix := drop 54211 lo_module_0_stmts.
Lemma mode_decl_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54210 = @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9631%num) 8 (8903%num)).
Proof. vm_compute. reflexivity. Qed.
Lemma mode_decl_bound : 54210 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_decl_split : lo_module_0_stmts = mode_decl_prefix ++ (@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (9631%num) 8 (8903%num)))::mode_decl_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mode_decl_bound) mode_decl_nth. reflexivity. Qed.
Definition mode_drive_prefix := take 54595 lo_module_0_stmts.
Definition mode_drive_suffix := drop 54596 lo_module_0_stmts.
Lemma mode_drive_nth : nth (@Sskip VarOrder.T) lo_module_0_stmts 54595 = @Sfcnct VarOrder.T (9631%num) mode_driver_body.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_drive_bound : 54595 < size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_drive_split : lo_module_0_stmts = mode_drive_prefix ++ (@Sfcnct VarOrder.T (9631%num) mode_driver_body)::mode_drive_suffix.
Proof. rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ mode_drive_bound) mode_drive_nth. reflexivity. Qed.
Lemma mode_is_reg : (9631%num) \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_initial_known : (9631%num) \in nut_initial_known.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_decl_before : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9631%num)) mode_decl_prefix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_decl_after : all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (9631%num)) mode_decl_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_drive_after : all (register_outside (9631%num)) mode_drive_suffix = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mode_pending_frame:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 9631%num)nut_pending.
Proof. exact(MscratchHistoryFrames.MscratchHistoryFrames.initial_known_pending_frame _ mode_initial_known). Qed.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_44148;lo_module_0_stmt_51779;lo_module_0_stmt_54093;lo_module_0_stmt_54312;lo_module_0_stmt_54313;lo_module_0_stmt_54676].
Definition positions : seq nat := [::44148;51779;54093;54312;54313;54676].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (OX_N.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (OX_N.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Definition checked_wires:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 |Some table=>all(fun id=>TE.find id table==Some(Fuint 8))[::9632%num;9782%num]|None=>false end.
Lemma canonical_wires:checked_wires=true.
Proof. vm_compute. reflexivity. Qed.
End MisaReferenceModeBindings.

Module MisaReferenceModeInvariant.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module B:=MisaReferenceModeBindings.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Let store:=A.lane_store view.
Let te:=V.view_types view.
Lemma wire_type id:List.In id[::9632%num;9782%num] ->TE.vtyp id te=Fuint 8.
Proof.
 move=>Member. destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=B.canonical_wires. unfold B.checked_wires in Check. rewrite Run in Check.
 have Found:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member.
 move/eqP:Found=>Found. exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run id(Fuint 8)Found).
Qed.
Lemma node_at index sink body:List.nth_error B.statements index=Some(@Snode VarOrder.T sink body) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::]te store sink body.
Proof. move=>Found. apply List.nth_error_In in Found. exact(V.view_nodes view sink body(B.pending _ Found)). Qed.
Lemma actual_value:Store.acc 14551%num store=C.fit(Fuint 8)(Store.acc 9631%num store).
Proof.
 have WireType:=wire_type 9632%num ltac:(left;reflexivity).
 have Alias:=A.lane_reference_connection view 9632%num 9631%num 8 ltac:(apply B.pending;unfold B.statements;do 5 right;left;reflexivity)WireType.
 have Node:=node_at 0 14551%num _ Logic.eq_refl.
 have[_ Saved]:=P.node_legacy choices phase[::]te store 14551%num _ Node Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Saved. rewrite WireType P.value_ref in Saved.
 by rewrite Saved Alias P.fit_idempotent.
Qed.
Lemma actual_next:Store.acc 9631%num(C.next_registers(V.view_state view))=
 if is_zero(Store.acc 8902%num store)then C.fit(Fuint 8)(Store.acc 9631%num store)else from_nat 8 64.
Proof.
 have Type9632:=wire_type 9632%num ltac:(left;reflexivity).
 have Type9782:=wire_type 9782%num ltac:(right;left;reflexivity).
 have Node14551:=node_at 0 14551%num _ Logic.eq_refl.
 have[Type14551 _]:=P.node_legacy choices phase[::]te store 14551%num _ Node14551 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Type14551. rewrite Type9632 in Type14551.
 have Node10172:=node_at 1 10172%num _ Logic.eq_refl.
 have[_ Saved10172]:=P.node_legacy choices phase[::]te store 10172%num _ Node10172 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Saved10172. rewrite Type14551 P.value_ref actual_value P.fit_idempotent in Saved10172.
 have Alias9782:=A.lane_reference_connection view 9782%num 10172%num 8 ltac:(apply B.pending;unfold B.statements;do 2 right;left;reflexivity)Type9782.
 rewrite Saved10172 P.fit_idempotent in Alias9782.
 have Node10115:=node_at 3 10115%num _ Logic.eq_refl.
 have[Type10115 Saved10115]:=P.node_legacy choices phase[::]te store 10115%num _ Node10115 Logic.eq_refl.
 change(Store.acc 10115%num store=from_nat 8 64)in Saved10115.
 have Node9783:=node_at 4 9783%num _ Logic.eq_refl.
 have[Type9783 Saved9783]:=P.node_legacy choices phase[::]te store 9783%num _ Node9783 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in Type9783,Saved9783. rewrite Type10115 in Type9783,Saved9783.
 rewrite P.value_ref Saved10115 in Saved9783.
 change(Store.acc 9783%num store=from_nat 8 64)in Saved9783.
 have[word[Value Next]]:=A.lane_driver_value view 9631%num 8 8903%num B.mode_decl_prefix B.mode_decl_suffix B.mode_drive_prefix B.mode_drive_suffix B.mode_driver_body B.mode_decl_split B.mode_drive_split B.mode_is_reg B.mode_decl_before B.mode_decl_after B.mode_drive_after.
 rewrite(F.invalid_free_value B.mode_driver_body choices phase[::](F.ConnectionBody 9631%num)store te Logic.eq_refl)in Value.
 have Word:=Some_inj Value. rewrite -Word in Next. rewrite Next /B.mode_driver_body P.value_mux.
 cbn[LoFirrtl.type_of_fexpr]. rewrite Type9783 Type9782 !P.value_ref.
 cbn[Nat.max Nat.sub]. rewrite ?zext0 Saved9783 Alias9782.
 cbn[LoFirrtl.type_of_fexpr Nat.max Nat.sub]. rewrite ?zext0.
 case:(is_zero(Store.acc 8902%num store));first exact(P.fit_idempotent _ _). reflexivity.
Qed.
End Actual.
Lemma adjacent choices p0 p1 older i0 s0 i1 s1(v0:V.edge_view choices p0 older i0 s0)(v1:V.edge_view choices p1 s0 i1 s1):
 Store.acc 9631%num(A.lane_store v1)=Store.acc 9631%num(C.next_registers(V.view_state v0)).
Proof. exact(A.lane_current_carry v1 9631%num 8 8903%num B.mode_decl_prefix B.mode_decl_suffix(V.view_state v0)(V.view_root v0)B.mode_decl_split B.mode_decl_after B.mode_pending_frame). Qed.
Print Assumptions actual_value.
Print Assumptions actual_next.
Print Assumptions adjacent.
End MisaReferenceModeInvariant.
