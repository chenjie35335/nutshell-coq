From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MisaReferenceModeBindings NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane RFInitializationBase MisaJointEffectHistory ReferenceMisaReadMath.
Module MisaReferenceModeInvariant.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module B:=MisaReferenceModeBindings.MisaReferenceModeBindings.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module H:=MisaJointEffectHistory.MisaJointEffectHistory.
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
Lemma first_value choices initial_inputs initial phase inputs states(view:V.edge_view choices phase initial inputs states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]initial_inputs true=Some initial ->
 Store.acc 9631%num(A.lane_store view)=from_nat 8 0.
Proof.
 move=>Initialize.
 have[state[Root[_ Next]]]:=RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1[::lo_module_0]0%num[::][::]initial_inputs initial lo_module_0_ports lo_module_0_stmts 9631%num 8 8903%num B.mode_decl_prefix B.mode_decl_suffix Logic.eq_refl B.mode_decl_split B.mode_decl_after B.mode_pending_frame Initialize.
 have Carry:=A.lane_current_carry view 9631%num 8 8903%num B.mode_decl_prefix B.mode_decl_suffix state Root B.mode_decl_split B.mode_decl_after B.mode_pending_frame.
 by rewrite Carry Next.
Qed.
Theorem history_mode choices cycle states tokens origin events:
 H.history choices cycle states tokens origin events ->
 exists state,C.state_at[::]states=Some state /\
 (Store.acc 9631%num(C.current_values state)=from_nat 8 0 \/Store.acc 9631%num(C.current_values state)=from_nat 8 64).
Proof.
 move=>History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens origin events v0 v1 History IH Evaluate].
 - exists(V.view_state view). split;first exact(V.view_root view). left.
   exact(first_value choices initial_inputs initial(F.Cycle k)inputs states view Initialize).
 - have[state[Root Modes]]:=IH. rewrite(V.view_root v0)in Root. have Same:=Some_inj Root. subst state.
   exists(V.view_state v1). split;first exact(V.view_root v1).
   rewrite(adjacent choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1)(actual_next v0).
   case:(is_zero(Store.acc 8902%num(A.lane_store v0)));last by right.
   destruct Modes as[Zero|Full];[left;rewrite Zero|right;rewrite Full];reflexivity.
Qed.
Theorem actual_mode_cases choices cycle states tokens origin events previous inputs
 (view:V.edge_view choices(F.Cycle cycle)previous inputs states):
 H.history choices cycle states tokens origin events ->
 Store.acc 14551%num(A.lane_store view)=from_nat 8 0 \/Store.acc 14551%num(A.lane_store view)=from_nat 8 64.
Proof.
 move=>History. have[state[Root Modes]]:=history_mode choices cycle states tokens origin events History.
 rewrite(V.view_root view)in Root. have Same:=Some_inj Root. subst state.
 rewrite(actual_value view). destruct Modes as[Zero|Full];[left;rewrite Zero|right;rewrite Full];reflexivity.
Qed.
Theorem actual_read_cases choices cycle states tokens origin events previous inputs
 (view:V.edge_view choices(F.Cycle cycle)previous inputs states)old:
 H.history choices cycle states tokens origin events ->
 (Store.acc 14551%num(A.lane_store view)=from_nat 8 0 /\
 ReferenceMisaReadMath.ReferenceMisaReadMath.read_value(Store.acc 14551%num(A.lane_store view))old=zeros 64) \/
 (Store.acc 14551%num(A.lane_store view)=from_nat 8 64 /\
 ReferenceMisaReadMath.ReferenceMisaReadMath.read_value(Store.acc 14551%num(A.lane_store view))old=old).
Proof.
 move=>History. have Modes:=actual_mode_cases choices cycle states tokens origin events previous inputs view History.
 destruct Modes as[Zero|Full].
 - left. split;first exact Zero. by rewrite Zero /ReferenceMisaReadMath.ReferenceMisaReadMath.read_value.
 - right. split;first exact Full. by rewrite Full /ReferenceMisaReadMath.ReferenceMisaReadMath.read_value.
Qed.
Print Assumptions actual_next.
Print Assumptions history_mode.
Print Assumptions actual_mode_cases.
End MisaReferenceModeInvariant.
