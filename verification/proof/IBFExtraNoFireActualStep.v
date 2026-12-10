From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFExtraNoFireClassification IBFExtraNoFireReady IBFExtraTwoNoFireReady DUTIBFStateBindings IBFCarryPCBindings IBFExtraOffsetRegisterStep.
Module IBFExtraNoFireActualStep.
Module N:=IBFExtraNoFireClassification.IBFExtraNoFireClassification.
Module Q:=IBFExtraNoFireReady.IBFExtraNoFireReady.
Module Z:=IBFExtraTwoNoFireReady.IBFExtraTwoNoFireReady.
Module B:=DUTIBFControlFields.DUTIBFControlFields.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module ST:=DUTIBFStateBindings.DUTIBFStateBindings.
Module PC:=IBFCarryPCBindings.IBFCarryPCBindings.
Module H:=IBFCarryPCOwnerHistory.IBFCarryPCOwnerHistory.
Module I:=IBFExtraTwoInverseControl.IBFExtraTwoInverseControl.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module O:=IBFOffsetRegisterBindings.IBFOffsetRegisterBindings.
Module F:=LoFormalExpr.LoFormalExpr.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids TE.vtyp.
Lemma next_offset{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 (lsb(Store.acc 46226%num(A.lane_store view))&&lsb(Store.acc 46490%num(A.lane_store view)))=false ->
 is_zero(Store.acc 46571%num(A.lane_store view))=true ->
 Store.acc 51292%num(C.next_registers(V.view_state view))=C.fit(Fuint 3)(Store.acc 51292%num(A.lane_store view)).
Proof.
 move=>NoFire Reset. have Control:=I.nofire_offset view NoFire.
 have[word[Value Next]]:=A.lane_driver_value view 51292%num 3 46572%num O.offset_decl_prefix O.offset_decl_suffix O.offset_drive_prefix O.offset_drive_suffix O.offset_driver_body O.offset_decl_split O.offset_drive_split O.offset_reg_member O.offset_decl_before O.offset_decl_after O.offset_drive_after.
 rewrite(F.invalid_free_value O.offset_driver_body choices phase[::](F.ConnectionBody 51292%num)(A.lane_store view)(V.view_types view)Logic.eq_refl)in Value.
 unfold O.offset_driver_body in Value. rewrite P.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite(I.actual_type view 51291%num(Fuint 3)ltac:(cbn[I.fields List.In];tauto))!P.value_ref P.value_literal Reset in Value.
 cbn[Nat.max Nat.sub]in Value. rewrite ?zext0 in Value.
 change(Some(Store.acc 51291%num(A.lane_store view))=Some word)in Value.
 injection Value as Same. by rewrite Next -Same Control P.fit_idempotent.
Qed.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 Store.acc 51294%num(A.lane_store before)=from_nat 2 1 ->
 (lsb(Store.acc 46226%num(A.lane_store before))&&lsb(Store.acc 46490%num(A.lane_store before)))=false ->
 Store.acc 46488%num(A.lane_store before)=[::false] ->
 is_zero(Store.acc 46571%num(A.lane_store before))=true ->
 (Store.acc 51294%num(A.lane_store after)=from_nat 2 1 /\
 Store.acc 51292%num(A.lane_store after)=C.fit(Fuint 3)(Store.acc 51292%num(A.lane_store before)) /\
 (Store.acc 46570%num(A.lane_store before)=[::false] \/Store.acc 46318%num(A.lane_store before)=[::false])) \/
 (exists wait3,Store.acc 51294%num(A.lane_store after)=from_nat 2(if wait3 then 3 else 2) /\
 H.overwrite(A.lane_store before)=true /\
 Store.acc 51288%num(A.lane_store after)=C.fit(Fuint 39)(Store.acc 51299%num(A.lane_store before))).
Proof.
 move=>State NoFire Mask Reset.
 have StateCarry:=A.lane_current_carry after 51294%num 2 46572%num ST.state_decl_prefix ST.state_decl_suffix(V.view_state before)(V.view_root before)ST.state_decl_split ST.state_decl_after IBFExtraOffsetRegisterStep.IBFExtraOffsetRegisterStep.state_pending_frame.
 have OffsetCarry:=A.lane_current_carry after 51292%num 3 46572%num O.offset_decl_prefix O.offset_decl_suffix(V.view_state before)(V.view_root before)O.offset_decl_split O.offset_decl_after O.offset_pending_frame.
 have PCRCarry:=A.lane_current_carry after 51288%num 39 46572%num PC.pc_decl_prefix PC.pc_decl_suffix(V.view_state before)(V.view_root before)PC.pc_decl_split PC.pc_decl_after PC.pc_pending_frame.
 have Rule:=N.actual_next before State NoFire Mask. rewrite Reset /N.candidate in Rule.
 have Cases:Store.acc 51294%num(C.next_registers(V.view_state before))=from_nat 2 1 \/
 Store.acc 51294%num(C.next_registers(V.view_state before))=from_nat 2 2 \/
 Store.acc 51294%num(C.next_registers(V.view_state before))=from_nat 2 3.
 { rewrite Rule. case:(is_zero(Store.acc 51391%num(A.lane_store before)));case:(is_zero(Store.acc 51397%num(A.lane_store before)));tauto. }
 destruct Cases as[Hold|[Wait2|Wait3]].
 - left. split;first by rewrite StateCarry Hold. split;first by rewrite OffsetCarry(next_offset before NoFire Reset).
   have[input Input]:=Z.one_connection before 46570%num 46569%num 15596 ltac:(cbn[B.connections List.In];tauto)ltac:(apply B.field_type;cbn[B.typed_fields List.In];tauto).
   destruct input;last by left. right. exact(Q.actual_ready before State NoFire Mask Input Reset Hold).
 - right. exists false. have[_[Overwrite Saved]]:=N.waiting_pcr before false State NoFire Mask Wait2.
   split;first by rewrite StateCarry Wait2. split;first exact Overwrite. by rewrite PCRCarry Saved.
 - right. exists true. have[_[Overwrite Saved]]:=N.waiting_pcr before true State NoFire Mask Wait3.
   split;first by rewrite StateCarry Wait3. split;first exact Overwrite. by rewrite PCRCarry Saved.
Qed.
Print Assumptions actual_two_views.
End IBFExtraNoFireActualStep.
