From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTLoadResultRouteBindings DUTLoadResultRouteTypes DUTLSUForwardWriteback WBUFiveLaneContract WBUFiveLaneBindings.
Module DUTLoadResultRoute.
Module B:=DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.
Module T:=DUTLoadResultRouteTypes.DUTLoadResultRouteTypes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=unfold B.statements;repeat(first[left;reflexivity|right]).
Ltac typ:=first[apply B.wire_type;unfold B.wires;cbn[List.In];tauto|apply T.node_type;unfold T.targets;cbn[List.In];tauto].
Definition selected_data store :=
 if is_zero(Store.acc 44996%num store) then
   if is_zero(Store.acc 44998%num store) then
     if is_zero(Store.acc 45304%num store) then
       C.fit(Fuint 64)(Store.acc 1064%num store)
     else C.fit(Fuint 64)(Store.acc 45303%num store)
   else C.fit(Fuint 64)(Store.acc 44935%num store)
 else C.fit(Fuint 64)(zext 63(Store.acc 44995%num store)).
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Let store:=L.lane_store view.
Lemma alias sink source width:List.In(@Sfcnct VarOrder.T sink(@Eref VarOrder.T source))B.statements ->List.In(sink,Fuint width)B.wires ->
 Store.acc sink store=C.fit(Fuint width)(Store.acc source store).
Proof. move=>Member Ty. exact(L.lane_reference_connection view _ _ _ (B.member_pending _ Member)(B.wire_type choices phase previous inputs states view _ _ Ty)). Qed.
Ltac alias_proof:=apply alias;[member|unfold B.wires;cbn[List.In];tauto].
Theorem raw_backend:Store.acc 44944%num store=C.fit(Fuint 64)(Store.acc 1064%num store).
Proof.
 have A:Store.acc 7946%num store=C.fit(Fuint 64)(Store.acc 1064%num store) by alias_proof.
 have D:Store.acc 41562%num store=C.fit(Fuint 64)(Store.acc 7946%num store) by alias_proof.
 have I:Store.acc 44944%num store=C.fit(Fuint 64)(Store.acc 41562%num store) by alias_proof.
 by rewrite I D A !P.fit_idempotent.
Qed.
Lemma mux64 sink condition left right:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T condition)(@Eref VarOrder.T left)(@Eref VarOrder.T right)))B.statements ->
 TE.vtyp left(V.view_types view)=Fuint 64 ->TE.vtyp right(V.view_types view)=Fuint 64 ->
 Store.acc sink store=C.fit(Fuint 64)(if is_zero(Store.acc condition store)then Store.acc right store else Store.acc left store).
Proof.
 move=>Member Left Right.
 have N:=V.view_nodes view _ _ (B.member_pending _ Member).
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 rewrite(P.value_mux64 (@Eref VarOrder.T condition)(@Eref VarOrder.T left)(@Eref VarOrder.T right)store(V.view_types view)Left Right)in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite Left Right !P.value_ref in Value. exact Value.
Qed.
Lemma full_word:Store.acc 45302%num store=C.fit(Fuint 64)(Store.acc 1064%num store).
Proof.
 have N:=V.view_nodes view 45302%num (@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 44944%num))ltac:(apply B.member_pending;member).
 have[_ Value]:=P.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 change(Store.acc 45302%num store=C.fit(Fuint 64)(extract 63 0(Store.acc 44944%num store)))in Value.
 have Extract word:extract 63 0 word=low 64 word.
 { symmetry. exact(@low_as_extract 64 word erefl). }
 rewrite Extract P.fit_uint_low low_low in Value;last reflexivity.
 by rewrite Value raw_backend -P.fit_uint_low P.fit_idempotent.
Qed.
Theorem actual_result_cases:Store.acc 41694%num store=selected_data store.
Proof.
 have Inner:=mux64 45256%num 45304%num 45303%num 45302%num ltac:(member)ltac:(typ)ltac:(typ).
 have Outer:=mux64 44994%num 44998%num 44935%num 44997%num ltac:(member)ltac:(typ)ltac:(typ).
 have N:=V.view_nodes view 44982%num (@Emux VarOrder.T(@Eref VarOrder.T 44996%num)(@Eref VarOrder.T 44995%num)(@Eref VarOrder.T 44994%num))ltac:(apply B.member_pending;member).
 have[_ Result]:=P.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 have Left:TE.vtyp 44995%num(V.view_types view)=Fuint 1.
 { apply DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.node_type;cbn[DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.targets List.In];tauto. }
 have Right:TE.vtyp 44994%num(V.view_types view)=Fuint 64 by typ.
 rewrite P.value_mux in Result. cbn[LoFirrtl.type_of_fexpr]in Result.
 rewrite Left Right !P.value_ref in Result.
 change(Store.acc 44982%num store=C.fit(Fuint 64)(if ~~is_zero(Store.acc 44996%num store)then zext 63(Store.acc 44995%num store)else zext 0(Store.acc 44994%num store)))in Result.
 rewrite zext0 in Result.
 have I:Store.acc 44997%num store=C.fit(Fuint 64)(Store.acc 45256%num store) by alias_proof.
 have O:Store.acc 41694%num store=C.fit(Fuint 64)(Store.acc 44982%num store) by alias_proof.
 rewrite O Result. unfold selected_data.
 case:(is_zero(Store.acc 44996%num store));rewrite ?P.fit_idempotent;last reflexivity.
 rewrite Outer. case:(is_zero(Store.acc 44998%num store));rewrite !P.fit_idempotent;last reflexivity.
 rewrite I Inner. case:(is_zero(Store.acc 45304%num store));rewrite !P.fit_idempotent;last reflexivity.
 by rewrite full_word !P.fit_idempotent.
Qed.
End Actual.
Theorem actual_fu1_writeback choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 is_zero(Store.acc 8256%num(L.lane_store before))=false ->
 Store.acc 7967%num(L.lane_store before)=from_nat 3 1 ->
 Store.acc 8025%num(L.lane_store after)=selected_data(L.lane_store before).
Proof.
 move=>Capture FU.
 have Data:=WBUFiveLaneContract.WBUFiveLaneContract.captured_lane_to_next_wb_data choices p0 p1 older i0 s0 i1 s1 before after WBUFiveLaneBindings.WBUFiveLaneBindings.LsuLane Capture FU.
 change(Store.acc 8025%num(L.lane_store after)=C.fit(Fuint 64)(Store.acc 8259%num(L.lane_store before)))in Data.
 have Commit:=DUTLSUForwardWriteback.DUTLSUForwardWriteback.lsu_commit_value_in_view before.
 rewrite Data Commit !P.fit_idempotent (actual_result_cases before).
 unfold selected_data.
 case:(is_zero(Store.acc 44996%num(L.lane_store before)));last apply P.fit_idempotent.
 case:(is_zero(Store.acc 44998%num(L.lane_store before)));last apply P.fit_idempotent.
 case:(is_zero(Store.acc 45304%num(L.lane_store before)));apply P.fit_idempotent.
Qed.
Print Assumptions actual_fu1_writeback.
End DUTLoadResultRoute.
