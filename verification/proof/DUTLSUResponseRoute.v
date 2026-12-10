From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTLSUResponseRouteBindings ParameterizedRFTransitionCone ActualRegisterLane MemoryQueueStateCarry EffectiveWriteIntent.
Module DUTLSUResponseRoute.
Module B:=DUTLSUResponseRouteBindings.DUTLSUResponseRouteBindings.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.member_pending;cbn[B.statements List.In];tauto.
Ltac typ:=apply B.wire_type;cbn[B.wires List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Let T1068:TE.vtyp 1068%num(V.view_types view)=Fuint 1 := ltac:(typ).
Let T1067:TE.vtyp 1067%num(V.view_types view)=Fuint 1 := ltac:(typ).
Let T7948:TE.vtyp 7948%num(V.view_types view)=Fuint 1 := ltac:(typ).
Let T41564:TE.vtyp 41564%num(V.view_types view)=Fuint 1 := ltac:(typ).
Let T44946:TE.vtyp 44946%num(V.view_types view)=Fuint 1 := ltac:(typ).
Let T41685:TE.vtyp 41685%num(V.view_types view)=Fuint 1 := ltac:(typ).
Let T44975:TE.vtyp 44975%num(V.view_types view)=Fuint 1 := ltac:(typ).
Let T8168:TE.vtyp 8168%num(V.view_types view)=Fuint 1 := ltac:(typ).
Let T93:TE.vtyp 93%num(V.view_types view)=Fuint 1 := ltac:(typ).
Lemma alias_1068:Store.acc 1068%num(L.lane_store view)=C.fit(Fuint 1)(Store.acc 1067%num(L.lane_store view)).
Proof. exact(L.lane_reference_connection view 1068%num 1067%num 1 ltac:(member) T1068). Qed.
Lemma alias_7948:Store.acc 7948%num(L.lane_store view)=C.fit(Fuint 1)(Store.acc 1068%num(L.lane_store view)).
Proof. exact(L.lane_reference_connection view 7948%num 1068%num 1 ltac:(member) T7948). Qed.
Lemma alias_41564:Store.acc 41564%num(L.lane_store view)=C.fit(Fuint 1)(Store.acc 7948%num(L.lane_store view)).
Proof. exact(L.lane_reference_connection view 41564%num 7948%num 1 ltac:(member) T41564). Qed.
Lemma alias_44946:Store.acc 44946%num(L.lane_store view)=C.fit(Fuint 1)(Store.acc 41564%num(L.lane_store view)).
Proof. exact(L.lane_reference_connection view 44946%num 41564%num 1 ltac:(member) T44946). Qed.
Lemma alias_41685:Store.acc 41685%num(L.lane_store view)=C.fit(Fuint 1)(Store.acc 44975%num(L.lane_store view)).
Proof. exact(L.lane_reference_connection view 41685%num 44975%num 1 ltac:(member) T41685). Qed.
Lemma alias_8168:Store.acc 8168%num(L.lane_store view)=C.fit(Fuint 1)(Store.acc 41685%num(L.lane_store view)).
Proof. exact(L.lane_reference_connection view 8168%num 41685%num 1 ltac:(member) T8168). Qed.
Lemma alias_93:Store.acc 93%num(L.lane_store view)=C.fit(Fuint 1)(Store.acc 8168%num(L.lane_store view)).
Proof. exact(L.lane_reference_connection view 93%num 8168%num 1 ltac:(member) T93). Qed.
Theorem inner_valid_is_backend_valid : Store.acc 44946%num(L.lane_store view)=Store.acc 1068%num(L.lane_store view).
Proof. rewrite alias_44946 alias_41564 alias_7948 alias_1068 !P.fit_idempotent. reflexivity. Qed.
Lemma inner_ready : Store.acc 44975%num(L.lane_store view)=[::true].
Proof.
 have [word [Value Sink]]:=V.view_connections view 44975%num (@Econst VarOrder.T(Fuint 1)[::true]) ltac:(member).
 rewrite (F.invalid_free_value (@Econst VarOrder.T(Fuint 1)[::true]) choices phase [::](F.ConnectionBody 44975%num)(L.lane_store view)(V.view_types view) Logic.eq_refl) in Value.
 change (Some[::true]=Some word) in Value. inversion Value;subst word.
 rewrite Sink T44975. reflexivity.
Qed.
Theorem backend_ready : Store.acc 93%num(L.lane_store view)=[::true].
Proof. rewrite alias_93 alias_8168 alias_41685 inner_ready. reflexivity. Qed.
Theorem report_fire_is_inner_response : Store.acc 1808%num(L.lane_store view)=Store.acc 44946%num(L.lane_store view).
Proof.
 have Size:size(Store.acc 1068%num(L.lane_store view))= 1 by rewrite alias_1068 P.fit_uint_low size_low.
 have [b Word]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ Size.
 have Event:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 1808%num 93%num 1068%num true b ltac:(member) T93 T1068 (backend_ready) Word.
 by rewrite Event inner_valid_is_backend_valid Word.
Qed.
End Actual.
Print Assumptions report_fire_is_inner_response.
End DUTLSUResponseRoute.
