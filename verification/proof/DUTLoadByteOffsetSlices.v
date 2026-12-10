From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTLoadResultRouteBindings DUTLoadByteOffsetGuards Word32SignExtensionDirectCone.
Module DUTLoadByteOffsetSlices.
Module G:=DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.
Module B:=DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.
Module W:=Word32SignExtensionDirectCone.Word32SignExtensionDirectCone.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition width row:=63-8*G.code row+1.
Definition slice row:VarOrder.T:=match row with G.Byte0=>45405%num|G.Byte1=>45403%num|G.Byte2=>45401%num|G.Byte3=>45399%num|G.Byte4=>45397%num|G.Byte5=>45395%num|G.Byte6=>45393%num|G.Byte7=>45391%num end.
Definition gate row:VarOrder.T:=match row with G.Byte0=>45390%num|G.Byte1=>45389%num|G.Byte2=>45387%num|G.Byte3=>45385%num|G.Byte4=>45383%num|G.Byte5=>45381%num|G.Byte6=>45379%num|G.Byte7=>45377%num end.
Lemma width_bound row:width row<=64.
Proof. destruct row;reflexivity. Qed.
Lemma max_width row:maxn(width row)1=width row.
Proof. destruct row;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=unfold B.statements;repeat(first[left;reflexivity|right]).
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Let store:=A.lane_store view.
Theorem actual_slice row:
 TE.vtyp(slice row)(V.view_types view)=Fuint(width row) /\
 Store.acc(slice row)store=extract 63(8*G.code row)(Store.acc 45233%num store) /\size(Store.acc(slice row)store)=width row.
Proof.
 have Member:List.In(@Snode VarOrder.T(slice row)(@Eprim_unop VarOrder.T(Uextr 63(8*G.code row))(@Eref VarOrder.T 45233%num)))B.statements.
 { destruct row;unfold slice,G.code;member. }
 have N:=V.view_nodes view _ _ (B.member_pending _ Member).
 have[WireType Value]:=P.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 change(TE.vtyp(slice row)(V.view_types view)=Fuint(width row))in WireType.
 change(Store.acc(slice row)store=C.fit(Fuint(width row))(extract 63(8*G.code row)(Store.acc 45233%num store)))in Value.
 rewrite(W.fit_extract (width row)63(8*G.code row)_ Logic.eq_refl)in Value.
 split;first exact WireType. split;first exact Value.
 by rewrite Value size_extract.
Qed.
Theorem actual_gate row:
 TE.vtyp(gate row)(V.view_types view)=Fuint(width row) /\
 Store.acc(gate row)store=(if is_zero(Store.acc(G.guard row)store)then zeros(width row)else Store.acc(slice row)store) /\
 size(Store.acc(gate row)store)=width row.
Proof.
 have[SourceType[Source SourceWidth]]:=actual_slice row.
 have Member:List.In(@Snode VarOrder.T(gate row)(@Emux VarOrder.T(@Eref VarOrder.T(G.guard row))(@Eref VarOrder.T(slice row))(@Econst VarOrder.T(Fuint 1)[::false])))B.statements.
 { destruct row;unfold gate,G.guard,slice;member. }
 have N:=V.view_nodes view _ _ (B.member_pending _ Member).
 have[WireType Value]:=P.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in WireType. rewrite SourceType(max_width row)in WireType.
 rewrite P.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite SourceType(max_width row)!P.value_ref !P.value_literal ?subnn ?zext0 in Value.
 have MaxNat:Nat.max(width row)1=width row.
 { destruct row;reflexivity. }
 rewrite MaxNat !subnn ?zext0 in Value.
 have GateValue:Store.acc(gate row)store=if is_zero(Store.acc(G.guard row)store)then zeros(width row)else Store.acc(slice row)store.
 { case Active:(is_zero(Store.acc(G.guard row)store))in Value|-*.
   - destruct row;exact Value.
   - rewrite(P.fit_at_width _ _ SourceWidth)in Value. exact Value. }
 split;first exact WireType. split;first exact GateValue.
 rewrite GateValue. case:(is_zero(Store.acc(G.guard row)store));[apply size_zeros|exact SourceWidth].
Qed.
End Actual.
End DUTLoadByteOffsetSlices.
