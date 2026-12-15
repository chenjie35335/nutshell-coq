From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTLoadResultRouteBindings DUTLoadByteOffsetGuards Word32SignExtensionDirectCone.
Module DUTLoadByteOffsetSlices.







Definition width row:=63-8*NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.code row+1.
Definition slice row:VarOrder.T:=match row with NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte0=>45405%num|NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte1=>45403%num|NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte2=>45401%num|NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte3=>45399%num|NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte4=>45397%num|NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte5=>45395%num|NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte6=>45393%num|NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte7=>45391%num end.
Definition gate row:VarOrder.T:=match row with NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte0=>45390%num|NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte1=>45389%num|NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte2=>45387%num|NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte3=>45385%num|NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte4=>45383%num|NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte5=>45381%num|NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte6=>45379%num|NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.Byte7=>45377%num end.
Lemma width_bound row:width row<=64.
Proof. destruct row;reflexivity. Qed.
Lemma max_width row:maxn(width row)1=width row.
Proof. destruct row;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=unfold NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.statements;repeat(first[left;reflexivity|right]).
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view.
Theorem actual_slice row:
 TE.vtyp(slice row)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint(width row) /\
 Store.acc(slice row)store=extract 63(8*NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.code row)(Store.acc 45233%num store) /\size(Store.acc(slice row)store)=width row.
Proof.
 have Member:List.In(@Snode VarOrder.T(slice row)(@Eprim_unop VarOrder.T(Uextr 63(8*NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.code row))(@Eref VarOrder.T 45233%num)))NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.statements.
 { destruct row;unfold slice,NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.code;member. }
 have N:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.member_pending _ Member).
 have[WireType Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 change(TE.vtyp(slice row)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint(width row))in WireType.
 change(Store.acc(slice row)store=firrtl.LoCircuit.LoCircuit.fit(Fuint(width row))(extract 63(8*NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.code row)(Store.acc 45233%num store)))in Value.
 rewrite(NutProof.Word32SignExtensionDirectCone.Word32SignExtensionDirectCone.fit_extract (width row)63(8*NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.code row)_ Logic.eq_refl)in Value.
 split;first exact WireType. split;first exact Value.
 by rewrite Value size_extract.
Qed.
Theorem actual_gate row:
 TE.vtyp(gate row)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint(width row) /\
 Store.acc(gate row)store=(if is_zero(Store.acc(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.guard row)store)then zeros(width row)else Store.acc(slice row)store) /\
 size(Store.acc(gate row)store)=width row.
Proof.
 have[SourceType[Source SourceWidth]]:=actual_slice row.
 have Member:List.In(@Snode VarOrder.T(gate row)(@Emux VarOrder.T(@Eref VarOrder.T(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.guard row))(@Eref VarOrder.T(slice row))(@Econst VarOrder.T(Fuint 1)[::false])))NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.statements.
 { destruct row;unfold gate,NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.guard,slice;member. }
 have N:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.member_pending _ Member).
 have[WireType Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in WireType. rewrite SourceType(max_width row)in WireType.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite SourceType(max_width row)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?subnn ?zext0 in Value.
 have MaxNat:Nat.max(width row)1=width row.
 { destruct row;reflexivity. }
 rewrite MaxNat !subnn ?zext0 in Value.
 have GateValue:Store.acc(gate row)store=if is_zero(Store.acc(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.guard row)store)then zeros(width row)else Store.acc(slice row)store.
 { case Active:(is_zero(Store.acc(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.guard row)store))in Value|-*.
   - destruct row;exact Value.
   - rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ SourceWidth)in Value. exact Value. }
 split;first exact WireType. split;first exact GateValue.
 rewrite GateValue. case:(is_zero(Store.acc(NutProof.DUTLoadByteOffsetGuards.DUTLoadByteOffsetGuards.guard row)store));[apply size_zeros|exact SourceWidth].
Qed.
End Actual.
End DUTLoadByteOffsetSlices.
