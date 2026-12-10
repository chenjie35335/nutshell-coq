From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require MisaActualWrite MisaActualWriteBindings MscratchReadBindings DUTMisaReadRouteGuards MscratchWriteOwnerZero ParameterizedRFTransitionCone UIntLiteralComparison.
Module MisaWriteAddress.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=MisaActualWriteBindings.MisaActualWriteBindings.
Lemma reference_literal source width literal_width literal encoding store te:
 TE.vtyp source te=Fuint width ->size(Store.acc source store)=width ->
 size literal=literal_width ->literal_width<=width ->zext(width-literal_width)literal=encoding ->
 C.value(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T source)(@Econst VarOrder.T(Fuint literal_width)literal))store te=[::Store.acc source store==encoding].
Proof.
 move=>SourceType SourceWidth LiteralWidth Bound Encoding.
 rewrite LoExpressionFacts.value_binary. cbn[LoFirrtl.type_of_fexpr].
 rewrite SourceType UIntLiteralComparison.UIntLiteralComparison.value_ref UIntLiteralComparison.UIntLiteralComparison.value_literal LiteralWidth subnn zext0.
 cbn[LoFirrtl.ebinop_op LoFirrtl.binop_bcmp].
 rewrite SourceWidth LiteralWidth(maxn_idPl Bound)subnn zext0 Encoding. reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem actual_address {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 43903%num(A.lane_store view))=false ->Store.acc 43683%num(A.lane_store view)=from_nat 12 769.
Proof.
 move=>Active.
 have Node:=V.view_nodes view 43908%num _ ltac:(apply B.pending;unfold B.statements;do 15 right;left;reflexivity).
 have[T43908 Compare]:=P.node_legacy choices phase[::]_ _ _ _ Node Logic.eq_refl.
 change(TE.vtyp 43908%num(V.view_types view)=Fuint 1)in T43908.
 have T43804:=MisaActualWrite.MisaActualWrite.common_permission_type view.
 have Band:=V.view_nodes view 43903%num _ ltac:(apply B.pending;unfold B.statements;do 16 right;left;reflexivity).
 have[_ Saved]:=P.node_legacy choices phase[::]_ _ _ _ Band Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !P.value_ref in Saved.
 cbn[LoFirrtl.type_of_fexpr]in Saved. rewrite T43804 T43908 in Saved.
 have Nonzero:is_zero(Store.acc 43908%num(A.lane_store view))=false.
 { case Zero:(is_zero(Store.acc 43908%num(A.lane_store view)));last reflexivity.
   have Disabled:is_zero(Store.acc 43903%num(A.lane_store view))=true.
   { rewrite Saved. apply MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit.
     exact(MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_band_uint_right _ _ _ _ Zero). }
   rewrite Disabled in Active. discriminate Active. }
 have AddrType:=DUTMisaReadRouteGuards.DUTMisaReadRouteGuards.address_type view.
 have AddrNode:=V.view_nodes view 43683%num _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;left;reflexivity).
 have[Q Addr]:=P.node_legacy choices phase[::]_ _ _ _ AddrNode Logic.eq_refl.
 rewrite -Q AddrType in Addr.
 have Width:size(Store.acc 43683%num(A.lane_store view)) = 12 by rewrite Addr P.fit_uint_low size_low.
 rewrite(reference_literal 43683%num 12 10 [::true;false;false;false;false;false;false;false;true;true](from_nat 12 769)(A.lane_store view)(V.view_types view)AddrType Width ltac:(reflexivity)ltac:(reflexivity)ltac:(vm_compute;reflexivity))in Compare.
 case Equal:(Store.acc 43683%num(A.lane_store view)==from_nat 12 769)in Compare;first exact(eqP Equal).
 rewrite Compare in Nonzero. discriminate Nonzero.
Qed.
Print Assumptions actual_address.
End MisaWriteAddress.
