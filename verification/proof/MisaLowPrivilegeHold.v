From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView MisaActualWrite MisaActualWriteBindings MscratchReadWriteAddressBindings MscratchWriteOwnerZero LoExpressionFacts ParameterizedRFTransitionCone.
Module MisaLowPrivilegeHold.
Module C:=LoCircuit.LoCircuit.
Module L:=LoFirrtl.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module W:=MisaActualWriteBindings.MisaActualWriteBindings.
Module A:=MisaActualWrite.MisaActualWrite.
Module Z:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem low_mode_hold_any_address {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) priv :
 List.In priv [::0;1;2] ->
 Store.acc (41960%num) (C.current_values (V.view_state view))=from_nat 2 priv ->
 is_zero (Store.acc (41544%num) (C.current_values (V.view_state view)))=true ->
 Store.acc (41911%num) (C.next_registers (V.view_state view))=
 C.fit (Fuint 64) (Store.acc (41911%num) (C.current_values (V.view_state view))).
Proof.
 move=>Class Mode Reset.
 case Address:(Store.acc (43683%num) (C.current_values (V.view_state view))==from_nat 12 769).
 - exact (A.low_mode_hold view priv Class Mode (eqP Address) Reset).
 - pose te:=V.view_types view. pose store:=C.current_values (V.view_state view).
   have N43683:=V.view_nodes view (43683%num) _ ltac:(apply MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.pending;unfold MscratchReadWriteAddressBindings.MscratchReadWriteAddressBindings.statements;left;reflexivity).
   have [T43683 E43683]:=P.node_legacy choices phase [::] te store (43683%num) _ N43683 Logic.eq_refl.
   cbn [L.type_of_fexpr] in T43683.
   have Width:size (Store.acc (43683%num) store)= 12 by rewrite E43683 P.fit_uint_low size_low.
   have N43908:=V.view_nodes view (43908%num) _ ltac:(apply W.pending;unfold W.statements;do 15 right;left;reflexivity).
   have [T43908 E43908]:=P.node_legacy choices phase [::] te store (43908%num) _ N43908 Logic.eq_refl.
   change (TE.vtyp (43908%num) te=Fuint 1) in T43908.
   rewrite LoExpressionFacts.value_binary !P.value_ref in E43908.
   cbn [L.type_of_fexpr] in E43908. rewrite T43683 in E43908.
   cbn [L.ebinop_op L.binop_bcmp] in E43908.
   rewrite Width /= zext0 in E43908.
   change (Store.acc (43908%num) store=[::Store.acc (43683%num) store==from_nat 12 769]) in E43908.
   have GuardZero:is_zero (Store.acc (43908%num) store)=true by rewrite E43908 Address.
   have N43903:=V.view_nodes view (43903%num) _ ltac:(apply W.pending;unfold W.statements;do 16 right;left;reflexivity).
   have [_ E43903]:=P.node_legacy choices phase [::] te store (43903%num) _ N43903 Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary !P.value_ref in E43903.
   cbn [L.type_of_fexpr] in E43903. rewrite (A.common_permission_type view) T43908 in E43903.
   have WriteZero:is_zero (Store.acc (43903%num) store)=true.
   { rewrite E43903. apply Z.zero_fit. apply Z.zero_band_uint_right. exact GuardZero. }
   by rewrite (A.actual_update view Reset) WriteZero.
Qed.
Print Assumptions low_mode_hold_any_address.
End MisaLowPrivilegeHold.
