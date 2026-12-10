From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DUTLSURequestOwner DUTLSURequestProperties UIntComparisonZero.
Module DUTMemoryPrelaunchWindow.
Lemma zero_unsigned_equal (a b:bits) : is_zero a=true ->is_zero b=true ->
 UIntComparisonZero.UIntComparisonZero.equal_unsigned a b=true.
Proof.
 intros ZA ZB. apply/eqP.
 have AZ:is_zero(zext(maxn(size a)(size b)-size a)a)=true by rewrite UIntComparisonZero.UIntComparisonZero.zext_zero_test ZA.
 have BZ:is_zero(zext(maxn(size a)(size b)-size b)b)=true by rewrite UIntComparisonZero.UIntComparisonZero.zext_zero_test ZB.
 rewrite (is_zero_zeros AZ) (is_zero_zeros BZ).
 by rewrite !size_zext (subnKC(leq_maxl _ _))(subnKC(leq_maxr _ _)).
Qed.
Local Opaque TE.vtyp.
Ltac member := apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.member_pending;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.statements List.In];tauto.
Ltac wire_type := apply DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wire_type;cbn[DUTLSURequestOwnerBindings.DUTLSURequestOwnerBindings.wires List.In];tauto.
Ltac node_type := apply DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.node_type;cbn[DUTLSURequestOwnerTypes.DUTLSURequestOwnerTypes.targets List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem active_nonatomic_window :
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 45171%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/
 is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 intros Outer Input Atomic LoadFault StoreFault.
 case Inner:(is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last(right;reflexivity).
 left.
 have T44938:TE.vtyp 44938%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 by wire_type.
 have T41573:TE.vtyp 41573%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by wire_type.
 have T41569:TE.vtyp 41569%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 by wire_type.
 have T45243:TE.vtyp 45243%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 by wire_type.
 have T44959:TE.vtyp 44959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by wire_type.
 have T44972:TE.vtyp 44972%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by wire_type.
 have T44971:TE.vtyp 44971%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by wire_type.
 have T45171:TE.vtyp 45171%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by node_type.
 have T45151:TE.vtyp 45151%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by node_type.
 have T44911:TE.vtyp 44911%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by node_type.
 have T45029:TE.vtyp 45029%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by node_type.
 have T45028:TE.vtyp 45028%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by node_type.
 have T45431:TE.vtyp 45431%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by node_type.
 have T45430:TE.vtyp 45430%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by node_type.
 have T45429:TE.vtyp 45429%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by node_type.
 have T45428:TE.vtyp 45428%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by node_type.
 have T45427:TE.vtyp 45427%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by node_type.
 have T45255:TE.vtyp 45255%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by node_type.
 have N45145:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45145%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45171%num))) ltac:(member).
 have [_ A45145]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N45145 Logic.eq_refl.
 rewrite value_binary in A45145. cbn[LoFirrtl.type_of_fexpr]in A45145.
 rewrite ?T44938 ?T41573 ?T41569 ?T45243 ?T44959 ?T44972 ?T44971 ?T45171 ?T45151 ?T44911 ?T45029 ?T45028 ?T45431 ?T45430 ?T45429 ?T45428 ?T45427 ?T45255 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A45145.
 rewrite ?Outer ?Input ?Atomic ?LoadFault ?StoreFault in A45145. cbn[LoFirrtl.ebinop_op LoCircuit.LoCircuit.fit]in A45145.
 have T45145:TE.vtyp 45145%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by node_type.
 have N45151:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45151%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45145%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member).
 have [_ A45151]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N45151 Logic.eq_refl.
 rewrite value_binary in A45151. cbn[LoFirrtl.type_of_fexpr]in A45151.
 rewrite ?T45145 ?T44938 ?T41573 ?T41569 ?T45243 ?T44959 ?T44972 ?T44971 ?T45171 ?T45151 ?T44911 ?T45029 ?T45028 ?T45431 ?T45430 ?T45429 ?T45428 ?T45427 ?T45255 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A45151.
 rewrite ?Outer ?Input ?Atomic ?LoadFault ?StoreFault ?A45145 in A45151. cbn[LoFirrtl.ebinop_op LoCircuit.LoCircuit.fit]in A45151.
 have N44911:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44911%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 3) [:: false; false; false]) (@Eref VarOrder.T (44938%num))) ltac:(member).
 have [_ A44911]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N44911 Logic.eq_refl.
 rewrite value_binary in A44911. cbn[LoFirrtl.type_of_fexpr]in A44911.
 rewrite ?T45145 ?T44938 ?T41573 ?T41569 ?T45243 ?T44959 ?T44972 ?T44971 ?T45171 ?T45151 ?T44911 ?T45029 ?T45028 ?T45431 ?T45430 ?T45429 ?T45428 ?T45427 ?T45255 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A44911.
 rewrite ?Outer ?Input ?Atomic ?LoadFault ?StoreFault ?A45145 ?A45151 in A44911. cbn[LoFirrtl.ebinop_op LoCircuit.LoCircuit.fit]in A44911.
 have N45029:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45029%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45151%num))) ltac:(member).
 have [_ A45029]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N45029 Logic.eq_refl.
 rewrite value_binary in A45029. cbn[LoFirrtl.type_of_fexpr]in A45029.
 rewrite ?T45145 ?T44938 ?T41573 ?T41569 ?T45243 ?T44959 ?T44972 ?T44971 ?T45171 ?T45151 ?T44911 ?T45029 ?T45028 ?T45431 ?T45430 ?T45429 ?T45428 ?T45427 ?T45255 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A45029.
 rewrite ?Outer ?Input ?Atomic ?LoadFault ?StoreFault ?A45145 ?A45151 ?A44911 in A45029. cbn[LoFirrtl.ebinop_op LoCircuit.LoCircuit.fit]in A45029.
 have N44958:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 44958%num (@Emux VarOrder.T (@Eref VarOrder.T (44911%num)) (@Eref VarOrder.T (45029%num)) (@Eref VarOrder.T (45028%num))) ltac:(member).
 have [_ A44958]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N44958 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in A44958. cbn[LoFirrtl.type_of_fexpr]in A44958.
 rewrite ?T45145 ?T44938 ?T41573 ?T41569 ?T45243 ?T44959 ?T44972 ?T44971 ?T45171 ?T45151 ?T44911 ?T45029 ?T45028 ?T45431 ?T45430 ?T45429 ?T45428 ?T45427 ?T45255 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A44958.
 rewrite ?Outer ?Input ?Atomic ?LoadFault ?StoreFault ?A45145 ?A45151 ?A44911 ?A45029 in A44958. cbn[LoFirrtl.ebinop_op LoCircuit.LoCircuit.fit]in A44958.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44959%num 44958%num 1 ltac:(member) T44959.
 rewrite A44958 in Alias. cbn[LoCircuit.LoCircuit.fit]in Alias.
 have N45431:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45431%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45243%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false])) ltac:(member).
 have [_ A45431]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N45431 Logic.eq_refl.
 rewrite value_binary in A45431. cbn[LoFirrtl.type_of_fexpr]in A45431.
 rewrite ?T45145 ?T44938 ?T41573 ?T41569 ?T45243 ?T44959 ?T44972 ?T44971 ?T45171 ?T45151 ?T44911 ?T45029 ?T45028 ?T45431 ?T45430 ?T45429 ?T45428 ?T45427 ?T45255 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A45431.
 rewrite UIntComparisonZero.UIntComparisonZero.unsigned_comparison in A45431.
 change(Store.acc 45431%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::UIntComparisonZero.UIntComparisonZero.equal_unsigned (Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))[::false;false]])in A45431.
 rewrite (zero_unsigned_equal (Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) [::false;false] Inner Logic.eq_refl)in A45431.
 have N45430:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45430%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44959%num)) (@Eref VarOrder.T (45431%num))) ltac:(member).
 have [_ A45430]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N45430 Logic.eq_refl.
 rewrite value_binary in A45430. cbn[LoFirrtl.type_of_fexpr]in A45430.
 rewrite ?T45145 ?T44938 ?T41573 ?T41569 ?T45243 ?T44959 ?T44972 ?T44971 ?T45171 ?T45151 ?T44911 ?T45029 ?T45028 ?T45431 ?T45430 ?T45429 ?T45428 ?T45427 ?T45255 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A45430.
 rewrite ?Outer ?Input ?Atomic ?LoadFault ?StoreFault ?A45145 ?A45151 ?A44911 ?A45029 ?A44958 ?Alias ?A45431 in A45430. cbn[LoFirrtl.ebinop_op LoCircuit.LoCircuit.fit]in A45430.
 have N45429:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45429%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (44972%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member).
 have [_ A45429]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N45429 Logic.eq_refl.
 rewrite value_binary in A45429. cbn[LoFirrtl.type_of_fexpr]in A45429.
 rewrite ?T45145 ?T44938 ?T41573 ?T41569 ?T45243 ?T44959 ?T44972 ?T44971 ?T45171 ?T45151 ?T44911 ?T45029 ?T45028 ?T45431 ?T45430 ?T45429 ?T45428 ?T45427 ?T45255 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A45429.
 rewrite ?Outer ?Input ?Atomic ?LoadFault ?StoreFault ?A45145 ?A45151 ?A44911 ?A45029 ?A44958 ?Alias ?A45431 ?A45430 in A45429. cbn[LoFirrtl.ebinop_op LoCircuit.LoCircuit.fit]in A45429.
 have N45428:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45428%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45430%num)) (@Eref VarOrder.T (45429%num))) ltac:(member).
 have [_ A45428]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N45428 Logic.eq_refl.
 rewrite value_binary in A45428. cbn[LoFirrtl.type_of_fexpr]in A45428.
 rewrite ?T45145 ?T44938 ?T41573 ?T41569 ?T45243 ?T44959 ?T44972 ?T44971 ?T45171 ?T45151 ?T44911 ?T45029 ?T45028 ?T45431 ?T45430 ?T45429 ?T45428 ?T45427 ?T45255 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A45428.
 rewrite ?Outer ?Input ?Atomic ?LoadFault ?StoreFault ?A45145 ?A45151 ?A44911 ?A45029 ?A44958 ?Alias ?A45431 ?A45430 ?A45429 in A45428. cbn[LoFirrtl.ebinop_op LoCircuit.LoCircuit.fit]in A45428.
 have N45427:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45427%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (44971%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member).
 have [_ A45427]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N45427 Logic.eq_refl.
 rewrite value_binary in A45427. cbn[LoFirrtl.type_of_fexpr]in A45427.
 rewrite ?T45145 ?T44938 ?T41573 ?T41569 ?T45243 ?T44959 ?T44972 ?T44971 ?T45171 ?T45151 ?T44911 ?T45029 ?T45028 ?T45431 ?T45430 ?T45429 ?T45428 ?T45427 ?T45255 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A45427.
 rewrite ?Outer ?Input ?Atomic ?LoadFault ?StoreFault ?A45145 ?A45151 ?A44911 ?A45029 ?A44958 ?Alias ?A45431 ?A45430 ?A45429 ?A45428 in A45427. cbn[LoFirrtl.ebinop_op LoCircuit.LoCircuit.fit]in A45427.
 have N45255:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45255%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45428%num)) (@Eref VarOrder.T (45427%num))) ltac:(member).
 have [_ A45255]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N45255 Logic.eq_refl.
 rewrite value_binary in A45255. cbn[LoFirrtl.type_of_fexpr]in A45255.
 rewrite ?T45145 ?T44938 ?T41573 ?T41569 ?T45243 ?T44959 ?T44972 ?T44971 ?T45171 ?T45151 ?T44911 ?T45029 ?T45028 ?T45431 ?T45430 ?T45429 ?T45428 ?T45427 ?T45255 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in A45255.
 rewrite ?Outer ?Input ?Atomic ?LoadFault ?StoreFault ?A45145 ?A45151 ?A44911 ?A45029 ?A44958 ?Alias ?A45431 ?A45430 ?A45429 ?A45428 ?A45427 in A45255. cbn[LoFirrtl.ebinop_op LoCircuit.LoCircuit.fit]in A45255.
 rewrite (DUTMemoryRequestRouting.DUTMemoryRequestRouting.request_105_source view) A45255. reflexivity.
Qed.
Theorem prelaunch_window :
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 is_zero(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 45171%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false \/
 is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 intros Outer Active Atomic LoadFault StoreFault.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41573%num 41572%num 1
 ltac:(apply DUTLSUInputBindings.DUTLSUInputBindings.member_pending;cbn[DUTLSUInputBindings.DUTLSUInputBindings.statements List.In];tauto)
 ltac:(apply DUTLSUInputBindings.DUTLSUInputBindings.wire_type;cbn[DUTLSUInputBindings.DUTLSUInputBindings.wires List.In];tauto).
 have Width:size(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
 { by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 destruct(EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width) as [bit Word].
 destruct bit.
 - exact(active_nonatomic_window Outer Word Atomic LoadFault StoreFault).
 - rewrite Word in Active. discriminate Active.
Qed.
End Actual.
Print Assumptions active_nonatomic_window.
Print Assumptions prelaunch_window.
End DUTMemoryPrelaunchWindow.
