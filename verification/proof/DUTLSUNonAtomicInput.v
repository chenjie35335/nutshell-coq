From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTLSUNonAtomicBindings MemoryQueueControlStep RFWriteCone LoExpressionFacts DUTAdd64Cone.
Module DUTLSUNonAtomicInput.


Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac idle_member := apply DUTLSUNonAtomicBindings.DUTLSUNonAtomicBindings.member_pending;
 cbn [DUTLSUNonAtomicBindings.DUTLSUNonAtomicBindings.statements List.In]; tauto.
Ltac idle_type := apply DUTLSUNonAtomicBindings.DUTLSUNonAtomicBindings.wire_type;
 cbn [DUTLSUNonAtomicBindings.DUTLSUNonAtomicBindings.wires List.In]; tauto.
Lemma fit_and_false word : firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (andB word [::false])=[::false].
Proof. rewrite dut_fit_uint_low. destruct word; first reflexivity. by rewrite andB_cons low_cons low0 andbF. Qed.
Lemma value_constant typ word store te :
 firrtl.LoCircuit.LoCircuit.value (@Econst VarOrder.T typ word) store te =
 match typ with Fuint width => zext (width-size word) word
 | Fsint width => sext (width-size word) word | _ => word end.
Proof. destruct typ; reflexivity. Qed.
Theorem non_atomic_requests choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) b0 b1 b2 b3 b4 b6 :
 Store.acc (41569%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::b0;b1;b2;b3;b4;false;b6] ->
 Store.acc (44968%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
 Store.acc (44989%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\
 Store.acc (44996%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=> Func.
 have T41573:TE.vtyp (41573%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by idle_type.
 have T41569:TE.vtyp (41569%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 by idle_type.
 have Comp32 : LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 7) (Fuint 6)
 [::b0;b1;b2;b3;b4;false;b6] [::false;false;false;false;false;true]=[::false].
 { destruct b0,b1,b2,b3,b4,b6; reflexivity. }
 have Comp33 : LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 7) (Fuint 6)
 [::b0;b1;b2;b3;b4;false;b6] [::true;false;false;false;false;true]=[::false].
 { destruct b0,b1,b2,b3,b4,b6; reflexivity. }
 have [T45169 E45169] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45169%num) ((@Eprim_unop VarOrder.T (Uextr 5 5) (@Eref VarOrder.T (41569%num)))) ltac:(idle_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T45169.
 rewrite ?T41573 ?T41569 in T45169.
 cbn in T45169.
 rewrite ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E45169.
 cbn [LoFirrtl.type_of_fexpr] in E45169.
 rewrite ?T41573 ?T41569 ?Func in E45169.
 rewrite ?subnn ?zext0 ?Comp32 ?Comp33 in E45169.
 cbn [LoFirrtl.eunop_op] in E45169.
 have [T45170 E45170] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45170%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41569%num)) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]))) ltac:(idle_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T45170.
 rewrite ?T41573 ?T41569 ?T45169 in T45170.
 cbn in T45170.
 rewrite ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E45170.
 cbn [LoFirrtl.type_of_fexpr] in E45170.
 rewrite ?T41573 ?T41569 ?T45169 ?Func ?E45169 in E45170.
 rewrite ?subnn ?zext0 ?Comp32 ?Comp33 in E45170.
 cbn [LoFirrtl.eunop_op] in E45170.
 have [T45168 E45168] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45168%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45170%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))) ltac:(idle_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T45168.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 in T45168.
 cbn in T45168.
 rewrite ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E45168.
 cbn [LoFirrtl.type_of_fexpr] in E45168.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?Func ?E45169 ?E45170 in E45168.
 rewrite ?subnn ?zext0 ?Comp32 ?Comp33 in E45168.
 cbn [LoFirrtl.eunop_op] in E45168.
 have [T45166 E45166] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45166%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45169%num)) (@Eref VarOrder.T (45168%num)))) ltac:(idle_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T45166.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?T45168 in T45166.
 cbn in T45166.
 rewrite ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E45166.
 cbn [LoFirrtl.type_of_fexpr] in E45166.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?T45168 ?Func ?E45169 ?E45170 ?E45168 in E45166.
 rewrite ?subnn ?zext0 ?Comp32 ?Comp33 in E45166.
 cbn [LoFirrtl.eunop_op] in E45166.
 have [T45167 E45167] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45167%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41569%num)) (@Econst VarOrder.T (Fuint 6) [:: true; false; false; false; false; true]))) ltac:(idle_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T45167.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?T45168 ?T45166 in T45167.
 cbn in T45167.
 rewrite ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E45167.
 cbn [LoFirrtl.type_of_fexpr] in E45167.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?T45168 ?T45166 ?Func ?E45169 ?E45170 ?E45168 ?E45166 in E45167.
 rewrite ?subnn ?zext0 ?Comp32 ?Comp33 in E45167.
 cbn [LoFirrtl.eunop_op] in E45167.
 have [T45165 E45165] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45165%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45167%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))) ltac:(idle_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T45165.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?T45168 ?T45166 ?T45167 in T45165.
 cbn in T45165.
 rewrite ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E45165.
 cbn [LoFirrtl.type_of_fexpr] in E45165.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?T45168 ?T45166 ?T45167 ?Func ?E45169 ?E45170 ?E45168 ?E45166 ?E45167 in E45165.
 rewrite ?subnn ?zext0 ?Comp32 ?Comp33 in E45165.
 cbn [LoFirrtl.eunop_op] in E45165.
 have [T45164 E45164] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45164%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45166%num)) (@Eref VarOrder.T (45165%num)))) ltac:(idle_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T45164.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?T45168 ?T45166 ?T45167 ?T45165 in T45164.
 cbn in T45164.
 rewrite ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E45164.
 cbn [LoFirrtl.type_of_fexpr] in E45164.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?T45168 ?T45166 ?T45167 ?T45165 ?Func ?E45169 ?E45170 ?E45168 ?E45166 ?E45167 ?E45165 in E45164.
 rewrite ?subnn ?zext0 ?Comp32 ?Comp33 in E45164.
 cbn [LoFirrtl.eunop_op] in E45164.
 have [T44968 E44968] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44968%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45164%num)))) ltac:(idle_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T44968.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?T45168 ?T45166 ?T45167 ?T45165 ?T45164 in T44968.
 cbn in T44968.
 rewrite ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E44968.
 cbn [LoFirrtl.type_of_fexpr] in E44968.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?T45168 ?T45166 ?T45167 ?T45165 ?T45164 ?Func ?E45169 ?E45170 ?E45168 ?E45166 ?E45167 ?E45165 ?E45164 in E44968.
 rewrite ?subnn ?zext0 ?Comp32 ?Comp33 in E44968.
 rewrite /LoFirrtl.ebinop_op !maxnn !subnn !zext0 in E44968.
 change (Store.acc (44968%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (andB (Store.acc (41573%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) [::false])) in E44968.
 rewrite fit_and_false in E44968.
 have [T45163 E45163] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45163%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41569%num)) (@Econst VarOrder.T (Fuint 6) [:: false; false; false; false; false; true]))) ltac:(idle_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T45163.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?T45168 ?T45166 ?T45167 ?T45165 ?T45164 ?T44968 in T45163.
 cbn in T45163.
 rewrite ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E45163.
 cbn [LoFirrtl.type_of_fexpr] in E45163.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?T45168 ?T45166 ?T45167 ?T45165 ?T45164 ?T44968 ?Func ?E45169 ?E45170 ?E45168 ?E45166 ?E45167 ?E45165 ?E45164 ?E44968 in E45163.
 rewrite ?subnn ?zext0 ?Comp32 ?Comp33 in E45163.
 cbn [LoFirrtl.eunop_op] in E45163.
 have [T44989 E44989] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44989%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45163%num)))) ltac:(idle_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T44989.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?T45168 ?T45166 ?T45167 ?T45165 ?T45164 ?T44968 ?T45163 in T44989.
 cbn in T44989.
 rewrite ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E44989.
 cbn [LoFirrtl.type_of_fexpr] in E44989.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?T45168 ?T45166 ?T45167 ?T45165 ?T45164 ?T44968 ?T45163 ?Func ?E45169 ?E45170 ?E45168 ?E45166 ?E45167 ?E45165 ?E45164 ?E44968 ?E45163 in E44989.
 rewrite ?subnn ?zext0 ?Comp32 ?Comp33 in E44989.
 rewrite /LoFirrtl.ebinop_op !maxnn !subnn !zext0 in E44989.
 change (Store.acc (44989%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (andB (Store.acc (41573%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) [::false])) in E44989.
 rewrite fit_and_false in E44989.
 have [T45162 E45162] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (45162%num) ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (41569%num)) (@Econst VarOrder.T (Fuint 6) [:: true; false; false; false; false; true]))) ltac:(idle_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T45162.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?T45168 ?T45166 ?T45167 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 in T45162.
 cbn in T45162.
 rewrite ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E45162.
 cbn [LoFirrtl.type_of_fexpr] in E45162.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?T45168 ?T45166 ?T45167 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?Func ?E45169 ?E45170 ?E45168 ?E45166 ?E45167 ?E45165 ?E45164 ?E44968 ?E45163 ?E44989 in E45162.
 rewrite ?subnn ?zext0 ?Comp32 ?Comp33 in E45162.
 cbn [LoFirrtl.eunop_op] in E45162.
 have [T44996 E44996] := RFWriteCone.RFWriteCone.node_legacy choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44996%num) ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (41573%num)) (@Eref VarOrder.T (45162%num)))) ltac:(idle_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in T44996.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?T45168 ?T45166 ?T45167 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 in T44996.
 cbn in T44996.
 rewrite ?value_binary ?MemoryQueueControlStep.MemoryQueueControlStep.value_unary ?RFWriteCone.RFWriteCone.value_ref ?value_constant in E44996.
 cbn [LoFirrtl.type_of_fexpr] in E44996.
 rewrite ?T41573 ?T41569 ?T45169 ?T45170 ?T45168 ?T45166 ?T45167 ?T45165 ?T45164 ?T44968 ?T45163 ?T44989 ?T45162 ?Func ?E45169 ?E45170 ?E45168 ?E45166 ?E45167 ?E45165 ?E45164 ?E44968 ?E45163 ?E44989 ?E45162 in E44996.
 rewrite ?subnn ?zext0 ?Comp32 ?Comp33 in E44996.
 rewrite /LoFirrtl.ebinop_op !maxnn !subnn !zext0 in E44996.
 change (Store.acc (44996%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (andB (Store.acc (41573%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) [::false])) in E44996.
 rewrite fit_and_false in E44996.
 repeat split; assumption.
Qed.
Print Assumptions non_atomic_requests.
End DUTLSUNonAtomicInput.
