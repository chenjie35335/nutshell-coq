From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DUTDividerOutputBindings TypeFlowCertificates ParameterizedRFTransitionCone NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes MDUDividerDatapathActual.
Module DUTDividerOutputFacts.
Module B:=DUTDividerOutputBindings.DUTDividerOutputBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition targets64:seq VarOrder.T:=[::44518%num;44515%num;44519%num;44513%num;44516%num;44514%num].
Definition types:=TypeFlowCertificates.propagate_node_types B.nodes(TypeFlowCertificates.frontier_type_table([::]:seq(VarOrder.T*fgtyp))).
Lemma checked64:TypeFlowCertificates.check_type_targets targets64(Fuint 64)types=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tags:all(fun st=>match st with Snode _ _=>true|_=>false end)B.nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma included:List.Forall(fun st=>List.In st B.statements)B.nodes.
Proof. unfold B.nodes. repeat(apply List.Forall_cons;[cbn[B.statements List.In];tauto|]). constructor. Qed.
Definition port_checked:=match NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 Some table=>TE.find 44437%num table==Some(Fuint 128)|None=>false end.
Lemma port_certificate:port_checked=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque B.nodes NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma node_type64 id:List.In id targets64 ->TE.vtyp id(V.view_types view)=Fuint 64.
Proof.
 move=>Member. have Check:=checked64. unfold types in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound[::]B.nodes targets64(Fuint 64)(V.view_types view));[constructor| |exact Check|exact Member].
 apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](V.view_types view)(L.lane_store view)).
 apply List.Forall_forall. move=>st In.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags In.
 have Pending:=B.pending st((proj1(List.Forall_forall _ _)included)st In).
 destruct st;try discriminate Tag. exact(V.view_nodes view _ _ Pending).
Qed.
Lemma port_type:TE.vtyp 44437%num(V.view_types view)=Fuint 128.
Proof.
 destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as[table Run].
 have Check:=port_certificate. unfold port_checked in Check. rewrite Run in Check. move/eqP:Check=>Check.
 exact(NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run 44437%num(Fuint 128)Check).
Qed.
Theorem raw_quotient:
 Store.acc 44503%num(L.lane_store view)=[::false] ->
 low 64(Store.acc 44437%num(L.lane_store view))=Store.acc 44518%num(L.lane_store view).
Proof.
 move=>Sign.
 have QT:=node_type64 44519%num ltac:(cbn[targets64 List.In];tauto).
 have LT:=node_type64 44518%num ltac:(cbn[targets64 List.In];tauto).
 have[_ Quotient]:=P.node_legacy choices phase[::]_ _ _ _
 (V.view_nodes view 44513%num(@Emux VarOrder.T(@Eref VarOrder.T 44503%num)(@Eref VarOrder.T 44519%num)(@Eref VarOrder.T 44518%num))ltac:(apply B.pending;cbn[B.statements List.In];tauto))Logic.eq_refl.
 rewrite P.value_mux in Quotient. cbn[LoFirrtl.type_of_fexpr]in Quotient.
 rewrite QT LT !P.value_ref Sign in Quotient.
 change(Store.acc 44513%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(zext 0(Store.acc 44518%num(L.lane_store view))))in Quotient.
 rewrite zext0 in Quotient.
 have Width:size(Store.acc 44513%num(L.lane_store view))= 64 by rewrite Quotient P.fit_uint_low size_low.
 have QMT:=node_type64 44513%num ltac:(cbn[targets64 List.In];tauto).
 have RMT:=node_type64 44514%num ltac:(cbn[targets64 List.In];tauto).
 have[_ Cat]:=P.node_legacy choices phase[::]_ _ _ _
 (V.view_nodes view 44510%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 44514%num)(@Eref VarOrder.T 44513%num))ltac:(apply B.pending;cbn[B.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Cat. cbn[LoFirrtl.type_of_fexpr]in Cat. rewrite QMT RMT !P.value_ref in Cat.
 change(Store.acc 44510%num(L.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 128)(Store.acc 44513%num(L.lane_store view)++Store.acc 44514%num(L.lane_store view)))in Cat.
 have Port:=L.lane_reference_connection view 44437%num 44510%num 128 ltac:(apply B.pending;cbn[B.statements List.In];tauto)port_type.
 rewrite Port Cat !P.fit_uint_low !(low_low _ (Logic.eq_refl true:64<=128))
 (@low_size_cat 64 _ _ Width)Quotient P.fit_uint_low.
 have LowWidth:size(Store.acc 44518%num(L.lane_store view))= 64 by rewrite(proj2(MDUDividerDatapathActual.MDUDividerDatapathActual.shift_parts view))size_extract.
 by rewrite -{1}LowWidth low_size.
Qed.
End Actual.
Print Assumptions raw_quotient.
End DUTDividerOutputFacts.
