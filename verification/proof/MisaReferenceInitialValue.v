From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MisaInitialConstants MisaInitialNodeValues MisaInitialEdgeValues ActualSelectedNodeEquations TypeFlowCertificates MisaReferenceOutputBindings MisaRegisterBindings MisaRegisterStep NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone.
Module MisaReferenceInitialValue.
Module C:=LoCircuit.LoCircuit.
Module L:=LoFirrtl.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=MisaReferenceOutputBindings.MisaReferenceOutputBindings.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Module I:=MisaInitialConstants.MisaInitialConstants.
Module F:=MisaInitialEdgeValues.MisaInitialEdgeValues.
Module D:=MisaInitialNodeValues.MisaInitialNodeValues.
Definition initial : bits := [::true;false;true;false;false;false;false;false;true;false;false;false;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true].
Lemma closed_initial : Store.acc (10149%num) I.reference_result.1=initial.
Proof. vm_compute. reflexivity. Qed.
Theorem actual_initial {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc (9849%num) (C.current_values (V.view_state view))=initial.
Proof.
 pose te:=V.view_types view. pose store:=C.current_values (V.view_state view).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view B.nodes B.source_nodes B.node_pending.
 have Equations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store B.nodes Facts.
 have Front:TypeFlowCertificates.frontier_type_facts te [::] by constructor.
 have Types:=TypeFlowCertificates.checked_type_targets_sound [::] B.nodes [::(9849%num)] (Fuint 64) te Front Equations B.cert64.
 have U9849:=Types (9849%num) (or_introl Logic.eq_refl).
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have Node10148:=Get lo_module_0_stmt_54247 ltac:(unfold B.nodes,B.statements;do 14 right;left;reflexivity).
 have [T10148 E10148]:=P.node_legacy choices phase [::] te store (10148%num) _ Node10148 Logic.eq_refl.
 have Node9849:=Get lo_module_0_stmt_54248 ltac:(unfold B.nodes,B.statements;do 15 right;left;reflexivity).
 have [T9849 E9849]:=P.node_legacy choices phase [::] te store (9849%num) _ Node9849 Logic.eq_refl.
 change (TE.vtyp (9849%num) te=TE.vtyp (10148%num) te) in T9849.
 change (TE.vtyp (10148%num) te=TE.vtyp (10149%num) te) in T10148.
 have U10148:TE.vtyp (10148%num) te=Fuint 64 by rewrite -T9849.
 have U10149:TE.vtyp (10149%num) te=Fuint 64 by rewrite -T10148.
 have Init:=D.reference_initial_from_nodes choices phase [::] te store
 (F.node_cone_on_edge view I.reference_cone F.reference_nodes F.reference_pending).
 rewrite closed_initial in Init.
 change (Store.acc (10148%num) store=C.fit (TE.vtyp (10149%num) te) (Store.acc (10149%num) store)) in E10148.
 change (Store.acc (9849%num) store=C.fit (TE.vtyp (10148%num) te) (Store.acc (10148%num) store)) in E9849.
 rewrite U10149 Init in E10148. rewrite U10148 E10148 in E9849.
 exact E9849.
Qed.
Print Assumptions actual_initial.
End MisaReferenceInitialValue.
