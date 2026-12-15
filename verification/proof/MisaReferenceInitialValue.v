From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MisaInitialConstants MisaInitialNodeValues MisaInitialEdgeValues ActualSelectedNodeEquations TypeFlowCertificates MisaReferenceOutputBindings MisaRegisterBindings MisaRegisterStep NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone.
Module MisaReferenceInitialValue.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.



Definition initial : bits := [::true;false;true;false;false;false;false;false;true;false;false;false;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true].
Lemma closed_initial : Store.acc (10149%num) NutProof.MisaInitialConstants.MisaInitialConstants.reference_result.1=initial.
Proof. vm_compute. reflexivity. Qed.
Theorem actual_initial {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9849%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=initial.
Proof.
 pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.nodes NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.source_nodes NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.node_pending.
 have Equations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.nodes Facts.
 have Front:TypeFlowCertificates.frontier_type_facts te [::] by constructor.
 have Types:=TypeFlowCertificates.checked_type_targets_sound [::] NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.nodes [::(9849%num)] (Fuint 64) te Front Equations NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.cert64.
 have U9849:=Types (9849%num) (or_introl Logic.eq_refl).
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have Node10148:=Get lo_module_0_stmt_54247 ltac:(unfold NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.nodes,NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.statements;do 14 right;left;reflexivity).
 have [T10148 E10148]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (10148%num) _ Node10148 Logic.eq_refl.
 have Node9849:=Get lo_module_0_stmt_54248 ltac:(unfold NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.nodes,NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.statements;do 15 right;left;reflexivity).
 have [T9849 E9849]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (9849%num) _ Node9849 Logic.eq_refl.
 change (TE.vtyp (9849%num) te=TE.vtyp (10148%num) te) in T9849.
 change (TE.vtyp (10148%num) te=TE.vtyp (10149%num) te) in T10148.
 have U10148:TE.vtyp (10148%num) te=Fuint 64 by rewrite -T9849.
 have U10149:TE.vtyp (10149%num) te=Fuint 64 by rewrite -T10148.
 have Init:=NutProof.MisaInitialNodeValues.MisaInitialNodeValues.reference_initial_from_nodes choices phase [::] te store
 (NutProof.MisaInitialEdgeValues.MisaInitialEdgeValues.node_cone_on_edge view NutProof.MisaInitialConstants.MisaInitialConstants.reference_cone NutProof.MisaInitialEdgeValues.MisaInitialEdgeValues.reference_nodes NutProof.MisaInitialEdgeValues.MisaInitialEdgeValues.reference_pending).
 rewrite closed_initial in Init.
 change (Store.acc (10148%num) store=firrtl.LoCircuit.LoCircuit.fit (TE.vtyp (10149%num) te) (Store.acc (10149%num) store)) in E10148.
 change (Store.acc (9849%num) store=firrtl.LoCircuit.LoCircuit.fit (TE.vtyp (10148%num) te) (Store.acc (10148%num) store)) in E9849.
 rewrite U10149 Init in E10148. rewrite U10148 E10148 in E9849.
 exact E9849.
Qed.
Print Assumptions actual_initial.
End MisaReferenceInitialValue.
