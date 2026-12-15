From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView TypeFlowCertificates DUTLoadResultRouteBindings DUTLSUOuterCompletionTypes.
Module DUTLoadResultRouteTypes.


Definition nodes : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_17604;lo_module_0_stmt_17605;lo_module_0_stmt_17606;lo_module_0_stmt_17607;lo_module_0_stmt_17608;lo_module_0_stmt_17609;lo_module_0_stmt_17610;lo_module_0_stmt_17611;lo_module_0_stmt_17612;lo_module_0_stmt_17613;lo_module_0_stmt_17614;lo_module_0_stmt_17615;lo_module_0_stmt_17616;lo_module_0_stmt_17617;lo_module_0_stmt_17618;lo_module_0_stmt_17619;lo_module_0_stmt_17620;lo_module_0_stmt_17621;lo_module_0_stmt_17622;lo_module_0_stmt_17623;lo_module_0_stmt_17624;lo_module_0_stmt_17625;lo_module_0_stmt_17626;lo_module_0_stmt_17627;lo_module_0_stmt_17628;lo_module_0_stmt_17629;lo_module_0_stmt_17630;lo_module_0_stmt_17631;lo_module_0_stmt_17632;lo_module_0_stmt_17633;lo_module_0_stmt_17634;lo_module_0_stmt_17635;lo_module_0_stmt_17636;lo_module_0_stmt_17637;lo_module_0_stmt_17638;lo_module_0_stmt_17639;lo_module_0_stmt_17640;lo_module_0_stmt_17641;lo_module_0_stmt_17642;lo_module_0_stmt_17643;lo_module_0_stmt_17644;lo_module_0_stmt_17645;lo_module_0_stmt_17646;lo_module_0_stmt_17647;lo_module_0_stmt_17648;lo_module_0_stmt_17649;lo_module_0_stmt_17650;lo_module_0_stmt_17651;lo_module_0_stmt_17652;lo_module_0_stmt_17653;lo_module_0_stmt_17654;lo_module_0_stmt_17655;lo_module_0_stmt_17656;lo_module_0_stmt_17657;lo_module_0_stmt_17658;lo_module_0_stmt_17659;lo_module_0_stmt_17660;lo_module_0_stmt_17661;lo_module_0_stmt_17662;lo_module_0_stmt_17663;lo_module_0_stmt_17664;lo_module_0_stmt_17665;lo_module_0_stmt_17666;lo_module_0_stmt_17667;lo_module_0_stmt_17668;lo_module_0_stmt_17669;lo_module_0_stmt_17670;lo_module_0_stmt_17671;lo_module_0_stmt_17672;lo_module_0_stmt_17673;lo_module_0_stmt_17674;lo_module_0_stmt_17675;lo_module_0_stmt_17676;lo_module_0_stmt_17677;lo_module_0_stmt_17678;lo_module_0_stmt_17679;lo_module_0_stmt_17680;lo_module_0_stmt_17681;lo_module_0_stmt_17682;lo_module_0_stmt_17683;lo_module_0_stmt_17684;lo_module_0_stmt_17685;lo_module_0_stmt_17686;lo_module_0_stmt_17687;lo_module_0_stmt_17688;lo_module_0_stmt_17689;lo_module_0_stmt_17690;lo_module_0_stmt_17709;lo_module_0_stmt_17710;lo_module_0_stmt_17711;lo_module_0_stmt_18059;lo_module_0_stmt_18060].
Definition targets : seq VarOrder.T := [::45303%num;45302%num;45256%num;44994%num;44982%num].
Definition frontiers_table := NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.wires ++ [::(44995%num,Fuint 1)].
Lemma type_certificate : check_type_targets targets (Fuint 64)
 (propagate_node_types nodes (frontier_type_table frontiers_table))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) frontiers_table.
Proof.
 unfold frontier_type_facts,frontiers_table,NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.wires.
 repeat (apply List.Forall_cons; [apply NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.wire_type; cbn [NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.wires List.In];tauto|]).
 apply List.Forall_cons.
 - apply DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.node_type.
   cbn[DUTLSUOuterCompletionTypes.DUTLSUOuterCompletionTypes.targets List.In];tauto.
 - constructor.
Qed.
Lemma equations choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) sink body|_=>False end) nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 have Included:List.In st NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.statements.
 { cbn[nodes List.In]in Member. cbn[NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.statements List.In];tauto. }
 have Pending:=NutProof.DUTLoadResultRouteBindings.DUTLoadResultRouteBindings.member_pending st Included.
 destruct st; try discriminate Tag. exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem node_type choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id targets -> TE.vtyp id (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 apply (checked_type_targets_sound frontiers_table nodes targets (Fuint 64) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact (frontiers choices phase previous inputs states view).
 - exact (formal_node_equations_give_type_equations choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) nodes (equations choices phase previous inputs states view)).
 - exact type_certificate.
Qed.
Print Assumptions node_type.
End DUTLoadResultRouteTypes.
