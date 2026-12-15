From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView TypeFlowCertificates DUTMemoryRequestPipelineFaultBindings.
Module DUTMemoryRequestPipelineFaultTypes.


Definition nodes : seq NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.stmt := [::lo_module_0_stmt_59723;lo_module_0_stmt_59725;lo_module_0_stmt_59727;lo_module_0_stmt_59728;lo_module_0_stmt_59729;lo_module_0_stmt_59621;lo_module_0_stmt_59622;lo_module_0_stmt_59730;lo_module_0_stmt_59732;lo_module_0_stmt_59733;lo_module_0_stmt_59784;lo_module_0_stmt_59786;lo_module_0_stmt_59787;lo_module_0_stmt_59788;lo_module_0_stmt_59789;lo_module_0_stmt_59790;lo_module_0_stmt_59822;lo_module_0_stmt_59824;lo_module_0_stmt_59825;lo_module_0_stmt_59826;lo_module_0_stmt_59827;lo_module_0_stmt_59828;lo_module_0_stmt_59829;lo_module_0_stmt_59830;lo_module_0_stmt_59831;lo_module_0_stmt_59832;lo_module_0_stmt_59833;lo_module_0_stmt_59834;lo_module_0_stmt_59835;lo_module_0_stmt_59836;lo_module_0_stmt_59839;lo_module_0_stmt_59840;lo_module_0_stmt_59841;lo_module_0_stmt_59842;lo_module_0_stmt_59843;lo_module_0_stmt_59845;lo_module_0_stmt_59847;lo_module_0_stmt_59848;lo_module_0_stmt_59849;lo_module_0_stmt_59850;lo_module_0_stmt_59731;lo_module_0_stmt_59851;lo_module_0_stmt_59852;lo_module_0_stmt_59853;lo_module_0_stmt_59854;lo_module_0_stmt_59855;lo_module_0_stmt_59856;lo_module_0_stmt_59857;lo_module_0_stmt_59858;lo_module_0_stmt_59859;lo_module_0_stmt_59860;lo_module_0_stmt_59861;lo_module_0_stmt_59862;lo_module_0_stmt_59863;lo_module_0_stmt_59864;lo_module_0_stmt_59865;lo_module_0_stmt_59866;lo_module_0_stmt_60209;lo_module_0_stmt_60210;lo_module_0_stmt_60211;lo_module_0_stmt_60212;lo_module_0_stmt_60213;lo_module_0_stmt_60207;lo_module_0_stmt_60208;lo_module_0_stmt_60214;lo_module_0_stmt_60215;lo_module_0_stmt_61425].
Definition targets_1:seq VarOrder.T := [::5359%num;5361%num;5360%num;5358%num;5357%num;5440%num;4936%num;5356%num;5355%num;5280%num;5325%num;5324%num;5323%num;5322%num;5321%num;5286%num;5292%num;5291%num;5290%num;5289%num;5288%num;5287%num;5285%num;5284%num;5283%num;5282%num;5281%num;5279%num;5278%num;4301%num;5275%num;5274%num;5273%num;5263%num;5267%num;5269%num;5268%num;5266%num;5265%num;5264%num;5258%num;5262%num;5249%num;5261%num;5260%num;5255%num;5259%num;5257%num;5256%num;5254%num;5253%num;5252%num;5251%num;5250%num;5248%num;5247%num;4299%num;4958%num;4957%num;4956%num;4954%num;4953%num;4959%num;4955%num;4952%num;4325%num;3724%num].
Lemma type_certificate_1:check_type_targets targets_1(Fuint 1)(propagate_node_types nodes(frontier_type_table NutProof.DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wires))=true.
Proof. vm_compute. reflexivity. Qed.
Lemma node_tags : all (fun st=>match st with Snode _ _=>true|_=>false end) nodes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.pending NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.reg_ids NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.type_env TE.vtyp.
Lemma frontiers choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 frontier_type_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) NutProof.DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wires.
Proof.
 unfold frontier_type_facts,NutProof.DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wires.
 repeat (apply List.Forall_cons; [apply NutProof.DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wire_type; cbn [NutProof.DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wires List.In];tauto|]); constructor.
Qed.
Lemma equations choices phase previous inputs states (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (fun st=>match st with Snode sink body=>
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) sink body|_=>False end) nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags Member.
 have Included:List.In st NutProof.DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statements.
 { cbn[nodes List.In]in Member. cbn[NutProof.DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statements List.In];tauto. }
 have Pending:=NutProof.DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.member_pending st Included.
 destruct st; try discriminate Tag. exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem node_type_1 choices phase previous inputs states(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id :List.In id targets_1 ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 apply(checked_type_targets_sound NutProof.DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wires nodes targets_1(Fuint 1)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact(frontiers choices phase previous inputs states view).
 - exact(formal_node_equations_give_type_equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))nodes(equations choices phase previous inputs states view)).
 - exact type_certificate_1.
Qed.
End DUTMemoryRequestPipelineFaultTypes.
