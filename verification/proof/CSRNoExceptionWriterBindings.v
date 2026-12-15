From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates OriginalX0Assertion DUTFrontendOpcodeBindings ActualFlatEdgeView ActualRegisterLane.
From NutProof Require Import TypeFlowCertificates FastLoSegments.
From NutProof Require ActualSelectedNodeEquations.
Module CSRNoExceptionWriterBindings.

Definition positions:seq nat:=[::17773;17772;19766;19768;19811;19809;19810;19763;19764;20145;20146;20147;20148;20149;20150;21988;21989;21990;21991;21992;21993;21994;21995].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_17773;lo_module_0_stmt_17772;lo_module_0_stmt_19766;lo_module_0_stmt_19768;lo_module_0_stmt_19811;lo_module_0_stmt_19809;lo_module_0_stmt_19810;lo_module_0_stmt_19763;lo_module_0_stmt_19764;lo_module_0_stmt_20145;lo_module_0_stmt_20146;lo_module_0_stmt_20147;lo_module_0_stmt_20148;lo_module_0_stmt_20149;lo_module_0_stmt_20150;lo_module_0_stmt_21988;lo_module_0_stmt_21989;lo_module_0_stmt_21990;lo_module_0_stmt_21991;lo_module_0_stmt_21992;lo_module_0_stmt_21993;lo_module_0_stmt_21994;lo_module_0_stmt_21995].
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition fields:seq(VarOrder.T*fgtyp):=[::(41514%num,Fuint 1);(41515%num,Fuint 1);(41516%num,Fuint 1);(41517%num,Fuint 1);(41518%num,Fuint 1);(41519%num,Fuint 1);(41520%num,Fuint 1);(41521%num,Fuint 1);(41543%num,Fuint 1)].
Lemma initial_types:all(fun f=>TE.vtyp f.1(firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)==f.2)fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frames:all(fun f=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1)lo_module_0_stmts)fields=true.
Proof. vm_compute;reflexivity. Qed.
Definition type_nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_20149;lo_module_0_stmt_20148;lo_module_0_stmt_20146;lo_module_0_stmt_20145;lo_module_0_stmt_20150;lo_module_0_stmt_20147].
Definition targets2:seq VarOrder.T:=[::43284%num;43283%num;43286%num;43285%num].
Definition targets4:seq VarOrder.T:=[::43282%num;43281%num].
Lemma cert2:TypeFlowCertificates.check_type_targets targets2(Fuint 2)(TypeFlowCertificates.propagate_node_types type_nodes(TypeFlowCertificates.frontier_type_table fields))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma cert4:TypeFlowCertificates.check_type_targets targets4(Fuint 4)(TypeFlowCertificates.propagate_node_types type_nodes(TypeFlowCertificates.frontier_type_table fields))=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma pending st:List.In st statements ->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending;apply List.filter_In;split.
 - rewrite -slice in Member.
   apply(DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds In).
   + exact Member.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters Member).
Qed.
Lemma field_type{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof. move=>Member. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter NutCoreSegmentCertificates.nut_segment_declarations_correct. move/eqP:(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member)=>Initial. exact Initial.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ frames Member).
Qed.
Lemma node_type{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)targets width:
 TypeFlowCertificates.check_type_targets targets(Fuint width)(TypeFlowCertificates.propagate_node_types type_nodes(TypeFlowCertificates.frontier_type_table fields))=true ->
 forall id,List.In id targets->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width.
Proof.
 move=>Check id Member.
 have Front:TypeFlowCertificates.frontier_type_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)fields.
 { apply List.Forall_forall. move=>[key typ]In. exact(field_type view key typ In). }
 have Equations:List.Forall(TypeFlowCertificates.type_node_equation(ActualFlatEdgeView.ActualFlatEdgeView.view_types view))type_nodes.
 { have Tags:all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node type_nodes=true by reflexivity.
   have Members:forall st,List.In st type_nodes ->List.In st statements.
   { move=>st In. cbn[type_nodes List.In]in In. cbn[statements List.In]. tauto. }
   have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view type_nodes Tags(fun st In=>pending st(Members st In)).
   exact(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(firrtl.LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))type_nodes Facts). }
 exact(TypeFlowCertificates.checked_type_targets_sound fields type_nodes targets(Fuint width)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)Front Equations Check id Member).
Qed.
End CSRNoExceptionWriterBindings.
