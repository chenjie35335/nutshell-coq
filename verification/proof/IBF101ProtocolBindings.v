From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel OriginalX0Assertion TypeFlowCertificates ActualSelectedNodeEquations ActualFlatEdgeView ActualRegisterLane DUTAdd64SelectionTypes.
From NutProof Require TypeFlowCheckedFieldsSound DUTFrontendOpcodeBindings NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes.
Module IBF101ProtocolBindings.

Definition positions:seq nat:=[::9773;9774;9775;9776;9777;9778;9784;9785;9786;9787;9788;9789;9790;9791;9801;9802;9803].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_9773;lo_module_0_stmt_9774;lo_module_0_stmt_9775;lo_module_0_stmt_9776;lo_module_0_stmt_9777;lo_module_0_stmt_9778;lo_module_0_stmt_9784;lo_module_0_stmt_9785;lo_module_0_stmt_9786;lo_module_0_stmt_9787;lo_module_0_stmt_9788;lo_module_0_stmt_9789;lo_module_0_stmt_9790;lo_module_0_stmt_9791;lo_module_0_stmt_9801;lo_module_0_stmt_9802;lo_module_0_stmt_9803].
Lemma selected_slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma selected_filter:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition fields:seq(VarOrder.T*fgtyp):=[::(51406%num,Fuint 3);(51324%num,Fuint 1);(51294%num,Fuint 2);(46500%num,Fuint 4);(46570%num,Fuint 1);(46571%num,Fuint 1);(51491%num,Fuint 1);(51490%num,Fuint 1);(51488%num,Fuint 1);(51489%num,Fuint 1);(51487%num,Fuint 1);(51400%num,Fuint 1);(51460%num,Fuint 1);(51482%num,Fuint 1);(51481%num,Fuint 1);(51480%num,Fuint 1);(51479%num,Fuint 1);(51478%num,Fuint 1);(51477%num,Fuint 1);(51469%num,Fuint 1);(51279%num,Fuint 1);(51468%num,Fuint 1);(51280%num,Fuint 1)].
Definition type_positions:seq nat:=[::9713;9715;9735;9773;9774;9775;9776;9777;9778;9784;9785;9786;9787;9788;9789;9790;9791;9801;9802;9803].
Definition type_nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_9713;lo_module_0_stmt_9715;lo_module_0_stmt_9735;lo_module_0_stmt_9773;lo_module_0_stmt_9774;lo_module_0_stmt_9775;lo_module_0_stmt_9776;lo_module_0_stmt_9777;lo_module_0_stmt_9778;lo_module_0_stmt_9784;lo_module_0_stmt_9785;lo_module_0_stmt_9786;lo_module_0_stmt_9787;lo_module_0_stmt_9788;lo_module_0_stmt_9789;lo_module_0_stmt_9790;lo_module_0_stmt_9791;lo_module_0_stmt_9801;lo_module_0_stmt_9802;lo_module_0_stmt_9803].
Definition frontier:seq(VarOrder.T*fgtyp):=[::(46500%num,Fuint 4);(46570%num,Fuint 1);(46571%num,Fuint 1);(51292%num,Fuint 3);(51294%num,Fuint 2)].
Lemma type_slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)type_positions=type_nodes.
Proof. vm_compute;reflexivity. Qed.
Lemma type_bounds:all(fun n=>n<size lo_module_0_stmts)type_positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma type_filter:all x0_pending_filter type_nodes=true.
Proof. vm_compute;reflexivity. Qed.
Definition checked_fields:=TypeFlowCheckedFieldsSound.TypeFlowCheckedFieldsSound.check_fields fields(propagate_node_types type_nodes(frontier_type_table frontier)).
Lemma canonical_fields:checked_fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma initial_frontier:all(fun f=>TE.vtyp f.1(firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)==f.2)frontier=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frame_frontier:all(fun f=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1)lo_module_0_stmts)frontier=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma member_pending st:List.In st statements ->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending;apply List.filter_In;split.
 - rewrite -selected_slice in Member.
   apply(DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_bounds In).
   + exact Member.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_filter Member).
Qed.
Lemma type_pending st:List.In st type_nodes ->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending;apply List.filter_In;split.
 - rewrite -type_slice in Member.
   apply(DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts type_positions).
   + move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_bounds In).
   + exact Member.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_filter Member).
Qed.
Local Opaque TypeFlowCheckedFieldsSound.TypeFlowCheckedFieldsSound.check_fields.
Lemma fields_sound types:
 frontier_type_facts types frontier ->List.Forall(type_node_equation types)type_nodes ->
 forall id typ,List.In(id,typ)fields ->TE.vtyp id types=typ.
Proof.
 move=>Front Equations.
 exact(TypeFlowCheckedFieldsSound.TypeFlowCheckedFieldsSound.sound frontier type_nodes fields types Front Equations canonical_fields).
Qed.
Lemma field_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id typ:
 List.In(id,typ)fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 apply fields_sound.
 - apply List.Forall_forall. move=>[key value]In. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
   + rewrite type_env_filter nut_segment_declarations_correct.
     move/eqP:(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_frontier In)=>Found. exact Found.
   + exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ frame_frontier In).
 - have Tags:all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node type_nodes=true by reflexivity.
   have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view type_nodes Tags type_pending.
   exact(formal_node_equations_give_type_equations choices phase[::]_(ActualRegisterLane.ActualRegisterLane.lane_store view)type_nodes Facts).
Qed.
End IBF101ProtocolBindings.
