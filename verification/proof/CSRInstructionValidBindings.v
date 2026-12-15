From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates OriginalX0Assertion DUTFrontendOpcodeBindings ActualFlatEdgeView ActualRegisterLane.
From NutProof Require Import FastLoSegments.
Module CSRInstructionValidBindings.

Definition positions:seq nat:=[::21635;21636;21637;21638;21643;21644;21645;21646;21660;21661;21668;21672;21943;21969;22013;56474;56516;56531].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_21635;lo_module_0_stmt_21636;lo_module_0_stmt_21637;lo_module_0_stmt_21638;lo_module_0_stmt_21643;lo_module_0_stmt_21644;lo_module_0_stmt_21645;lo_module_0_stmt_21646;lo_module_0_stmt_21660;lo_module_0_stmt_21661;lo_module_0_stmt_21668;lo_module_0_stmt_21672;lo_module_0_stmt_21943;lo_module_0_stmt_21969;lo_module_0_stmt_22013;lo_module_0_stmt_56474;lo_module_0_stmt_56516;lo_module_0_stmt_56531].
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition fields:seq(VarOrder.T*fgtyp):=[::(7967%num,Fuint 3);(8009%num,Fuint 1);(7951%num,Fuint 1);(41496%num,Fuint 1);(41543%num,Fuint 1);(41573%num,Fuint 1)].
Lemma initial_types:all(fun f=>TE.vtyp f.1(firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)==f.2)fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frames:all(fun f=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1)lo_module_0_stmts)fields=true.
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
End CSRInstructionValidBindings.
