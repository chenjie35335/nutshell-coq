From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion FastLoSegments NutCoreSegmentCertificates.
From NutProof Require DUTFrontendOpcodeBindings ActualRegisterLane.
Module ReferenceEventBindings.

Definition positions:seq nat:=[::51166;51596;51601;51602;51710;51711;51714;51827;51828;51829;51832;54097;54098;54101;54524;54525;54528].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_51166;lo_module_0_stmt_51596;lo_module_0_stmt_51601;lo_module_0_stmt_51602;lo_module_0_stmt_51710;lo_module_0_stmt_51711;lo_module_0_stmt_51714;lo_module_0_stmt_51827;lo_module_0_stmt_51828;lo_module_0_stmt_51829;lo_module_0_stmt_51832;lo_module_0_stmt_54097;lo_module_0_stmt_54098;lo_module_0_stmt_54101;lo_module_0_stmt_54524;lo_module_0_stmt_54525;lo_module_0_stmt_54528].
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition fields:seq(VarOrder.T*fgtyp):=[::(9916%num,Fuint 64);(8906%num,Fuint 64);(9920%num,Fuint 1);(8918%num,Fuint 1);(9919%num,Fuint 64);(8915%num,Fuint 64)].
Lemma initial_types:all(fun f=>TE.vtyp f.1(firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)==f.2)fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma type_frames:all(fun f=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1)lo_module_0_stmts)fields=true.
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
Lemma field_type {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields ->TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>In. apply(ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view).
 - rewrite type_env_filter nut_segment_declarations_correct.
   move/eqP:(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types In)=>Found. exact Found.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames In).
Qed.
End ReferenceEventBindings.
