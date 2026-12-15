From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel NutCoreSegmentCertificates OriginalX0Assertion DUTFrontendOpcodeBindings ActualFlatEdgeView ActualRegisterLane.
From NutProof Require Import FastLoSegments.
Module CEBreakSystemFlagBindings.
Definition positions:seq nat:=[::19708;19709;19710;19711;19712;20092].
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_19708;lo_module_0_stmt_19709;lo_module_0_stmt_19710;lo_module_0_stmt_19711;lo_module_0_stmt_19712;lo_module_0_stmt_20092].
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Definition fields:seq(VarOrder.T*fgtyp):=[::(41540%num,Fuint 64);(41539%num,Fuint 7);(41494%num,Fuint 1);(41543%num,Fuint 1)].
Lemma initial_types:all(fun f=>TE.vtyp f.1(LoCircuit.LoCircuit.type_env lo_module_0_ports nut_segment_declarations)==f.2)fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frames:all(fun f=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1)lo_module_0_stmts)fields=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma pending st:List.In st statements ->List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold LoCircuit.LoCircuit.pending;apply List.filter_In;split.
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
End CEBreakSystemFlagBindings.
