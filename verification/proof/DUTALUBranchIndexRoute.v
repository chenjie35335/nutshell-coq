From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ReferenceRFActiveEffectBindings ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module DUTALUBranchIndexRoute.




Definition fields:seq(VarOrder.T*fgtyp):=[::(7974%num,Fuint 4);(41581%num,Fuint 4)].
Definition positions:seq nat:=[::56509;21935].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_56509;lo_module_0_stmt_21935].
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filters:all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initials:all(fun f=>TE.vtyp f.1(firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)==f.2)fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma frames:all(fun f=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1)lo_module_0_stmts)fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma pending st:List.In st statements->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite -slice in Source.
   apply(selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + move=>n In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds In).
   + exact Source.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filters Member).
Qed.
Lemma field_type{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)id typ:
 List.In(id,typ)fields->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=>Member. have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initials Member.
 have Frame:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ frames Member.
 cbn[fst snd]in Initial. move/eqP:Initial=>Initial. exact(NutProof.ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view id typ Initial Frame).
Qed.
Theorem actual_route{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 41581%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 4)(Store.acc 7610%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41581%num 7974%num 4 ltac:(apply pending;cbn[statements List.In];tauto)ltac:(apply field_type;cbn[fields List.In];tauto))
 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7974%num 7610%num 4 ltac:(apply pending;cbn[statements List.In];tauto)ltac:(apply field_type;cbn[fields List.In];tauto))NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions actual_route.
End DUTALUBranchIndexRoute.
