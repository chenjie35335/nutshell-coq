From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoExpressionFacts.
From NutProof Require DUTLoadLatchBindings DUTLoadResultRoute.
Module DUTLoadLatchValues.
Module B:=DUTLoadLatchBindings.DUTLoadLatchBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma initial_known l:B.reg l \in nut_initial_known.
Proof. destruct l;vm_compute;reflexivity. Qed.
Lemma pending_frame l:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(B.reg l))(C.pending lo_module_0_stmts).
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=>Member.
 exact(nut_pending_targets_disjoint_initial_known _ Member(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known l))).
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Theorem actual_next {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)l:
 Store.acc(B.reg l)(C.next_registers(V.view_state view))=C.fit(Fuint 64)(Store.acc(B.next_node l)(A.lane_store view)).
Proof.
 have[word[Value Next]]:=A.lane_driver_value view(B.reg l)64(B.clock l)(B.decl_prefix l)(B.decl_suffix l)(B.drive_prefix l)(B.drive_suffix l)(B.drive_body l)(B.decl_split l)(B.drive_split l)(B.reg_member l)(B.decl_before l)(B.decl_after l)(B.drive_after l).
 change(Some(Store.acc(B.next_node l)(A.lane_store view))=Some word)in Value.
 injection Value as Same. subst word. exact Next.
Qed.
Theorem actual_capture choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1)l:
 Store.acc(B.reg l)(A.lane_store after)=C.fit(Fuint 64)(Store.acc(B.next_node l)(A.lane_store before)).
Proof.
 have Carry:=A.lane_current_carry after(B.reg l)64(B.clock l)(B.decl_prefix l)(B.decl_suffix l)(V.view_state before)(V.view_root before)(B.decl_split l)(B.decl_after l)(pending_frame l).
 by rewrite Carry actual_next.
Qed.
(* Both registers capture on every real edge. No acceptance, response,
   reset, flush, or completion branch is discarded by this datapath fact. *)
Theorem actual_raw_capture choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 Store.acc 45233%num(A.lane_store after)=C.fit(Fuint 64)(Store.acc 1064%num(A.lane_store before)) /\
 Store.acc 45244%num(A.lane_store after)=C.fit(Fuint 64)(Store.acc 44957%num(A.lane_store before)).
Proof.
 have Data:=actual_capture choices p0 p1 older i0 s0 i1 s1 before after B.ReadData.
 have Address:=actual_capture choices p0 p1 older i0 s0 i1 s1 before after B.Address.
 change(Store.acc 45233%num(A.lane_store after)=C.fit(Fuint 64)(Store.acc 44944%num(A.lane_store before)))in Data.
 rewrite(DUTLoadResultRoute.DUTLoadResultRoute.raw_backend before)P.fit_idempotent in Data.
 split;[exact Data|exact Address].
Qed.
Print Assumptions actual_raw_capture.
End DUTLoadLatchValues.
