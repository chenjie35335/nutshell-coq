From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic LoExpressionFacts.
From NutProof Require DUTLoadLatchBindings DUTLoadResultRoute.
Module DUTLoadLatchValues.





Lemma initial_known l:NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.reg l \in nut_initial_known.
Proof. destruct l;vm_compute;reflexivity. Qed.
Lemma pending_frame l:all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.reg l))(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=>Member.
 exact(nut_pending_targets_disjoint_initial_known _ Member(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (initial_known l))).
Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_next {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)l:
 Store.acc(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.reg l)(firrtl.LoCircuit.LoCircuit.next_registers(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.next_node l)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[word[Value Next]]:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_driver_value view(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.reg l)64(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.clock l)(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.decl_prefix l)(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.decl_suffix l)(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.drive_prefix l)(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.drive_suffix l)(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.drive_body l)(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.decl_split l)(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.drive_split l)(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.reg_member l)(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.decl_before l)(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.decl_after l)(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.drive_after l).
 change(Some(Store.acc(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.next_node l)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=Some word)in Value.
 injection Value as Same. subst word. exact Next.
Qed.
Theorem actual_capture choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)l:
 Store.acc(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.reg l)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.next_node l)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 have Carry:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry after(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.reg l)64(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.clock l)(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.decl_prefix l)(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.decl_suffix l)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.decl_split l)(NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.decl_after l)(pending_frame l).
 by rewrite Carry actual_next.
Qed.
(* Both registers capture on every real edge. No acceptance, response,
   reset, flush, or completion branch is discarded by this datapath fact. *)
Theorem actual_raw_capture choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 45233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1064%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)) /\
 Store.acc 45244%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 44957%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)).
Proof.
 have Data:=actual_capture choices p0 p1 older i0 s0 i1 s1 before after NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.ReadData.
 have Address:=actual_capture choices p0 p1 older i0 s0 i1 s1 before after NutProof.DUTLoadLatchBindings.DUTLoadLatchBindings.Address.
 change(Store.acc 45233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 44944%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)))in Data.
 rewrite(DUTLoadResultRoute.DUTLoadResultRoute.raw_backend before)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Data.
 split;[exact Data|exact Address].
Qed.
Print Assumptions actual_raw_capture.
End DUTLoadLatchValues.
