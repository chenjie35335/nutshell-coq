From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers.
From NutProof Require ReferenceRFBitwiseBindings ReferenceRFActiveEffectBindings ReferenceMemoryInstructionView ValueFlowCertificates ValueFlowTypedTargets.
Module ReferenceRFBitwiseInstruction.
Import ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.
Definition guard f : VarOrder.T := match f with F0=>(33445%num)|F1=>(33522%num)|F2=>(33599%num)|F3=>(34278%num)|F4=>(34352%num)|F5=>(34426%num)|F6=>(25246%num)|F7=>(25391%num)|F8=>(25536%num) end.
Definition positions f : seq(nat*nat) := match f with F0=>[::(189,16);(189,17)]|F1=>[::(189,21);(189,22)]|F2=>[::(189,26);(189,27)]|F3=>[::(189,58);(189,59)]|F4=>[::(189,62);(189,63)]|F5=>[::(189,66);(189,67)]|F6=>[::(226,4);(226,5)]|F7=>[::(226,6);(226,7)]|F8=>[::(226,8);(226,9)] end.
Definition nodes f := map reference_type_position_statement(positions f).
Lemma positions_valid f : all ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position (positions f)=true.
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma node_tags f : all(fun st=>match st with Snode _ _=>true|_=>false end)(nodes f)=true.
Proof. destruct f;vm_compute;reflexivity. Qed.
Definition empty_word (blocked:bool) := from_nat 32 (if blocked then 19 else 0).
Definition frontier blocked := [::((14936%num),(Fuint 32,empty_word blocked))].
Lemma empty_certificate f blocked : ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (guard f)(Fuint 1)[::false]
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier blocked)(nodes f))=true.
Proof. destruct f,blocked;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma actual_equations f {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))(nodes f).
Proof.
 apply List.Forall_forall. intros st Member.
 have Tag:=TFN.all_list_member _ _ _ _ (node_tags f) Member.
 have Actual:List.In st lo_module_0_stmts.
 { unfold nodes in Member. apply List.in_map_iff in Member as [position [Same Member]]. subst st.
   apply ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member.
   exact(TFN.all_list_member _ _ _ _ (positions_valid f) Member). }
 destruct st;try discriminate Tag.
 apply ActualFlatEdgeView.ActualFlatEdgeView.view_nodes. apply type_source_snode_pending. exact Actual.
Qed.
Lemma empty_guard_false f blocked {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=empty_word blocked ->
 Store.acc(guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intro Word.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier blocked).
 { constructor;last constructor. split;last exact Word.
   exact(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view). }
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Front (actual_equations f view)(empty_certificate f blocked))).
Qed.
Theorem active_instruction f {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc(guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc (9772%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 is_zero(Store.acc (41233%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 Store.acc (14936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=low 32(Store.acc (9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intro Active. have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 case Enabled:(is_zero(Store.acc (9772%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))) in Shape.
 - have Empty:=empty_guard_false f false view Shape. rewrite Empty in Active. discriminate Active.
 - case Original:(is_zero(Store.acc (41233%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))) in Shape.
   + have Empty:=empty_guard_false f true view Shape. rewrite Empty in Active. discriminate Active.
   + exact(conj Enabled(conj Original Shape)).
Qed.
Print Assumptions empty_guard_false.
Print Assumptions active_instruction.
End ReferenceRFBitwiseInstruction.
