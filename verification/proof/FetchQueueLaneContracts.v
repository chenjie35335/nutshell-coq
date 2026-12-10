From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require FetchQueueSelectionBindings FetchQueueWriteBindings FetchQueueWriteView FetchQueueFields FetchQueueRegisterBindings.
Module FetchQueueLaneContracts.
Definition lane field slot := nth (FetchQueueWriteSemantics.FetchQueueWriteSemantics.Build_lane 0%num 0 0 0%num 0%num 0%num 0%num 0%num 0%num)FetchQueueWriteBindings.FetchQueueWriteBindings.lanes(2*slot+field).
Definition input field : VarOrder.T := if field==0 then 46396%num else 46394%num.
Lemma lane_facts field slot :field<2 ->slot<4 ->
 List.In(lane field slot)FetchQueueWriteBindings.FetchQueueWriteBindings.lanes /\
 FetchQueueWriteSemantics.FetchQueueWriteSemantics.reg(lane field slot)=FetchQueueSelectionBindings.FetchQueueSelectionBindings.source field slot /\
 FetchQueueWriteSemantics.FetchQueueWriteSemantics.width(lane field slot)=FetchQueueSelectionBindings.FetchQueueSelectionBindings.width field /\
 FetchQueueWriteSemantics.FetchQueueWriteSemantics.slot(lane field slot)=slot /\
 FetchQueueWriteSemantics.FetchQueueWriteSemantics.input(lane field slot)=input field.
Proof. intros Field Slot.
 destruct field as[|[|field]];try (change(field<0=true)in Field;rewrite ltn0 in Field;discriminate).
 all: destruct slot as[|[|[|[|slot]]]];try (change(slot<0=true)in Slot;rewrite ltn0 in Slot;discriminate).
 all: vm_compute;tauto.
Qed.
Theorem actual_write {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) field slot head enq reset:
 field<2 ->slot<4 ->head<4 ->
 Store.acc 47263%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 head ->
 Store.acc 48096%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::enq] ->
 Store.acc 46399%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::reset] ->
 Store.acc(FetchQueueSelectionBindings.FetchQueueSelectionBindings.source field slot)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint(FetchQueueSelectionBindings.FetchQueueSelectionBindings.width field))(if reset then from_nat(FetchQueueSelectionBindings.FetchQueueSelectionBindings.width field)0 else if enq&&(slot==head)then Store.acc(input field)(ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc(FetchQueueSelectionBindings.FetchQueueSelectionBindings.source field slot)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. intros Field Slot Head Index Enq Reset.
 have [Member[Reg[Width[Position Input]]]]:=lane_facts field slot Field Slot.
 have Value:=FetchQueueWriteView.FetchQueueWriteView.actual_write view(lane field slot)head enq reset Member Head Index Enq Reset.
 by rewrite Reg Width Position Input in Value.
Qed.
Theorem actual_carry {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) field slot root:
 field<2 ->slot<4 ->LoCircuit.LoCircuit.state_at [::]previous=Some root ->
 Store.acc(FetchQueueSelectionBindings.FetchQueueSelectionBindings.source field slot)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 Store.acc(FetchQueueSelectionBindings.FetchQueueSelectionBindings.source field slot)(LoCircuit.LoCircuit.next_registers root).
Proof. intros Field Slot Root.
 destruct field as[|[|field]];try (change(field<0=true)in Field;rewrite ltn0 in Field;discriminate).
 all: destruct slot as[|[|[|[|slot]]]];try (change(slot<0=true)in Slot;rewrite ltn0 in Slot;discriminate).
 - exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47731%num 64 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.word0_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.word0_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.word0_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.word0_decl_after ltac:(apply FetchQueueFields.FetchQueueFields.register_pending_frame;cbn[FetchQueueFields.FetchQueueFields.registers List.In];tauto)).
 - exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47614%num 64 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.word1_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.word1_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.word1_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.word1_decl_after ltac:(apply FetchQueueFields.FetchQueueFields.register_pending_frame;cbn[FetchQueueFields.FetchQueueFields.registers List.In];tauto)).
 - exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47497%num 64 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.word2_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.word2_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.word2_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.word2_decl_after ltac:(apply FetchQueueFields.FetchQueueFields.register_pending_frame;cbn[FetchQueueFields.FetchQueueFields.registers List.In];tauto)).
 - exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47380%num 64 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.word3_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.word3_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.word3_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.word3_decl_after ltac:(apply FetchQueueFields.FetchQueueFields.register_pending_frame;cbn[FetchQueueFields.FetchQueueFields.registers List.In];tauto)).
 - exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47728%num 39 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.pc0_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.pc0_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.pc0_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.pc0_decl_after ltac:(apply FetchQueueFields.FetchQueueFields.register_pending_frame;cbn[FetchQueueFields.FetchQueueFields.registers List.In];tauto)).
 - exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47611%num 39 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.pc1_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.pc1_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.pc1_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.pc1_decl_after ltac:(apply FetchQueueFields.FetchQueueFields.register_pending_frame;cbn[FetchQueueFields.FetchQueueFields.registers List.In];tauto)).
 - exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47494%num 39 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.pc2_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.pc2_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.pc2_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.pc2_decl_after ltac:(apply FetchQueueFields.FetchQueueFields.register_pending_frame;cbn[FetchQueueFields.FetchQueueFields.registers List.In];tauto)).
 - exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47377%num 39 46400%num FetchQueueRegisterBindings.FetchQueueRegisterBindings.pc3_decl_prefix FetchQueueRegisterBindings.FetchQueueRegisterBindings.pc3_decl_suffix root Root FetchQueueRegisterBindings.FetchQueueRegisterBindings.pc3_decl_split FetchQueueRegisterBindings.FetchQueueRegisterBindings.pc3_decl_after ltac:(apply FetchQueueFields.FetchQueueFields.register_pending_frame;cbn[FetchQueueFields.FetchQueueFields.registers List.In];tauto)).
Qed.
Print Assumptions actual_write.
Print Assumptions actual_carry.
End FetchQueueLaneContracts.
