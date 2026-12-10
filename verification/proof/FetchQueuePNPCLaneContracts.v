From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require FetchQueuePNPCSelectionBindings FetchQueuePNPCWriteBindings FetchQueuePNPCWriteView FetchQueuePNPCFields FetchQueuePNPCRegisterBindings.
Module FetchQueuePNPCLaneContracts.
Definition lane field slot := nth (FetchQueueWriteSemantics.FetchQueueWriteSemantics.Build_lane 0%num 0 0 0%num 0%num 0%num 0%num 0%num 0%num)FetchQueuePNPCWriteBindings.FetchQueuePNPCWriteBindings.lanes(2*slot+field).
Definition input field : VarOrder.T := if field==0 then 46396%num else 46392%num.
Lemma lane_facts field slot :field<2 ->slot<4 ->
 List.In(lane field slot)FetchQueuePNPCWriteBindings.FetchQueuePNPCWriteBindings.lanes /\
 FetchQueueWriteSemantics.FetchQueueWriteSemantics.reg(lane field slot)=FetchQueuePNPCSelectionBindings.FetchQueuePNPCSelectionBindings.source field slot /\
 FetchQueueWriteSemantics.FetchQueueWriteSemantics.width(lane field slot)=FetchQueuePNPCSelectionBindings.FetchQueuePNPCSelectionBindings.width field /\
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
 Store.acc(FetchQueuePNPCSelectionBindings.FetchQueuePNPCSelectionBindings.source field slot)(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 LoCircuit.LoCircuit.fit(Fuint(FetchQueuePNPCSelectionBindings.FetchQueuePNPCSelectionBindings.width field))(if reset then from_nat(FetchQueuePNPCSelectionBindings.FetchQueuePNPCSelectionBindings.width field)0 else if enq&&(slot==head)then Store.acc(input field)(ActualRegisterLane.ActualRegisterLane.lane_store view) else Store.acc(FetchQueuePNPCSelectionBindings.FetchQueuePNPCSelectionBindings.source field slot)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. intros Field Slot Head Index Enq Reset.
 have [Member[Reg[Width[Position Input]]]]:=lane_facts field slot Field Slot.
 have Value:=FetchQueuePNPCWriteView.FetchQueuePNPCWriteView.actual_write view(lane field slot)head enq reset Member Head Index Enq Reset.
 by rewrite Reg Width Position Input in Value.
Qed.
Theorem actual_carry {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) field slot root:
 field<2 ->slot<4 ->LoCircuit.LoCircuit.state_at [::]previous=Some root ->
 Store.acc(FetchQueuePNPCSelectionBindings.FetchQueuePNPCSelectionBindings.source field slot)(ActualRegisterLane.ActualRegisterLane.lane_store view)=
 Store.acc(FetchQueuePNPCSelectionBindings.FetchQueuePNPCSelectionBindings.source field slot)(LoCircuit.LoCircuit.next_registers root).
Proof. intros Field Slot Root.
 destruct field as[|[|field]];try (change(field<0=true)in Field;rewrite ltn0 in Field;discriminate).
 all: destruct slot as[|[|[|[|slot]]]];try (change(slot<0=true)in Slot;rewrite ltn0 in Slot;discriminate).
 - exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47731%num 64 46400%num FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.word0_decl_prefix FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.word0_decl_suffix root Root FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.word0_decl_split FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.word0_decl_after ltac:(apply FetchQueuePNPCFields.FetchQueuePNPCFields.register_pending_frame;cbn[FetchQueuePNPCFields.FetchQueuePNPCFields.registers List.In];tauto)).
 - exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47614%num 64 46400%num FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.word1_decl_prefix FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.word1_decl_suffix root Root FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.word1_decl_split FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.word1_decl_after ltac:(apply FetchQueuePNPCFields.FetchQueuePNPCFields.register_pending_frame;cbn[FetchQueuePNPCFields.FetchQueuePNPCFields.registers List.In];tauto)).
 - exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47497%num 64 46400%num FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.word2_decl_prefix FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.word2_decl_suffix root Root FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.word2_decl_split FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.word2_decl_after ltac:(apply FetchQueuePNPCFields.FetchQueuePNPCFields.register_pending_frame;cbn[FetchQueuePNPCFields.FetchQueuePNPCFields.registers List.In];tauto)).
 - exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47380%num 64 46400%num FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.word3_decl_prefix FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.word3_decl_suffix root Root FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.word3_decl_split FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.word3_decl_after ltac:(apply FetchQueuePNPCFields.FetchQueuePNPCFields.register_pending_frame;cbn[FetchQueuePNPCFields.FetchQueuePNPCFields.registers List.In];tauto)).
 - exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47725%num 39 46400%num FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.pc0_decl_prefix FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.pc0_decl_suffix root Root FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.pc0_decl_split FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.pc0_decl_after ltac:(apply FetchQueuePNPCFields.FetchQueuePNPCFields.register_pending_frame;cbn[FetchQueuePNPCFields.FetchQueuePNPCFields.registers List.In];tauto)).
 - exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47608%num 39 46400%num FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.pc1_decl_prefix FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.pc1_decl_suffix root Root FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.pc1_decl_split FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.pc1_decl_after ltac:(apply FetchQueuePNPCFields.FetchQueuePNPCFields.register_pending_frame;cbn[FetchQueuePNPCFields.FetchQueuePNPCFields.registers List.In];tauto)).
 - exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47491%num 39 46400%num FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.pc2_decl_prefix FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.pc2_decl_suffix root Root FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.pc2_decl_split FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.pc2_decl_after ltac:(apply FetchQueuePNPCFields.FetchQueuePNPCFields.register_pending_frame;cbn[FetchQueuePNPCFields.FetchQueuePNPCFields.registers List.In];tauto)).
 - exact(ActualRegisterLane.ActualRegisterLane.lane_current_carry view 47374%num 39 46400%num FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.pc3_decl_prefix FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.pc3_decl_suffix root Root FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.pc3_decl_split FetchQueuePNPCRegisterBindings.FetchQueuePNPCRegisterBindings.pc3_decl_after ltac:(apply FetchQueuePNPCFields.FetchQueuePNPCFields.register_pending_frame;cbn[FetchQueuePNPCFields.FetchQueuePNPCFields.registers List.In];tauto)).
Qed.
Print Assumptions actual_write.
Print Assumptions actual_carry.
End FetchQueuePNPCLaneContracts.
