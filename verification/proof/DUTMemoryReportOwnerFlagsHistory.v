From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTMemoryReportWidthOwnerHistory DUTMemoryReportFlagsOwnerStep DUTMemoryReportInitial DUTMemoryReportFlagsCarry.
Module DUTMemoryReportOwnerFlagsHistory.







Local Opaque NutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Theorem history_flags choices k states entry :
 NutProof.DUTMemoryReportWidthOwnerHistory.DUTMemoryReportWidthOwnerHistory.history choices k states entry ->
 exists state,firrtl.LoCircuit.LoCircuit.state_at [::] states=Some state /\
 (exists r w,Store.acc (13%num)(firrtl.LoCircuit.LoCircuit.next_registers state)=[::r] /\
 Store.acc (11%num)(firrtl.LoCircuit.LoCircuit.next_registers state)=[::w]) /\
 NutProof.DUTMemoryReportFlagsOwnerStep.DUTMemoryReportFlagsOwnerStep.flags_owned (firrtl.LoCircuit.LoCircuit.next_registers state) entry.
Proof.
 move=> History.
 induction History as [inputs initial Init | k previous entry inputs states view History IH Run].
 - have [state [Root Flags]]:=DUTMemoryReportInitial.DUTMemoryReportInitial.initial_flags choices inputs initial Init.
   exists state. split; first exact Root. split.
   + exists false,false. split; [exact (Flags NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag)|exact (Flags NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag)].
   + unfold NutProof.DUTMemoryReportFlagsOwnerStep.DUTMemoryReportFlagsOwnerStep.flags_owned. move=> _. split; [exact (Flags NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag)|exact (Flags NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag)].
 - destruct IH as [old [Root [[r [w [Read Write]]] Owned]]].
   have CarryRead:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag) (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.width NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag) (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.clock NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag)
   (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_prefix NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag) (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_suffix NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag) old Root (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_split NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag)
   (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_after NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag) (NutProof.DUTMemoryReportFlagsCarry.DUTMemoryReportFlagsCarry.pending_frame NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag).
   change (Store.acc (13%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc (13%num)(firrtl.LoCircuit.LoCircuit.next_registers old)) in CarryRead.
   have CarryWrite:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.reg NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag) (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.width NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag) (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.clock NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag)
   (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_prefix NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag) (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_suffix NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag) old Root (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_split NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag)
   (NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.decl_after NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag) (NutProof.DUTMemoryReportFlagsCarry.DUTMemoryReportFlagsCarry.pending_frame NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag).
   change (Store.acc (11%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc (11%num)(firrtl.LoCircuit.LoCircuit.next_registers old)) in CarryWrite.
   have CurrentRead:Store.acc (13%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::r] by rewrite CarryRead Read.
   have CurrentWrite:Store.acc (11%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::w] by rewrite CarryWrite Write.
   have CurrentOwned:NutProof.DUTMemoryReportFlagsOwnerStep.DUTMemoryReportFlagsOwnerStep.flags_owned (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) entry.
   { unfold NutProof.DUTMemoryReportFlagsOwnerStep.DUTMemoryReportFlagsOwnerStep.flags_owned. move=> Empty. rewrite CarryRead CarryWrite. exact (Owned Empty). }
   have NextOwned:=NutProof.DUTMemoryReportFlagsOwnerStep.DUTMemoryReportFlagsOwnerStep.next_flags_owned view k entry r w CurrentRead CurrentWrite CurrentOwned.
   have [nr Nr]:=NutProof.DUTMemoryReportFlagsCarry.DUTMemoryReportFlagsCarry.singleton_of_size _ (NutProof.DUTMemoryReportFlagsCarry.DUTMemoryReportFlagsCarry.next_width view NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.ReadFlag).
   have [nw Nw]:=NutProof.DUTMemoryReportFlagsCarry.DUTMemoryReportFlagsCarry.singleton_of_size _ (NutProof.DUTMemoryReportFlagsCarry.DUTMemoryReportFlagsCarry.next_width view NutProof.DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.WriteFlag).
   exists (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split; first exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view). split.
   + exists nr,nw. split; assumption.
   + exact NextOwned.
Qed.
Print Assumptions history_flags.
End DUTMemoryReportOwnerFlagsHistory.
