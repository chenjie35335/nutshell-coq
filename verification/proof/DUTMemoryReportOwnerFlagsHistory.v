From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTMemoryReportWidthOwnerHistory DUTMemoryReportFlagsOwnerStep DUTMemoryReportInitial DUTMemoryReportFlagsCarry.
Module DUTMemoryReportOwnerFlagsHistory.
Module H:=DUTMemoryReportWidthOwnerHistory.DUTMemoryReportWidthOwnerHistory.
Module O:=DUTMemoryReportFlagsOwnerStep.DUTMemoryReportFlagsOwnerStep.
Module B:=DUTMemoryReportFlagsBindings.DUTMemoryReportFlagsBindings.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module F:=DUTMemoryReportFlagsCarry.DUTMemoryReportFlagsCarry.
Local Opaque NutCoreModel.lo_module_0_stmts C.pending C.reg_ids C.type_env.
Theorem history_flags choices k states entry :
 H.history choices k states entry ->
 exists state,C.state_at [::] states=Some state /\
 (exists r w,Store.acc (13%num)(C.next_registers state)=[::r] /\
 Store.acc (11%num)(C.next_registers state)=[::w]) /\
 O.flags_owned (C.next_registers state) entry.
Proof.
 move=> History.
 induction History as [inputs initial Init | k previous entry inputs states view History IH Run].
 - have [state [Root Flags]]:=DUTMemoryReportInitial.DUTMemoryReportInitial.initial_flags choices inputs initial Init.
   exists state. split; first exact Root. split.
   + exists false,false. split; [exact (Flags B.ReadFlag)|exact (Flags B.WriteFlag)].
   + unfold O.flags_owned. move=> _. split; [exact (Flags B.ReadFlag)|exact (Flags B.WriteFlag)].
 - destruct IH as [old [Root [[r [w [Read Write]]] Owned]]].
   have CarryRead:=L.lane_current_carry view (B.reg B.ReadFlag) (B.width B.ReadFlag) (B.clock B.ReadFlag)
   (B.decl_prefix B.ReadFlag) (B.decl_suffix B.ReadFlag) old Root (B.decl_split B.ReadFlag)
   (B.decl_after B.ReadFlag) (F.pending_frame B.ReadFlag).
   change (Store.acc (13%num)(L.lane_store view)=Store.acc (13%num)(C.next_registers old)) in CarryRead.
   have CarryWrite:=L.lane_current_carry view (B.reg B.WriteFlag) (B.width B.WriteFlag) (B.clock B.WriteFlag)
   (B.decl_prefix B.WriteFlag) (B.decl_suffix B.WriteFlag) old Root (B.decl_split B.WriteFlag)
   (B.decl_after B.WriteFlag) (F.pending_frame B.WriteFlag).
   change (Store.acc (11%num)(L.lane_store view)=Store.acc (11%num)(C.next_registers old)) in CarryWrite.
   have CurrentRead:Store.acc (13%num)(L.lane_store view)=[::r] by rewrite CarryRead Read.
   have CurrentWrite:Store.acc (11%num)(L.lane_store view)=[::w] by rewrite CarryWrite Write.
   have CurrentOwned:O.flags_owned (L.lane_store view) entry.
   { unfold O.flags_owned. move=> Empty. rewrite CarryRead CarryWrite. exact (Owned Empty). }
   have NextOwned:=O.next_flags_owned view k entry r w CurrentRead CurrentWrite CurrentOwned.
   have [nr Nr]:=F.singleton_of_size _ (F.next_width view B.ReadFlag).
   have [nw Nw]:=F.singleton_of_size _ (F.next_width view B.WriteFlag).
   exists (V.view_state view). split; first exact (V.view_root view). split.
   + exists nr,nw. split; assumption.
   + exact NextOwned.
Qed.
Print Assumptions history_flags.
End DUTMemoryReportOwnerFlagsHistory.
