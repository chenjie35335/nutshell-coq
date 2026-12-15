From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMStrictLinkedCheckerWindow.
From NutProof Require IMCExceptionTerminalSource IMCExceptionCursorLedger IMCExceptionSystemBreakRun
 IMCExceptionBreakMask IMCExceptionSystemBreakPage.
Module IMCExceptionBreakPacket.
Import IMCExceptionTerminalSource.IMCExceptionTerminalSource.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionSystemBreakRun.IMCExceptionSystemBreakRun.
Import IMCExceptionSystemBreakPage.IMCExceptionSystemBreakPage.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Local Opaque Store.acc TE.vtyp lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.

(* The projected raw instruction, CSR operand, breakpoint bit 12 and
   access-fault bit 14 all come from the same capture and issue slot.
   No assumption that an ordinary reference handler won is needed. *)
Theorem ordinary_break_clear choices initial whole (ex before after:point choices):
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole ex before ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 9772%num(wires after))=false ->
 low 32(Store.acc 9773%num(wires after))=from_N 32 1048691 ->
 is_zero(Store.acc 43250%num(wires ex))=false ->
 is_zero(Store.acc 41530%num(wires ex))=true.
Proof.
 move=>L0 L1 Valid Ordinary Won.
 have [owner [id [source [_ [_ [Capture Packet]]]]]]:=observed_packet
    choices initial whole ex before after L0 L1 Valid.
 have [Word [[_ [_ Operand]] Fields]]:=Packet.
 destruct Capture as [old [input [past [origins [v [_ [Same _]]]]]]].
 subst source.
 have [middle [obs [_ O]]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.two_views _ _ _ _ _ _ L0 L1.
 unfold wires in Valid,Ordinary. rewrite -O in Valid,Ordinary.
 exact(IMCExceptionBreakMask.IMCExceptionBreakMask.ordinary_clear v (actual choices ex) middle obs
    Word Operand (Fields 12 Logic.eq_refl) (Fields 14 Logic.eq_refl) Valid Ordinary Won).
Qed.

Theorem high_masks_ordinary choices initial whole (ex before after:point choices):
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole ex before ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 9772%num(wires after))=false ->
 low 32(Store.acc 9773%num(wires after))=from_N 32 1048691 ->
 is_zero(Store.acc 41530%num(wires ex))=false ->
 is_zero(Store.acc 43250%num(wires ex))=true.
Proof.
 move=>L0 L1 Valid Ordinary Access. case Won:(is_zero(Store.acc 43250%num(wires ex)));first reflexivity.
 have Clear:=ordinary_break_clear _ _ _ _ _ _ L0 L1 Valid Ordinary Won.
 by rewrite Access in Clear.
Qed.

(* This equivalence uses only the two adjacent physical links and
   coverage of this access-fault row by an ordinary raw trigger. *)
Theorem priority_window choices initial whole (ex before after:point choices):
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole ex before ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 is_zero(Store.acc 9772%num(wires after))=false ->
 (is_zero(Store.acc 41530%num(wires ex))=false -> exists i,ordinary_trigger (wires after) i) ->
 ((is_zero(Store.acc 41530%num(wires ex))=false ->
   forall i,ordinary_trigger (wires after) i ->
   i=EBREAK /\ (is_zero(Store.acc 43311%num(wires ex))=false \/ is_zero(Store.acc 41528%num(wires ex))=false))
  <-> is_zero(Store.acc 41530%num(wires ex))=true).
Proof.
 move=>L0 L1 Valid Cover.
 have [owner [id [source [_ [_ [Capture Packet]]]]]]:=observed_packet
    choices initial whole ex before after L0 L1 Valid.
 have [Word [[_ [_ Operand]] Fields]]:=Packet.
 destruct Capture as [old [input [past [origins [v [_ [Same _]]]]]]].
 subst source.
 have [middle [obs [_ O]]]:=IMStrictLinkedCheckerWindow.IMStrictLinkedCheckerWindow.two_views
    _ _ _ _ _ _ L0 L1.
 unfold wires in Cover,Valid |- *. rewrite -O in Cover,Valid |- *.
 exact(IMCExceptionBreakMask.IMCExceptionBreakMask.priority_exact v (actual choices ex) middle obs
    Word Operand (Fields 12 Logic.eq_refl) (Fields 14 Logic.eq_refl) Valid
    (ordinary_trigger (lane_store obs)) (fun Trigger=>proj1 Trigger) Cover).
Qed.
End IMCExceptionBreakPacket.
