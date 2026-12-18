From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution MemoryDataHistory
 MemoryReportFlagCone MemoryReportFlagStep MemoryReportFlagBits.
Module MemoryReportSourceCases.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module H := MemoryDataHistory.MemoryDataHistory.
Import ActualFlatEdgeView ActualRegisterLane.
Local Notation flag := (MemoryReportFlagStep.MemoryReportFlagStep.reg).
Local Notation next_bit := (MemoryReportFlagStep.MemoryReportFlagStep.next_bit).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env R.eval_module.
Lemma classification (read r w rr wr response:bool) :
 next_bit read r w rr wr response = true ->
 if read then rr = true \/ (rr = false /\ wr = false /\ r = true)
 else (rr = false /\ wr = true) \/ (rr = false /\ wr = false /\ w = true).
Proof. destruct read,r,w,rr,wr,response; vm_compute; intuition discriminate. Qed.
Theorem capture_or_hold choices read init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall phase previous sample states (view:edge_view choices phase previous sample states),
 ProtocolRun.execute choices start xs previous ->
 Store.acc (flag read) (C.next_registers (view_state view)) = [::true] ->
 H.issue read (lane_store view) \/
 (H.quiet (lane_store view) /\ Store.acc (flag read) (lane_store view) = [::true]).
Proof.
 move=> Init phase previous sample states view Trace Live.
 have [r [w [rr [wr [response Front]]]]] := MemoryReportFlagBits.MemoryReportFlagBits.frontier
 choices init start xs Init _ _ _ _ view Trace.
 have [_ Read] := List.Forall_inv Front.
 have Tail := List.Forall_inv_tail Front.
 have [_ Write] := List.Forall_inv Tail.
 have Tail2 := List.Forall_inv_tail Tail.
 have [_ RReq] := List.Forall_inv Tail2.
 have [_ WReq] := List.Forall_inv (List.Forall_inv_tail Tail2).
 change (Store.acc 13%num (lane_store view) = [::r]) in Read.
 change (Store.acc 11%num (lane_store view) = [::w]) in Write.
 change (Store.acc 1835%num (lane_store view) = [::rr]) in RReq.
 change (Store.acc 1852%num (lane_store view) = [::wr]) in WReq.
 have Next := MemoryReportFlagStep.MemoryReportFlagStep.next_value view read r w rr wr response Front.
 rewrite Next in Live.
 change ([::if is_zero (Store.acc 2%num (lane_store view))
 then next_bit read r w rr wr response else false] = [::true]) in Live.
 case Reset:(is_zero (Store.acc 2%num (lane_store view))) in Live; last discriminate.
 injection Live as Chosen.
 have Quiet : rr = false -> wr = false -> H.quiet (lane_store view).
 { move=> NoRead NoWrite. unfold H.quiet. split; first exact Reset.
   split; [by rewrite RReq NoRead|by rewrite WReq NoWrite]. }
 have Cases := classification read r w rr wr response Chosen.
 destruct read.
 - change (rr = true \/ (rr = false /\ wr = false /\ r = true)) in Cases.
   destruct Cases as [Fresh|[NoRead [NoWrite Prior]]].
   + left. change (is_zero (Store.acc 2%num (lane_store view)) = true /\
     is_zero (Store.acc 1835%num (lane_store view)) = false).
     split; first exact Reset. by rewrite RReq Fresh.
   + right. split; first exact (Quiet NoRead NoWrite).
     change (Store.acc 13%num (lane_store view) = [::true]). by rewrite Read Prior.
 - change ((rr = false /\ wr = true) \/ (rr = false /\ wr = false /\ w = true)) in Cases.
   destruct Cases as [[NoRead Fresh]|[NoRead [NoWrite Prior]]].
   + left. change (is_zero (Store.acc 2%num (lane_store view)) = true /\
     (is_zero (Store.acc 1835%num (lane_store view)) = true /\
      is_zero (Store.acc 1852%num (lane_store view)) = false)).
     split; first exact Reset. split; [by rewrite RReq NoRead|by rewrite WReq Fresh].
   + right. split; first exact (Quiet NoRead NoWrite).
     change (Store.acc 11%num (lane_store view) = [::true]). by rewrite Write Prior.
Qed.
Print Assumptions capture_or_hold.
End MemoryReportSourceCases.
