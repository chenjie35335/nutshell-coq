From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IMPCExpectedCursorLedger RVCFamilyGuards.
Module IMCPCSuccessorReceipts.
Definition ordinary code := low 2 code == ones 2.
Definition instruction_increment code := if ordinary code then from_nat 3 4 else from_nat 3 2.
Theorem ordinary_increment code:
 low 2 code=ones 2 ->instruction_increment code=from_nat 3 4.
Proof. move=>Encoding. by rewrite /instruction_increment /ordinary Encoding eqxx. Qed.
Theorem compressed_increment code:
 low 2 code!=ones 2 ->instruction_increment code=from_nat 3 2.
Proof. move=>Encoding. by rewrite /instruction_increment /ordinary (negbTE Encoding). Qed.
Definition c_branch code := RVCFamilyGuards.RVCFamilyGuards.guard RVCFamilyGuards.RVCFamilyGuards.C_BEQZ code || RVCFamilyGuards.RVCFamilyGuards.guard RVCFamilyGuards.RVCFamilyGuards.C_BNEZ code.
Definition c_jump code := RVCFamilyGuards.RVCFamilyGuards.guard RVCFamilyGuards.RVCFamilyGuards.C_J code.
Definition c_register_jump code := RVCFamilyGuards.RVCFamilyGuards.guard RVCFamilyGuards.RVCFamilyGuards.C_JR code || RVCFamilyGuards.RVCFamilyGuards.guard RVCFamilyGuards.RVCFamilyGuards.C_JALR code.
Definition c_bru code := c_register_jump code || (c_branch code || c_jump code).
Definition clear_target_bit0 saved := false::behead(low 39 saved).
(* Saved branch targets are retirement metadata, including the resolved
   fall-through when a conditional branch is not taken. *)
Definition normalized_successor wbpc saved code :=
 if ordinary code then IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.normalized_successor wbpc saved code
 else if c_register_jump code then clear_target_bit0 saved
 else if c_branch code || c_jump code then low 39 saved
 else low 39(LoFirrtl.addB_ext(low 39 wbpc)(from_nat 3 2)).
Theorem ordinary_agreement wbpc saved code:
 low 2 code=ones 2 -> normalized_successor wbpc saved code=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.normalized_successor wbpc saved code.
Proof. move=>Encoding. by rewrite /normalized_successor /ordinary Encoding eqxx. Qed.
Theorem compressed_nonbru wbpc saved code:
 low 2 code!=ones 2 ->c_bru code=false ->
 normalized_successor wbpc saved code=low 39(LoFirrtl.addB_ext(low 39 wbpc)(from_nat 3 2)).
Proof.
 move=>Encoding. rewrite /c_bru. case JR:(c_register_jump code);first discriminate.
 case Branch:(c_branch code || c_jump code);first discriminate.
 move=>_. by rewrite /normalized_successor /ordinary (negbTE Encoding) JR Branch.
Qed.
Theorem compressed_register_jump wbpc saved code:
 low 2 code!=ones 2 ->c_register_jump code=true ->
 normalized_successor wbpc saved code=false::behead(low 39 saved).
Proof. move=>Encoding Jump. by rewrite /normalized_successor /ordinary (negbTE Encoding) Jump. Qed.
Theorem normalized_jr_bit0 wbpc saved code:
 low 2 code!=ones 2 ->c_register_jump code=true ->
 head true(normalized_successor wbpc saved code)=false.
Proof. move=>Encoding Jump. by rewrite(compressed_register_jump wbpc saved code Encoding Jump). Qed.
Theorem compressed_branch_or_jump wbpc saved code:
 low 2 code!=ones 2 ->c_register_jump code=false ->c_branch code || c_jump code=true ->
 normalized_successor wbpc saved code=low 39 saved.
Proof. move=>Encoding JR Jump. by rewrite /normalized_successor /ordinary (negbTE Encoding) JR Jump. Qed.
Definition actual_receipt choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(owner:nat):option IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.receipt:=
 match EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner with
 |None=>None
 |Some issue=>
 let code:=Store.acc 8378%num issue in
 let pc:=Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))in
 let target:=Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))in
 Some(IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.Retired owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)code pc target(normalized_successor pc target code))
 end.
Theorem actual_receipt_successor choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)owner receipt:
 actual_receipt choices current owner=Some receipt ->
 IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.retired_successor receipt=normalized_successor(IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.retired_pc receipt)(IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.retired_saved_target receipt)(IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.retired_code receipt).
Proof. rewrite /actual_receipt. case:(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner)=>[issue|];last discriminate. move=>Equal. by inversion Equal. Qed.
Theorem ordinary_receipt_agreement choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)owner issue:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue ->low 2(Store.acc 8378%num issue)=ones 2 ->
 actual_receipt choices current owner=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.actual_receipt choices current owner.
Proof. move=>Issue Encoding. by rewrite /actual_receipt /IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.actual_receipt Issue ordinary_agreement. Qed.
(* Pending adapter goal: prove this from synchronized execution and actual
   reference C selection. The definition supplies no assumption or proof. *)
Definition reference_successor_obligation choices(before after:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 forall owner receipt,IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.retire_owner choices before=Some owner ->actual_receipt choices before owner=Some receipt ->
 IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.reference_match choices after(IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.retired_successor receipt).
End IMCPCSuccessorReceipts.
