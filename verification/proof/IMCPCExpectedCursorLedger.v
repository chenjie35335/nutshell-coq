From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCSuccessorReceipts EXMemoryReportExecutionAncestor LoadSynchronizedReceiptExecution EXWBCheckerTokenStep ActualRegisterLane ActualFlatEdgeView.
Module IMCPCExpectedCursorLedger.
Definition reset_pc:bits:=zext 7(zeros 31++[::true]).
Definition opcode:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.opcode.
Definition is_branch code:=if IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary code then IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_branch code else IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_branch code.
Definition is_jal code:=if IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary code then IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jal code else IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_jump code.
Definition is_jalr code:=if IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary code then IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.is_jalr code else IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.c_register_jump code.
Definition is_bru code:=is_branch code||is_jal code||is_jalr code.
Definition normalized_successor:=IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.normalized_successor.
Definition receipt:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.receipt.
Definition Retired:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.Retired.
Definition retired_owner:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.retired_owner.
Definition retired_cycle:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.retired_cycle.
Definition retired_code:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.retired_code.
Definition retired_pc:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.retired_pc.
Definition retired_saved_target:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.retired_saved_target.
Definition retired_successor:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.retired_successor.
Definition retire_owner choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):option nat:=
 if is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))
 then EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)else None.
Definition actual_receipt choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(owner:nat):option receipt:=
 match EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner with
 |None=>None
 |Some issue=>
 let code:=Store.acc 8378%num issue in
 let pc:=Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))in
 let target:=Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))in
 Some(Retired owner(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)code pc target(normalized_successor pc target code))
 end.
Definition initial_shadow(store:Store.t):bits*option receipt:=
 (if is_zero(Store.acc 1297%num store)then zeros 39 else reset_pc,None).
Definition advance choices(before after:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(expected:bits)(last:option receipt):bits*option receipt:=
 if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))then
 match retire_owner choices before with
 |None=>(expected,last)
 |Some owner=>match actual_receipt choices before owner with
   |None=>(expected,last)
   |Some r=>(retired_successor r,Some r)
   end
 end else(reset_pc,None).
Definition reference_match choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)(expected:bits):Prop:=
 low 39 expected=low 39(Store.acc 9699%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))).
(* The actual replay includes a persistent expected cursor even when the WB
   slot is empty. It neither reads reference outputs nor assumes a reset. *)
Inductive replay choices initial whole:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices->bits->option receipt->Prop:=
| first:forall reset_inputs inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle 0)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle 0)1[::lo_module_0]0%num[::]initial inputs false=Some states ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)[::] ->
 replay choices initial whole(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None)
 (initial_shadow(ActualRegisterLane.ActualRegisterLane.lane_store view)).1(initial_shadow(ActualRegisterLane.ActualRegisterLane.lane_store view)).2
| next:forall before after expected last records,
 replay choices initial whole before expected last ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 replay choices initial whole after(advance choices before after expected last).1(advance choices before after expected last).2.
Theorem actual_prefix choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->exists expected last,replay choices initial whole current expected last.
Proof.
 move=>Execution. induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - eexists;eexists. apply(first choices initial whole reset_inputs inputs states view Init Eval).
   exact(LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first choices initial whole reset_inputs inputs states view Init Eval Prefix Trace0).
 - have[expected[last Replay]]:=IH. eexists;eexists.
   exact(next choices initial whole before after expected last records Replay Past Link Eval).
Qed.
Lemma reset_override choices(before after:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)expected last:
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->advance choices before after expected last=(reset_pc,None).
Proof. move=>Reset. by rewrite/advance Reset. Qed.
Lemma bubble_hold choices(before after:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)expected last:
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->retire_owner choices before=None ->
 advance choices before after expected last=(expected,last).
Proof. move=>Reset Bubble. by rewrite/advance Reset Bubble. Qed.
Lemma receipt_from_owner choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)owner r:
 actual_receipt choices current owner=Some r ->
 exists issue,EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue /\retired_owner r=owner /\
 retired_cycle r= EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current /\retired_code r=Store.acc 8378%num issue /\
 retired_pc r=Store.acc 7919%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) /\
 retired_saved_target r=Store.acc 46586%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Proof.
 rewrite/actual_receipt. case At:(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner)=>[issue|];last discriminate.
 move=>AtReceipt. inversion AtReceipt;subst r. exists issue. repeat split;try reflexivity.
Qed.
(* These are semantic proof goals, not new assumptions in the IMC scope.
   Same-owner source lookup, valid/reset transport and indexed RF reads are
   supplied by the synchronized run components in each concrete branch. *)
Definition reset_obligation choices(before after:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)expected last:Prop:=
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=false ->
 reference_match choices after(advance choices before after expected last).1.
Definition bubble_obligation choices(before after:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)expected last:Prop:=
 reference_match choices before expected ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->retire_owner choices before=None ->
 reference_match choices after(advance choices before after expected last).1.
Definition opcode_obligation choices(before after:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)expected last(classifier:bits->bool):Prop:=
 reference_match choices before expected ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))=true ->
 forall owner r,retire_owner choices before=Some owner ->actual_receipt choices before owner=Some r ->
 classifier(retired_code r)=true ->low 39(retired_pc r)=low 39 expected ->
 reference_match choices after(advance choices before after expected last).1.
Definition nonbru_obligation choices(before after:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)expected last:=
 opcode_obligation choices before after expected last(fun code=> ~~is_bru code).
Definition branch_obligation choices(before after:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)expected last:=
 opcode_obligation choices before after expected last is_branch.
Definition jal_obligation choices(before after:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)expected last:=
 opcode_obligation choices before after expected last is_jal.
Definition jalr_obligation choices(before after:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)expected last:=
 opcode_obligation choices before after expected last is_jalr.
Theorem ordinary_successor_agreement pc saved code:
 low 2 code=ones 2 ->normalized_successor pc saved code=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.normalized_successor pc saved code.
Proof. exact(IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary_agreement pc saved code). Qed.
Theorem ordinary_receipt_agreement choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices)owner issue:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue ->low 2(Store.acc 8378%num issue)=ones 2 ->
 actual_receipt choices current owner=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.actual_receipt choices current owner.
Proof. exact(IMCPCSuccessorReceipts.IMCPCSuccessorReceipts.ordinary_receipt_agreement choices current owner issue). Qed.
End IMCPCExpectedCursorLedger.
