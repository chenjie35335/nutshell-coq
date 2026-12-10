From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExpectedCursorActualStep IMPCReceiptCheckerFields FetchRedirectLiveWBOwner PipelineResetCoherence.
Module IMRedirectActualReceipt.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module F:=LoFormalExpr.LoFormalExpr.
Module Prefix:=LoRunPrefixSamples.LoRunPrefixSamples.
Module O:=IMNoExceptionSelectedArithmeticWB.IMNoExceptionSelectedArithmeticWB.
Module Fields:=IMPCReceiptCheckerFields.IMPCReceiptCheckerFields.
(* This is the same current WB and recorded issue store, not an independently
   chosen receipt. Raw target remains raw, including its low bit. *)
Theorem actual_receipt choices inputs initial before records:
 S.execution choices initial(Prefix.samples inputs)before records ->
 is_zero(Store.acc 1297%num(A.lane_store(P.actual choices before)))=true ->
 Store.acc 46584%num(A.lane_store(P.actual choices before))=[::true] ->
 exists owner receipt,
 E.retire_owner choices before=Some owner /\
 E.actual_receipt choices before owner=Some receipt /\
 E.retired_owner receipt=owner /\E.retired_cycle receipt= P.cycle choices before /\
 E.retired_saved_target receipt=Store.acc 46586%num(A.lane_store(P.actual choices before)) /\
 (E.is_jalr(E.retired_code receipt)=true ->
 E.retired_successor receipt=false::behead(low 39(Store.acc 46586%num(A.lane_store(P.actual choices before))))) /\
 (E.is_jalr(E.retired_code receipt)=false ->
 E.is_branch(E.retired_code receipt)||E.is_jal(E.retired_code receipt)=true ->
 E.retired_successor receipt=low 39(Store.acc 46586%num(A.lane_store(P.actual choices before)))).
Proof.
 move=>Past Clear Redirect.
 have Origin:=@O.actual_origin choices inputs initial before records Past.
 have Tokens:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)(P.stores choices before)Origin.
 have[_[Valid _]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices(P.cycle choices before)(P.states choices before)(P.tokens choices before)Tokens _ (V.view_root(P.actual choices before)).
 have Active:=FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.actual_redirect_valid(P.actual choices before)Redirect.
 have[owner WB]:exists owner,T.wb_token(P.tokens choices before)=Some owner.
 { case Slot:(T.wb_token(P.tokens choices before))=>[owner|];first by exists owner.
   rewrite Slot Active in Valid. discriminate Valid. }
 have WBReset:is_zero(Store.acc 7922%num(A.lane_store(P.actual choices before)))=true.
 { have[_ Same]:=@PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices(F.Cycle(P.cycle choices before))(P.previous choices before)(P.inputs choices before)(P.states choices before)(P.actual choices before).
   by rewrite Same. }
 have Retire:E.retire_owner choices before=Some owner by rewrite/E.retire_owner WBReset.
 have[receipt Receipt]:=IMPCExpectedCursorActualStep.IMPCExpectedCursorActualStep.actual_receipt_present choices inputs initial before records owner Past Retire.
 have[issue[At[Owner[Cycle[Code[PC Target]]]]]]:=E.receipt_from_owner choices before owner receipt Receipt.
 exists owner,receipt. split;first exact Retire. split;first exact Receipt.
 split;first exact Owner. split;first exact Cycle. split;first exact Target. split.
 - move=>Kind. by rewrite(Fields.successor_formula choices before owner receipt Receipt)/E.normalized_successor Kind Target.
 - move=>NotJALR Kind. by rewrite(Fields.successor_formula choices before owner receipt Receipt)/E.normalized_successor NotJALR Kind Target.
Qed.
End IMRedirectActualReceipt.
