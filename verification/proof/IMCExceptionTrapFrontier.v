From NutProof Require IMCExceptionRouting.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCNormalSuccessorFrontier IMCPCExecutionCoupledState.
From NutProof Require IMCExceptionJointTrapStep.
Module IMCExceptionTrapFrontier.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.
Import IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCPCNormalSuccessorFrontier.IMCPCNormalSuccessorFrontier.

(* The raw receipt comes from the hardware. Only its architectural
   successor is projected. Retain a concrete WB event witness and the
   normal redirect path, including the original capture after the flush. *)
Definition fired choices initial whole (r:receipt) : Prop :=
 exists before records owner,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records /\
 wb_event before=true /\ retire_owner choices before=Some owner /\
 actual_receipt choices before owner=Some r /\
 Store.acc 46584%num (wires before)=[::true].

Definition projected choices initial whole current expected last cells cursor : Prop :=
 exists raw, last=Some (trap_receipt raw) /\
 low 39 expected=low 39 (retired_saved_target raw) /\
 fired choices initial whole raw /\ redirected choices initial whole current raw cells cursor.

(* Store the ordinary redirect calculation where the WB event bit and
   the EX owner are still available. A later observed capture supplies
   evenness. Dormant odd targets need no representation restriction. *)
Definition ordinary_front choices initial whole current expected last cells cursor debts : Prop :=
 match last with
 | None=>entry choices initial whole current expected None cells cursor debts
 | Some r=>low 39 expected=low 39 (retired_successor r) /\
   (IMCExceptionRouting.IMCExceptionRouting.certified choices initial whole current r cells cursor debts \/
    (redirected choices initial whole current r cells cursor /\
     (lsb (low 39 (retired_saved_target r))=false ->
      retired_successor r=low 39 (retired_saved_target r))))
 end.

Definition carries_front choices initial whole current expected last cells cursor debts : Prop :=
 ordinary_front choices initial whole current expected last cells cursor debts \/
 projected choices initial whole current expected last cells cursor.

Lemma projected_birth choices initial whole before after records owner raw :
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle (cycle choices after))
  1 [::lo_module_0] 0%num [::] (states choices before) (inputs choices after) false=Some (states choices after) ->
 wb_event before=true -> retire_owner choices before=Some owner ->
 actual_receipt choices before owner=Some raw -> Store.acc 46584%num (wires before)=[::true] ->
 projected choices initial whole after (low 39 (Store.acc 46586%num (wires before)))
  (Some (trap_receipt raw)) [::] (low 39 (Store.acc 46586%num (wires before))).
Proof.
 move=>Run Link Eval Fired Retire Receipt Redirect.
 have [issue [_ [_ [_ [_ [_ Target]]]]]]:=receipt_from_owner choices before owner raw Receipt.
 have PC:low 39 (low 39 (Store.acc 46586%num (wires before)))=low 39 (retired_saved_target raw)
    by rewrite (low_low _ (leqnn 39)) Target.
 exists raw. split;first reflexivity. split;first exact PC. split.
 - exists before,records,owner. exact(conj Run (conj Fired (conj Retire (conj Receipt Redirect)))).
 - apply redirect_birth;last exact PC.
   exists before,records,owner.
   exact(conj Run (conj Link (conj Eval (conj Retire (conj Receipt (conj Redirect (f_equal (low 39) Target))))))).
Qed.

Theorem exact_head choices initial whole current expected last cells cursor :
 projected choices initial whole current expected last cells cursor ->
 match cells with
 | [::]=>low 39 cursor=low 39 expected
 | child::_=>cell_pc child=low 39 expected
 end.
Proof.
 move=>[raw [_ [PC [_ [first [_ Path]]]]]].
 rewrite PC. destruct cells as [|c cs];first exact(proj2 Path).
 have [captured [records [_ [_ [_ [_ [_ Head]]]]]]]:=Path. exact Head.
Qed.

Lemma quiet_span choices initial whole before after expected last cells cursor debts :
 carries_front choices initial whole before expected last cells cursor debts ->
 safe_span choices initial whole before after ->
 carries_front choices initial whole after expected last cells cursor debts.
Proof.
 move=>[Normal|[raw [Last [PC [Fired Path]]]]] Safe.
 - left. destruct last as [r|];last exact(entry_quiet _ _ _ _ _ _ _ _ _ _ Normal Safe).
   have [Same Cases]:=Normal. split;first exact Same. destruct Cases as [Path|[Path Even]].
   + left. exact(IMCExceptionRouting.IMCExceptionRouting.quiet_certified _ _ _ _ _ _ _ _ _ Path Safe).
   + right. exact(conj (redirected_quiet _ _ _ _ _ _ _ _ Path Safe) Even).
 - right. exists raw. exact(conj Last (conj PC (conj Fired (redirected_quiet _ _ _ _ _ _ _ _ Path Safe)))).
Qed.

Lemma new_capture choices initial whole before after records expected last cells cursor debts newcursor newdebts :
 carries_front choices initial whole before expected last cells cursor debts ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing (point_store choices before) ->
 low 39 (Store.acc 51299%num (point_store choices before))=low 39 cursor ->
 carries_front choices initial whole after expected last
   (cells++[::CFCell (cycle choices before) (point_store choices before) Buffered debts]) newcursor newdebts.
Proof.
 move=>[Normal|[raw [Last [PC [Fired Path]]]]] Run Capture Source.
 - left. destruct last as [r|];last exact(entry_capture _ _ _ _ _ _ _ _ _ _ _ _ _ Normal Run Capture Source).
   have [Same Cases]:=Normal. split;first exact Same. destruct Cases as [Path|[Path Even]].
   + left. exact(IMCExceptionRouting.IMCExceptionRouting.capture_certified _ _ _ _ _ _ _ _ _ _ _ _ Path Run Capture Source).
   + right. exact(conj (redirected_capture _ _ _ _ _ _ _ _ _ _ _ Path Run Capture Source) Even).
 - right. exists raw. exact(conj Last (conj PC (conj Fired
     (redirected_capture _ _ _ _ _ _ _ _ _ _ _ Path Run Capture Source)))).
Qed.

Lemma same_payload choices initial whole current expected last lefts rights cursor debts :
 List.Forall2 IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.same_payload lefts rights ->
 carries_front choices initial whole current expected last lefts cursor debts ->
 carries_front choices initial whole current expected last rights cursor debts.
Proof.
 move=>Align [Normal|[raw [Last [PC [Fired Path]]]]].
 - left. destruct last as [r|];last exact(entry_payload _ _ _ _ _ _ _ _ _ _ Align Normal).
   have [Same Cases]:=Normal. split;first exact Same. destruct Cases as [Path|[Path Even]].
   + left. exact(IMCExceptionRouting.IMCExceptionRouting.payload_certified _ _ _ _ _ _ _ _ _ Align Path).
   + right. exact(conj (redirected_payload _ _ _ _ _ _ _ _ Align Path) Even).
 - right. exists raw. exact(conj Last (conj PC (conj Fired (redirected_payload _ _ _ _ _ _ _ _ Align Path)))).
Qed.
Print Assumptions projected_birth.
Print Assumptions exact_head.
Print Assumptions quiet_span.
Print Assumptions new_capture.
Print Assumptions same_payload.
End IMCExceptionTrapFrontier.
