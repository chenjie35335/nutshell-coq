From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCExecutionRetirementFrontier IMCPCExecutionNormalTransition.
Module IMCPCExecutionSuccessorFrontier.
Definition redirect_origin choices initial whole receipt(first:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):Prop:=
 exists retired records owner,
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole retired records /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole retired first /\
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices first))1[::lo_module_0]0%num[::](EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices retired)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices first)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices first) /\
 IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retire_owner choices retired=Some owner /\IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.actual_receipt choices retired owner=Some receipt /\
 Store.acc 46584%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices retired)=[::true] /\
 low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt)=low 39(Store.acc 46586%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices retired)).
Definition redirected choices initial whole current receipt(cells:seq IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell)cursor:Prop:=
 exists first,redirect_origin choices initial whole receipt first /\
 match cells with
 |[::]=>IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole first current /\low 39 cursor=low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt)
 |child::_=>exists captured records,
   IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole first captured /\LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole captured records /\
   IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices captured) /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id child= EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices captured /\
   IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store child=IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices captured /\IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc child=low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt)
 end.
Definition frontier choices initial whole current receipt cells cursor debts:Prop:=
 IMCPCExecutionRetirementFrontier.IMCPCExecutionRetirementFrontier.normal choices initial whole current receipt cells cursor debts \/redirected choices initial whole current receipt cells cursor.
Definition entry choices initial whole current expected last(cells:seq IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell)cursor debts:Prop:=
 match last with
 |None=>match cells with[::]=>low 39 cursor=low 39 expected|child::_=>IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_pc child=low 39 expected end
 |Some receipt=>low 39 expected=low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_successor receipt) /\frontier choices initial whole current receipt cells cursor debts
 end.
Definition carries choices initial whole current(state:IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.coupled choices initial whole current):Prop:=
 let joint:=IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.joint _ _ _ _ state in
 entry choices initial whole current(IMCPCJointSchema.IMCPCJointSchema.expected _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.last_retired _ _ _ _ _ joint)(IMCPCJointSchema.IMCPCJointSchema.cells _ _ _ _ _ joint)(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.next_cf_pc(IMCPCJointSchema.IMCPCJointSchema.cursor _ _ _ _ _ joint))
 (IMCPCGeneratedCausalLedger.IMCPCGeneratedCausalLedger.pending_causes(IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.ledger _ _ _ _ state)).
Lemma redirect_birth choices initial whole first receipt cursor:
 redirect_origin choices initial whole receipt first ->low 39 cursor=low 39(IMCPCExpectedCursorLedger.IMCPCExpectedCursorLedger.retired_saved_target receipt) ->
 redirected choices initial whole first receipt[::]cursor.
Proof. move=>Origin PC. exists first. exact(conj Origin(conj(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_here _ _ _ _)PC)). Qed.
Lemma redirected_quiet choices initial whole before after receipt cells cursor:
 redirected choices initial whole before receipt cells cursor ->IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole before after ->
 redirected choices initial whole after receipt cells cursor.
Proof.
 move=>[first[Origin Path]]Safe. exists first. split;first exact Origin.
 destruct cells as[|child tail];last exact Path.
 have[Span PC]:=Path. exact(conj(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_trans _ _ _ _ _ _ Span Safe)PC).
Qed.
Lemma redirected_capture choices initial whole before after records receipt cells cursor debts newcursor:
 redirected choices initial whole before receipt cells cursor ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->low 39(Store.acc 51299%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=low 39 cursor ->
 redirected choices initial whole after receipt(cells++[::IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered debts])newcursor.
Proof.
 move=>[first[Origin Path]]Run Capture PC. exists first. split;first exact Origin.
 destruct cells as[|child tail];last exact Path.
 have[Span Target]:=Path. exists before,records.
 exact(conj Span(conj Run(conj Capture(conj Logic.eq_refl(conj Logic.eq_refl(Logic.eq_trans PC Target)))))).
Qed.
Lemma redirected_payload choices initial whole current receipt left right cursor:
 List.Forall2 IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.same_payload left right ->redirected choices initial whole current receipt left cursor ->
 redirected choices initial whole current receipt right cursor.
Proof.
 move=>Align[first[Origin Path]]. exists first. split;first exact Origin.
 destruct Align as[|a b xs ys Same Align];first exact Path.
 destruct a as[ai astore astage acauses],b as[bi bstore bstage bcauses].
 unfold IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.same_payload,IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.payload in Same. cbn in Same. injection Same as Id Store Causes. subst. exact Path.
Qed.
Lemma quiet choices initial whole before after receipt cells cursor debts:
 frontier choices initial whole before receipt cells cursor debts ->IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole before after ->
 frontier choices initial whole after receipt cells cursor debts.
Proof. move=>[Normal|Redirect]Safe;[left;exact(IMCPCExecutionRetirementFrontier.IMCPCExecutionRetirementFrontier.quiet _ _ _ _ _ _ _ _ _ Normal Safe)|right;exact(redirected_quiet _ _ _ _ _ _ _ _ Redirect Safe)]. Qed.
Lemma capture choices initial whole before after records receipt cells cursor debts newcursor newdebts:
 frontier choices initial whole before receipt cells cursor debts ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->low 39(Store.acc 51299%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=low 39 cursor ->
 frontier choices initial whole after receipt(cells++[::IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered debts])newcursor newdebts.
Proof.
 move=>[Normal|Redirect]Run Capture PC.
 - left. exact(IMCPCExecutionRetirementFrontier.IMCPCExecutionRetirementFrontier.capture _ _ _ _ _ _ _ _ _ _ _ _ Normal Run Capture PC).
 - right. exact(redirected_capture _ _ _ _ _ _ _ _ _ _ _ Redirect Run Capture PC).
Qed.
Lemma payload choices initial whole current receipt left right cursor debts:
 List.Forall2 IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.same_payload left right ->frontier choices initial whole current receipt left cursor debts ->
 frontier choices initial whole current receipt right cursor debts.
Proof. move=>Align[Normal|Redirect];[left;exact(IMCPCExecutionRetirementFrontier.IMCPCExecutionRetirementFrontier.payload _ _ _ _ _ _ _ _ _ Align Normal)|right;exact(redirected_payload _ _ _ _ _ _ _ _ Align Redirect)]. Qed.
Lemma entry_quiet choices initial whole before after expected last cells cursor debts:
 entry choices initial whole before expected last cells cursor debts ->IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.safe_span choices initial whole before after ->
 entry choices initial whole after expected last cells cursor debts.
Proof.
 destruct last as[receipt|];last exact(fun H _=>H).
 move=>[PC Path]Safe. exact(conj PC(quiet _ _ _ _ _ _ _ _ _ Path Safe)).
Qed.
Lemma entry_capture choices initial whole before after records expected last cells cursor debts newcursor newdebts:
 entry choices initial whole before expected last cells cursor debts ->LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 IMCFCaptureControlFacts.IMCFCaptureControlFacts.capturing(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before) ->low 39(Store.acc 51299%num(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before))=low 39 cursor ->
 entry choices initial whole after expected last(cells++[::IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.CFCell(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices before)(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.point_store choices before)IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.Buffered debts])newcursor newdebts.
Proof.
 destruct last as[receipt|].
 - move=>[PC Path]Run Capture ActualPC. exact(conj PC(capture _ _ _ _ _ _ _ _ _ _ _ _ Path Run Capture ActualPC)).
 - destruct cells as[|child tail];last exact(fun H _ _ _=>H).
   move=>PC Run Capture ActualPC. exact(Logic.eq_trans ActualPC PC).
Qed.
Lemma entry_payload choices initial whole current expected last left right cursor debts:
 List.Forall2 IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.same_payload left right ->entry choices initial whole current expected last left cursor debts ->
 entry choices initial whole current expected last right cursor debts.
Proof.
 move=>Align. destruct last as[receipt|].
 - move=>[PC Path]. exact(conj PC(payload _ _ _ _ _ _ _ _ _ Align Path)).
 - destruct Align as[|a b xs ys Same Align];first exact(fun H=>H).
   destruct a as[ai astore astage acauses],b as[bi bstore bstage bcauses].
   unfold IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.same_payload,IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.payload in Same. cbn in Same. injection Same as Id Store Causes. subst. exact(fun H=>H).
Qed.
End IMCPCExecutionSuccessorFrontier.
