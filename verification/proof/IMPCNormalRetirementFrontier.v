From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMPCExecutionCoupledState IMPCExecutionRetirementHead IMPCActualPayloadTransport IMPCExecutionRetirementFrontier.
Module IMPCNormalRetirementFrontier.
Module J:=IMPCJointInvariantDraft.IMPCJointInvariantDraft.
Module K:=IMPCJointSchema.IMPCJointSchema.
Module E:=IMPCExpectedCursorLedger.IMPCExpectedCursorLedger.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module G:=FrontendDecoderOwnerLedger.FrontendDecoderOwnerLedger.
Module Debt:=IMPCConcreteCausalLedger.IMPCConcreteCausalLedger.
Module F:=IMCFCaptureControlFacts.IMCFCaptureControlFacts.
(* The retired receipt is tied to its actual owner and that owner's capture
   in one execution. It is never chosen from an arbitrary physical route. *)
Definition receipt_origin choices initial whole(receipt:E.receipt)(parent:J.cell):Prop:=
 exists retired records entry last origins items sources owners owner,
 S.execution choices initial whole retired records /\
 G.flow choices initial whole retired entry last origins items sources owners /\
 E.retire_owner choices retired=Some owner /\is_zero(Store.acc 46584%num(Debt.point_store choices retired))=true /\E.actual_receipt choices retired owner=Some receipt /\
 owners owner=Some(J.capture_id parent,J.capture_store parent).
Definition normal choices initial whole current receipt cells cursor debts:Prop:=
 exists parent,receipt_origin choices initial whole receipt parent /\
 match cells with
 |[::]=>IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.pending choices initial whole current parent cursor debts
 |child::_=>IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.adjacent choices initial whole parent child
 end.
Theorem actual_birth choices inputs initial before records
 (old:IMPCExecutionCoupledState.IMPCExecutionCoupledState.coupled choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before)owner:
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before records ->
 E.retire_owner choices before=Some owner ->
 is_zero(Store.acc 46584%num(Debt.point_store choices before))=true ->
 exists receipt,E.actual_receipt choices before owner=Some receipt /\
 normal choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)before receipt
 (drop 1(K.cells _ _ _ _ _(IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ old)))
 (J.next_cf_pc(K.cursor _ _ _ _ _(IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ old)))
 (IMPCGeneratedCausalLedger.IMPCGeneratedCausalLedger.pending_causes(IMPCExecutionCoupledState.IMPCExecutionCoupledState.ledger _ _ _ _ old)).
Proof.
 move=>Run Retire NoRedirect.
 pose joint:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.joint _ _ _ _ old.
 have[parent[rest[receipt[Shape[Stage[Receipt[Source PC]]]]]]]:=IMPCExecutionRetirementHead.IMPCExecutionRetirementHead.actual_head choices inputs initial before records old owner Run Retire.
 exists receipt. split;first exact Receipt.
 exists parent. split.
 - exists before,records,(K.front_entry _ _ _ _ _ joint),(K.front_last _ _ _ _ _ joint),(K.front_origins _ _ _ _ _ joint),(K.front_items _ _ _ _ _ joint),(K.front_sources _ _ _ _ _ joint),(K.owners _ _ _ _ _ joint),owner.
   exact(conj Run(conj(K.frontend_history _ _ _ _ _ joint)(conj Retire(conj NoRedirect(conj Receipt Source))))).
 - have Ledger:=IMPCExecutionCoupledState.IMPCExecutionCoupledState.successors _ _ _ _ old.
   rewrite Shape /= drop0. rewrite Shape in Ledger.
   destruct rest as[|child tail];[exact Ledger|exact(proj1 Ledger)].
Qed.
Lemma quiet choices initial whole before after receipt cells cursor debts:
 normal choices initial whole before receipt cells cursor debts ->Debt.safe_span choices initial whole before after ->
 normal choices initial whole after receipt cells cursor debts.
Proof.
 move=>[parent[Origin Path]]Safe. exists parent. split;first exact Origin.
 destruct cells as[|child tail];last exact Path.
 exact(IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.pending_transport _ _ _ _ _ _ _ _ Path Safe).
Qed.
Lemma capture choices initial whole before after records receipt cells cursor debts newcursor newdebts:
 normal choices initial whole before receipt cells cursor debts ->S.execution choices initial whole before records ->
 F.capturing(Debt.point_store choices before) ->low 39(Store.acc 51299%num(Debt.point_store choices before))=low 39 cursor ->
 normal choices initial whole after receipt(cells++[::J.CFCell(P.cycle choices before)(Debt.point_store choices before)J.Buffered debts])newcursor newdebts.
Proof.
 move=>[parent[Origin Path]]Run Capture PC. exists parent. split;first exact Origin.
 destruct cells as[|child tail];last exact Path.
 exact(IMPCActualSuccessorLedger.IMPCActualSuccessorLedger.capture_transfer _ _ _ _ _ _ _ _ J.Buffered Path Run Capture PC).
Qed.
Lemma payload choices initial whole current receipt left right cursor debts:
 List.Forall2 IMPCActualPayloadTransport.IMPCActualPayloadTransport.same_payload left right ->
 normal choices initial whole current receipt left cursor debts ->normal choices initial whole current receipt right cursor debts.
Proof.
 move=>Align[parent[Origin Path]]. exists parent. split;first exact Origin.
 destruct Align as[|a b xs ys Same Align];first exact Path.
 exact(IMPCActualPayloadTransport.IMPCActualPayloadTransport.adjacent_transport _ _ _ parent parent a b Logic.eq_refl Same Path).
Qed.
Lemma normal_forget choices initial whole current receipt cells cursor debts:
 normal choices initial whole current receipt cells cursor debts ->
 IMPCExecutionRetirementFrontier.IMPCExecutionRetirementFrontier.normal choices initial whole current receipt cells cursor debts.
Proof.
 move=>[parent[Origin Path]]. exists parent. split;last exact Path.
 move:Origin=>[retired[records[entry[last[origins[items[sources[owners[owner[Run[Flow[Retire[NoRedirect[Receipt Source]]]]]]]]]]]]]].
 exists retired,records,entry,last,origins,items,sources,owners,owner.
 exact(conj Run(conj Flow(conj Retire(conj Receipt Source)))).
Qed.
Print Assumptions actual_birth.
End IMPCNormalRetirementFrontier.
