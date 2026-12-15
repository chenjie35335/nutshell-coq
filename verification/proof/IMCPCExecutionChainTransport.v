From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTFrontendPipelineHistory IBFWaitingFirstConsumer IMCPCActualCausalRoutes IMCPCActualPayloadTransport IMCPCConcreteCausalLedger IMCPCExecutionCoupledState IMCPCJointInvariantDraft IMCPCJointSchema IMCPCReceiptCausalProvenance.

Module IMCPCExecutionChainTransport.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

Definition origin(c:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell):DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c).
Lemma all_payload (PropOf:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell->Prop) left right:
 (forall a b,IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.same_payload a b ->PropOf a ->PropOf b) ->List.Forall2 IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.same_payload left right ->
 (forall c,List.In c left ->PropOf c) ->forall c,List.In c right ->PropOf c.
Proof.
 move=>Preserve Align. induction Align as[|a b xs ys Same Align IH];first by move=>_ c.
 move=>All c[At|Tail].
 - subst c. exact(Preserve a b Same(All a(or_introl Logic.eq_refl))).
 - exact(IH(fun c Member=>All c(or_intror Member))c Tail).
Qed.
Lemma origin_payload choices initial whole before after a b cause:
 IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.same_payload a b ->IMCPCJointSchema.IMCPCJointSchema.cell_origin(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole before)a cause ->IMCPCJointSchema.IMCPCJointSchema.cell_origin(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole after)b cause.
Proof.
 destruct a as[ai astage astore acauses],b as[bi bstage bstore bcauses].
 move=>Same. unfold IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.same_payload,IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.payload in Same. cbn in Same. injection Same as Id Store Causes. subst. exact(fun P=>P).
Qed.
Lemma causes_payload choices initial whole before after a b:
 IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.same_payload a b ->(forall cause,List.In cause(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes a) ->IMCPCJointSchema.IMCPCJointSchema.cell_origin(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole before)a cause) ->
 forall cause,List.In cause(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes b) ->IMCPCJointSchema.IMCPCJointSchema.cell_origin(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole after)b cause.
Proof.
 move=>Same Actual cause Member. have Causes:=congr1 snd Same. change(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes a=IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes b)in Causes.
 apply(origin_payload choices initial whole before after a b cause Same). apply Actual. by rewrite Causes.
Qed.
Theorem payload_chain choices initial whole current expected left right cursor debts:
 List.Forall2 IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.same_payload left right ->IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole current)expected left cursor debts ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole current)expected right cursor debts.
Proof.
 move=>Align. revert expected. induction Align as[|a b xs ys Same Align IH];first by [].
 destruct a as[ai astage astore acauses],b as[bi bstage bstore bcauses].
 unfold IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.same_payload,IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.payload in Same. cbn in Same. injection Same as Id Store Causes. subst.
 move=>expected[Head Tail]. split;first exact Head. exact(IH _ Tail).
Qed.
Theorem physical_quiet choices initial whole before after expected cells cursor debts:
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole before after ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole before)expected cells cursor debts ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole after)expected cells cursor debts.
Proof.
 move=>Quiet. elim:cells expected=>[|c rest IH]expected /=.
 - move=>[Equal|[[cause[Member[Bad Explains]]]|Blocked]].
   + left. exact Equal.
   + right;left. exists cause. split;first exact Member. split;first exact Bad.
     exact(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.pending_transport choices initial whole before after expected cursor cause Explains(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.waiting_safe choices initial whole before after Quiet)).
   + right;right. exact(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.blocked_transport choices initial whole before after expected cursor Blocked Quiet).
 - move=>[Head Tail]. split;first exact Head. exact(IH _ Tail).
Qed.
Theorem execution_quiet choices initial whole before after expected cells cursor debts:
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole before after ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole before)expected cells cursor debts ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.instance choices initial whole after)expected cells cursor debts.
Proof.
 move=>Quiet. elim:cells expected=>[|c rest IH]expected /=.
 - move=>[Equal|[[cause[Member[Bad Explains]]]|Blocked]].
   + left. exact Equal.
   + right;left. exists cause. split;first exact Member. split;first exact Bad.
     exact(IMCPCReceiptCausalProvenance.IMCPCReceiptCausalProvenance.pending_transport choices initial whole before after expected cursor cause Explains(IMCPCConcreteCausalLedger.IMCPCConcreteCausalLedger.waiting_safe choices initial whole before after Quiet)).
   + right;right. exact(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.blocked_transport choices initial whole before after expected cursor Blocked Quiet).
 - move=>[Head Tail]. split;first exact Head. exact(IH _ Tail).
Qed.
Theorem suffix_quiet choices initial whole before after cells cursor debts:
 IBFWaitingFirstConsumer.IBFWaitingFirstConsumer.quiet choices initial whole before after ->IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix choices initial whole before cells cursor debts ->
 IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix choices initial whole after cells cursor debts.
Proof. move=>Quiet. destruct cells as[|c rest];first by []. exact(physical_quiet choices initial whole before after _ rest cursor debts Quiet). Qed.
Theorem suffix_payload choices initial whole current left right cursor debts:
 List.Forall2 IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.same_payload left right ->IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix choices initial whole current left cursor debts ->
 IMCPCExecutionCoupledState.IMCPCExecutionCoupledState.physical_suffix choices initial whole current right cursor debts.
Proof.
 move=>Align. destruct Align as[|a b xs ys Same Align];first by [].
 destruct a as[ai astage astore acauses],b as[bi bstage bstore bcauses].
 unfold IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.same_payload,IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.payload in Same. cbn in Same. injection Same as Id Store Causes. subst.
 exact(IMCPCActualPayloadTransport.IMCPCActualPayloadTransport.pc_chain choices initial whole current _ xs ys cursor debts Align).
Qed.
End IMCPCExecutionChainTransport.
