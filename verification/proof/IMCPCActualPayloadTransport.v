From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTFrontendPipelineHistory IMCPCActualCausalRoutes IMCPCActualSuccessorLedger IMCPCJointInvariantDraft IMCPCJointSchema.

Module IMCPCActualPayloadTransport.
Import IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.

Definition origin(c:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell):DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.origin:=Some(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c).
Definition payload(c:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell):= (IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_store c,IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c).
Definition same_payload(a b:IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell):Prop:=payload a=payload b.
Lemma from_origins index left right:
 map origin left=map origin right ->
 (forall c,List.In c left ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c=index(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c)) ->
 (forall c,List.In c right ->IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.cell_causes c=index(IMCPCJointInvariantDraft.IMCPCJointInvariantDraft.capture_id c)) ->
 List.Forall2 same_payload left right.
Proof.
 elim:left right=>[|a rest IH][|b tail] /=;try discriminate.
 - move=>_ _ _. constructor.
 - move=>Equal LabelsLeft LabelsRight.
   have Head:=congr1 (fun xs=>hd None xs)Equal.
   have Tail:=congr1 (fun xs=>behead xs)Equal.
   cbn in Head,Tail. unfold origin in Head. injection Head as Id Store.
   constructor.
   + unfold same_payload,payload. rewrite Id Store(LabelsLeft a(or_introl Logic.eq_refl))(LabelsRight b(or_introl Logic.eq_refl))Id. reflexivity.
   + apply IH;first exact Tail.
     * move=>c Member. exact(LabelsLeft c(or_intror Member)).
     * move=>c Member. exact(LabelsRight c(or_intror Member)).
Qed.
Lemma pending_transport choices initial whole current a b cursor debts:
 same_payload a b ->IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.pending choices initial whole current a cursor debts ->IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.pending choices initial whole current b cursor debts.
Proof.
 destruct a as[ai astage astore acauses],b as[bi bstage bstore bcauses].
 move=>Same. unfold same_payload,payload in Same. cbn in Same. injection Same as Id Store Causes. subst. exact(fun P=>P).
Qed.
Lemma adjacent_transport choices initial whole a b c d:
 same_payload a b ->same_payload c d ->IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.adjacent choices initial whole a c ->IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.adjacent choices initial whole b d.
Proof.
 destruct a as[ai astage astore acauses],b as[bi bstage bstore bcauses],c as[ci cstage cstore ccauses],d as[di dstage dstore dcauses].
 move=>Same Next. unfold same_payload,payload in Same,Next. cbn in Same,Next.
 injection Same as Id Store Causes. injection Next as Id1 Store1 Causes1. subst. exact(fun P=>P).
Qed.
Theorem successor_chain choices initial whole current left right cursor debts:
 List.Forall2 same_payload left right ->IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial whole current left cursor debts ->IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain choices initial whole current right cursor debts.
Proof.
 move=>Align. induction Align as[|a b xs ys Same Align IH];first by [].
 destruct Align as[|c d xs ys Next Rest].
 - exact(pending_transport choices initial whole current a b cursor debts Same).
 - cbn[IMCPCActualSuccessorLedger.IMCPCActualSuccessorLedger.chain]. move=>[Head Tail]. split;last exact(IH Tail).
   exact(adjacent_transport choices initial whole a b c d Same Next Head).
Qed.
Theorem pc_chain choices initial whole current expected left right cursor debts:
 List.Forall2 same_payload left right ->IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole current)expected left cursor debts ->
 IMCPCJointSchema.IMCPCJointSchema.cells_from(IMCPCActualCausalRoutes.IMCPCActualCausalRoutes.instance choices initial whole current)expected right cursor debts.
Proof.
 move=>Align. revert expected. induction Align as[|a b xs ys Same Align IH];first by [].
 destruct a as[ai astage astore acauses],b as[bi bstage bstore bcauses].
 unfold same_payload,payload in Same. cbn in Same. injection Same as Id Store Causes. subst.
 move=>expected[Head Tail]. split;first exact Head. exact(IH _ Tail).
Qed.
End IMCPCActualPayloadTransport.
