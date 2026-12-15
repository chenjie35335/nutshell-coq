From Coq Require Import List ZArith Sorting.Sorted.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMCPCJointInvariantDraft DUTFrontendPipelineHistory.
Module IMCPCPayloadEquality.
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
End IMCPCPayloadEquality.
