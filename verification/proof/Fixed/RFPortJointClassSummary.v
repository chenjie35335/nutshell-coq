From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import CheckerRows.
Import CheckerRows.CheckerRows.
From NutFixed Require Import CSRPortPriority CSRPortDecoderTable RFPortJointRemainder
 RFPortJointMoveCase RFPortJointJumpRole RFPortJointGateReject RFPortJointJumpDenied.
Module RFJointClassSummary.
Import RFJointRemainder RFJointJumpRole RFJointMoveCase.
Definition positions:=[::21;64;73;74;117;118;119;120;121;122].
Definition catalog:=map at_index positions.
Definition indirect r:=column 65116%num r.
Definition direct r:=column 65265%num r.
Definition outstanding r:= ~~(grouped r || indirect r).
Theorem filtered :
 filter outstanding (map at_index RFJointRemainder.positions)=catalog.
Proof. vm_compute;reflexivity. Qed.
Lemma jump :direct (at_index 21).
Proof. vm_compute;reflexivity. Qed.
Local Opaque at_index column grouped.
Lemma exact_rows r u :
 List.In r (map at_index RFJointRemainder.positions) ->
 (RFJointGateReject.conditional r -> RFJointJumpDenied.denied r u) ->
 grouped r=false ->
 List.In r catalog /\ (r=at_index 21 -> lsb (Store.acc 19147%num u)<>lsb (Store.acc 52564%num u)).
Proof.
 move=> M Den Off. split.
 - rewrite -filtered. apply (member _ _ _ M). unfold outstanding.
   rewrite Off. case E:(indirect r);last reflexivity.
   exfalso. exact (proj1 (required 65116%num _ _ Den E) Logic.eq_refl).
 - move=> Same. subst r. exact (proj2 (required 65265%num _ _ Den jump) Logic.eq_refl).
Qed.
Print Assumptions exact_rows.
End RFJointClassSummary.
