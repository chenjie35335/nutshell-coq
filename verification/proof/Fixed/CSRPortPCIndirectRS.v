From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureMask RFPortJointSignatureBits
 RFPortJointSignatureConflict RFPortJointSignatureExtras RFPortJointNonwriter RFPortJointNonwriterMask RFPortJointOverlaps.
From NutProof Require DecoderMaskDisjoint.
From NutFixed Require Import RFPortJointOffRows ForwardNodes RFPortJointRS1Mux RFPortJointDestinationPick RFPortJointDestFull RFPortJointDestTrace.
Module CSRPortPCIndirectRS.
Import RFJointSignature RFJointSignatureMask RFJointDestinationPick.
Definition jr:=Row 0%num 56241%num 73976%num 73978%num (Other 73975%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true].
Lemma jr_in:List.In jr RFJointNonwriter.others.
Proof. do 10 right;by left. Qed.
Lemma jr_slice:pick (gate jr) None RFJointDestFull.first=Some (11,7).
Proof. vm_compute;reflexivity. Qed.
Definition call:=Row 56232%num 56219%num 73980%num 73982%num (Other 73979%num) [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true].
Lemma call_in:List.In call columns.
Proof. do 39 right;by left. Qed.
Lemma call_slice:pick (gate call) None RFJointDestFull.first=Some (11,7).
Proof. vm_compute;reflexivity. Qed.
Definition full:=Row 65185%num 65038%num 65038%num 75613%num Direct [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] [:: true; true; true; false; false; true; true].
Lemma full_in:List.In full columns.
Proof. do 78 right;by left. Qed.
Lemma full_slice:pick (gate full) None RFJointDestFull.first=Some (19,15).
Proof. vm_compute;reflexivity. Qed.
Lemma distinct: all (fun b=>(gate b==gate jr) ||
 (andB (padded (literal jr)) (padded (pattern_bits b)) !=
    andB (padded (literal b)) (padded (pattern_bits jr)))) RFJointNonwriter.others.
Proof. vm_compute;reflexivity. Qed.
Local Opaque columns RFJointNonwriter.others lo_module_0_stmts TE.vtyp RFJointDestFull.first.
Section Run.
Context {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma selected x: is_zero (Store.acc (gate jr) s)=false ->
 eligible x -> ForwardNodes.CSRRead.enabled s x=(x==gate jr).
Proof.
 move=> X Valid. unfold ForwardNodes.CSRRead.enabled.
 case E:(x==gate jr);first by rewrite (elimT eqP E) X.
 move/orP:Valid=>[W|O].
 - have [b [Eq B]]:=proj1 (List.in_map_iff gate columns x) (N.mem_to_list_in _ _ W).
   subst x. case Y:(is_zero (Store.acc (gate b) s));first reflexivity.
   by rewrite (RFJointOffRows.excluded snap b jr B jr_in Y) in X.
 have [b [Eq B]]:=proj1 (List.in_map_iff gate RFJointNonwriter.others x) (N.mem_to_list_in _ _ O).
 subst x. case Y:(is_zero (Store.acc (gate b) s));first reflexivity.
 have Test:=N.all_list_member _ _ _ _ distinct B.
 rewrite E orFb in Test.
 have P:=RFJointNonwriterMask.from_gate snap jr jr_in X.
 have Q:=RFJointNonwriterMask.from_gate snap b B Y.
 have Width:size (padded (pattern_bits b))=32:=eqP (N.all_list_member _ _ _ _ RFJointOffRows.sizes B).
 have No:=DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32 _ _ _ _ _
    (elimT eqP (N.all_list_member _ _ _ _ RFJointOffRows.sizes jr_in)) Width Test P.
 exact (False_ind _ ((elimT negP No) Q)).
Qed.
Lemma jump_index: is_zero (Store.acc 11610%num s)=false -> is_zero (Store.acc 56241%num s)=false ->
 Store.acc 26367%num s=extract 11 7 (Store.acc 19145%num s).
Proof.
 move=> Live X. rewrite (RFJointRS1Mux.actual snap Live).
 have /and4P [A _ _ _]:=RFJointDestinationPick.checked.
 by rewrite (route s _ (fun x=>selected x X) 5 None RFJointDestFull.first A) jr_slice.
Qed.
Lemma call_index: is_zero (Store.acc 11610%num s)=false -> is_zero (Store.acc 56219%num s)=false ->
 Store.acc 26367%num s=extract 11 7 (Store.acc 19145%num s).
Proof.
 move=> Live X. by rewrite (RFJointRS1Mux.register snap call Live call_in X) call_slice.
Qed.
Lemma full_index: is_zero (Store.acc 11610%num s)=false -> is_zero (Store.acc 65038%num s)=false ->
 Store.acc 26367%num s=extract 19 15 (Store.acc 19145%num s).
Proof.
 move=> Live X. by rewrite (RFJointRS1Mux.register snap full Live full_in X) full_slice.
Qed.
End Run.
Print Assumptions jump_index.
Print Assumptions call_index.
Print Assumptions full_index.
End CSRPortPCIndirectRS.
