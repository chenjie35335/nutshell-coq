From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
From Coq Require Import PeanoNat.
From NutFixed Require Import RFPortJointBits.
From NutFixed Require Import RFPortJointImmRoutes RFPortJointFormatRef.
From NutProof Require Import DecoderMaskDisjoint.
From NutFixed Require Import RFPortJointSignature CSRPortPCIndirectHit CSRPortPCColumns FixedCSRCommon.
Module CSRPortPCIndirectMatch.
Import CSRRead RFJointImmediate RFJointFormatRef CSRPortPCIndirectHit.CSRPortPCIndirectHit.
Definition rejects k :=
 andB (padded (value_bits)) (CSRPortPCColumns.CSRPortPCColumns.padded (RFJointSignature.pattern_bits k)) !=
 andB (CSRPortPCColumns.CSRPortPCColumns.padded (RFJointSignature.literal k)) (padded (test_bits)).
Definition mapped a:=
 ((test a==gate_id) && (width a==64) && (payload a==74966%num)) ||
 has (fun k=>(test a==RFJointSignature.gate k) && rejects k) CSRPortPCColumns.CSRPortPCColumns.columns.
Lemma table:all (mapped) wide /\ has (fun a=>test a==gate_id) wide.
Proof. split;vm_compute;reflexivity. Qed.
Lemma maskcheck:all (fun a=>mapped a && (test a !=gate_id)) narrow.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).

Hypothesis Now:enabled s (gate_id)=true.
Lemma member (p:RFJointSignature.column->bool) rows: has p rows ->exists k,List.In k rows /\ p k.
Proof.
 elim:rows=>[|h t IH];first by [].
 move=> /orP [Hit|Tail].
 - exists h. by split;first left.
 have [k [K P]]:=IH Tail. exists k. split;[by right|exact P].
Qed.
Lemma test_only a:(test a!=gate_id) ->mapped a ->enabled s (test a)=false.
Proof.
 move=> Off Bound. case E:(enabled s (test a));last reflexivity.
 move:Bound=> /orP [/andP [/andP [Hit _] _]|/member [k [K /andP [/eqP Id Apart]]]].
 - by rewrite Hit in Off.
 have On:=E.
 rewrite Id /enabled in On.
 have P:=CSRPortPCColumns.CSRPortPCColumns.from_gate snap k K (negbTE On).
 have M:size (padded (test_bits))=32 by reflexivity.
 have N:size (CSRPortPCColumns.CSRPortPCColumns.padded (RFJointSignature.pattern_bits k))=32.
 { have [B _]:=proj1 (CSRPortPCColumns.CSRPortPCColumns.parts k K).
   by rewrite /CSRPortPCColumns.CSRPortPCColumns.padded size_zext addnC subnK. }
 have Hit:padded (value_bits)==low 32 (andB (Store.acc 19145%num s) (padded (test_bits))).
 { have En:=Now. rewrite /enabled (compare snap) in En.
   case L:(padded (value_bits)==low 32 (andB (Store.acc 19145%num s) (padded (test_bits)))) in En |- *;[reflexivity|discriminate En]. }
 exfalso. exact (negP (DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32 _ _ _ _ _ M N Apart Hit) P).
Qed.
Lemma misses rows:all (fun a=>mapped a && (test a !=gate_id)) rows ->selected s rows=None.
Proof.
 elim:rows=> [|a tail IH];first by [].
 move=> /andP [/andP [M O] R]. by rewrite /= (test_only _ O M) (IH R).
Qed.
Theorem skipped:selected s narrow=None.
Proof. exact (misses _ maskcheck). Qed.
Lemma point a: mapped a -> enabled s (test a)=true ->
 (width a,payload a)=(64,74966%num).
Proof.
 move=> /orP [/andP [/andP [_ /eqP W] /eqP D]|/member [k [K /andP [/eqP Id Apart]]]] On.
 - by rewrite W D.
 rewrite Id /enabled in On.
 have P:=CSRPortPCColumns.CSRPortPCColumns.from_gate snap k K (negbTE On).
 have M:size (padded (test_bits))=32 by reflexivity.
 have N:size (CSRPortPCColumns.CSRPortPCColumns.padded (RFJointSignature.pattern_bits k))=32.
 { have [B _]:=proj1 (CSRPortPCColumns.CSRPortPCColumns.parts k K).
   by rewrite /CSRPortPCColumns.CSRPortPCColumns.padded size_zext addnC subnK. }
 have Hit:padded (value_bits)==low 32 (andB (Store.acc 19145%num s) (padded (test_bits))).
 { have En:=Now. rewrite /enabled (compare snap) in En.
   case L:(padded (value_bits)==low 32 (andB (Store.acc 19145%num s) (padded (test_bits)))) in En |- *;[reflexivity|discriminate En]. }
 exfalso. exact (negP (DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32 _ _ _ _ _ M N Apart Hit) P).
Qed.
Lemma sole rows:all (mapped) rows -> has (fun a=>test a==gate_id) rows ->
 selected s rows=Some (64,74966%num).
Proof.
 elim:rows=> [|a tail IH];first by [].
 move=> /andP [Here Rest] H. cbn [selected].
 case On:(enabled s (test a));first by rewrite (point _ Here On).
 apply (IH Rest). move/orP:H=>[/eqP Eq|Other];last exact Other.
 by rewrite Eq Now in On.
Qed.
Theorem chosen:enabled s 11610%num=true -> arm_at s 64 (74966%num).
Proof.
 move=> Live. split;first exact Live.
 by rewrite /source (sole _ (proj1 (table)) (proj2 (table))).
Qed.
End Runtime.
Print Assumptions chosen.
End CSRPortPCIndirectMatch.
