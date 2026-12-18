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
From NutFixed Require Import RFPortJointSignature CSRPortPCPattern CSRPortPCColumns FixedCSRCommon.
Module CSRPortPCUniqueImmediate.
Import CSRRead RFJointImmediate RFJointFormatRef CSRPortPCPattern.CSRPortPCPattern.
Definition rejects f k :=
 andB (padded (value_bits f)) (CSRPortPCColumns.CSRPortPCColumns.padded (RFJointSignature.pattern_bits k)) !=
 andB (CSRPortPCColumns.CSRPortPCColumns.padded (RFJointSignature.literal k)) (padded (test_bits f)).
Definition mapped f a:=
 ((test a==gate_id f) && (width a==64) && (payload a==slot f)) ||
 has (fun k=>(test a==RFJointSignature.gate k) && rejects f k) CSRPortPCColumns.CSRPortPCColumns.columns.
Lemma table f:all (mapped f) wide /\ has (fun a=>test a==gate_id f) wide.
Proof. destruct f;split;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Variable f:op.
Hypothesis Now:enabled s (gate_id f)=true.
Lemma member (p:RFJointSignature.column->bool) rows: has p rows ->exists k,List.In k rows /\ p k.
Proof.
 elim:rows=>[|h t IH];first by [].
 move=> /orP [Hit|Tail].
 - exists h. by split;first left.
 have [k [K P]]:=IH Tail. exists k. split;[by right|exact P].
Qed.
Lemma point a: mapped f a -> enabled s (test a)=true ->
 (width a,payload a)=(64,slot f).
Proof.
 move=> /orP [/andP [/andP [_ /eqP W] /eqP D]|/member [k [K /andP [/eqP Id Apart]]]] On.
 - by rewrite W D.
 rewrite Id /enabled in On.
 have P:=CSRPortPCColumns.CSRPortPCColumns.from_gate snap k K (negbTE On).
 have M:size (padded (test_bits f))=32 by destruct f;reflexivity.
 have N:size (CSRPortPCColumns.CSRPortPCColumns.padded (RFJointSignature.pattern_bits k))=32.
 { have [B _]:=proj1 (CSRPortPCColumns.CSRPortPCColumns.parts k K).
   by rewrite /CSRPortPCColumns.CSRPortPCColumns.padded size_zext addnC subnK. }
 have Hit:padded (value_bits f)==low 32 (andB (Store.acc 19145%num s) (padded (test_bits f))).
 { have E:=Now. rewrite /enabled (compare snap f) in E.
   case L:(padded (value_bits f)==low 32 (andB (Store.acc 19145%num s) (padded (test_bits f)))) in E |- *;[reflexivity|discriminate E]. }
 exfalso. exact (negP (DecoderMaskDisjoint.DecoderMaskDisjoint.disjoint_matches 32 _ _ _ _ _ M N Apart Hit) P).
Qed.
Lemma sole rows:all (mapped f) rows -> has (fun a=>test a==gate_id f) rows ->
 selected s rows=Some (64,slot f).
Proof.
 elim:rows=> [|a tail IH];first by [].
 move=> /andP [Here Rest] H. cbn [selected].
 case On:(enabled s (test a));first by rewrite (point _ Here On).
 apply (IH Rest). move/orP:H=>[/eqP Eq|Other];last exact Other.
 by rewrite Eq Now in On.
Qed.
Theorem chosen:enabled s 11610%num=true -> arm_at s 64 (slot f).
Proof.
 move=> Live. split;first exact Live.
 by rewrite /source (sole _ (proj1 (table f)) (proj2 (table f))).
Qed.
End Runtime.
Print Assumptions chosen.
End CSRPortPCUniqueImmediate.
