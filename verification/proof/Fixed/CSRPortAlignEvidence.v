From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortData CSRPortTvalPrior CSRPortAlignSum CSRPortAlignTargets.
Module CSRPortAlignEvidence.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortTvalPrior.CSRPortTvalPrior.
Definition even s:=extract 0 0 (C.fit (Fuint 64) (LoFirrtl.addB_ext (Store.acc 19147%num s) (Store.acc 52564%num s)))=[::false].
Definition taken s :=
 (active s 65191%num=true -> even s) /\
 (active s 65014%num=true -> active s 65028%num=true -> even s) /\
 (active s 64988%num=true -> active s 65004%num=true -> even s) /\
 (active s 64962%num=true -> active s 64978%num=true -> even s) /\
 (active s 64936%num=true -> active s 64952%num=true -> even s) /\
 (active s 64910%num=true -> active s 64926%num=true -> even s) /\
 (active s 64884%num=true -> active s 64900%num=true -> even s). 
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Runtime.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem actual: extract 2 2 (Store.acc 20533%num s)=[::true] -> taken s -> aligned s.
Proof.
 move=> Enabled [H0 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
 unfold aligned. repeat split.
 - move=> A. apply (CSRPortAlignTargets.CSRPortAlignTargets.a65265 snap Enabled).
   rewrite (CSRPortAlignSum.CSRPortAlignSum.n65266 snap). exact (H0 A).
 - move=> A. apply (CSRPortAlignTargets.CSRPortAlignTargets.a65116 snap Enabled).
   exact (CSRPortAlignSum.CSRPortAlignSum.jalr snap).
 - move=> A B. apply (CSRPortAlignTargets.CSRPortAlignTargets.a65032 snap Enabled).
   rewrite (CSRPortAlignSum.CSRPortAlignSum.n65033 snap). exact (H2 A B).
 - move=> A B. apply (CSRPortAlignTargets.CSRPortAlignTargets.a65008 snap Enabled).
   rewrite (CSRPortAlignSum.CSRPortAlignSum.n65009 snap). exact (H3 A B).
 - move=> A B. apply (CSRPortAlignTargets.CSRPortAlignTargets.a64982 snap Enabled).
   rewrite (CSRPortAlignSum.CSRPortAlignSum.n64983 snap). exact (H4 A B).
 - move=> A B. apply (CSRPortAlignTargets.CSRPortAlignTargets.a64956 snap Enabled).
   rewrite (CSRPortAlignSum.CSRPortAlignSum.n64957 snap). exact (H5 A B).
 - move=> A B. apply (CSRPortAlignTargets.CSRPortAlignTargets.a64930 snap Enabled).
   rewrite (CSRPortAlignSum.CSRPortAlignSum.n64931 snap). exact (H6 A B).
 - move=> A B. apply (CSRPortAlignTargets.CSRPortAlignTargets.a64904 snap Enabled).
   rewrite (CSRPortAlignSum.CSRPortAlignSum.n64905 snap). exact (H7 A B).
Qed.
End Runtime.
Print Assumptions actual.
End CSRPortAlignEvidence.
