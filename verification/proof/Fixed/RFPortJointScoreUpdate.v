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
From NutProof Require ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortJointBits RFPortJointScoreInputs RFPortJointScoreBits RFPortJointScoreShift.
Module RFJointScoreUpdate.
Import CSRRead RFJointBits.
Definition next s:=RFJointScoreBits.update (Store.acc 81183%num s)
 (RFJointScoreInputs.value false s) (RFJointScoreInputs.value true s).
Lemma m81246:check_node dictionary lo_module_0_stmt_16740.
Proof. vm_compute;reflexivity. Qed.
Lemma m81245:check_node dictionary lo_module_0_stmt_16741.
Proof. vm_compute;reflexivity. Qed.
Lemma m81243:check_node dictionary lo_module_0_stmt_16742.
Proof. vm_compute;reflexivity. Qed.
Lemma m81248:check_node dictionary lo_module_0_stmt_16738.
Proof. vm_compute;reflexivity. Qed.
Lemma m81242:check_node dictionary lo_module_0_stmt_16743.
Proof. vm_compute;reflexivity. Qed.
Lemma m81241:check_node dictionary lo_module_0_stmt_16739.
Proof. vm_compute;reflexivity. Qed.
Lemma m81240:check_node dictionary lo_module_0_stmt_16744.
Proof. vm_compute;reflexivity. Qed.
Lemma m81182:check_node dictionary lo_module_0_stmt_16745.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma invert:good te s 81246%num 32 (invB (RFJointScoreInputs.value false s)).
Proof.
 have [Y [A W]]:=RFJointScoreInputs.field snap false.
 change (TE.vtyp 81247%num te=Fuint 32) in Y.
 change (Store.acc 81247%num s=RFJointScoreInputs.value false s) in A.
 have [D V]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m81246)) Logic.eq_refl.
 cbn [E.type_of_fexpr] in D. rewrite Y in D.
 change (Store.acc 81246%num s=C.fit (E.type_of_fexpr (@Eprim_unop VarOrder.T Unot (ref 81247%num)) te)
   (E.eunop_op Unot (TE.vtyp 81247%num te) (Store.acc 81247%num s))) in V.
 cbn [E.type_of_fexpr ref] in V. rewrite Y A in V.
 have L:size (invB (RFJointScoreInputs.value false s))=32 by rewrite size_invB W.
 exact (conj D (conj (Logic.eq_trans V (T.fit_at_width _ _ L)) L)).
Qed.
Lemma normal : size (Store.acc 81183%num s)=32 -> good te s 81240%num 32 (next s).
Proof.
 move=> W.
 have [Z [B NB]]:=RFJointScoreInputs.field snap true.
 change (TE.vtyp 81244%num te=Fuint 32) in Z.
 change (Store.acc 81244%num s=RFJointScoreInputs.value true s) in B.
 have [Y [A NA]]:=invert.
 have [T1 V1]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m81245)) Logic.eq_refl.
 have [T2 V2]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m81243)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V1.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V2.
 cbn [E.type_of_fexpr] in T1,T2,V1,V2.
 rewrite (wire snap _ _ RFJointScoreShift.bank) Y in T1 V1. change (TE.vtyp 81245%num te=Fuint 32) in T1.
 rewrite T1 Z in V2. rewrite A in V1.
 cbn [E.ebinop_op] in V1,V2. rewrite !zext0 in V1 V2.
 rewrite T.fit_at_width in V1;last by rewrite size_andB W NA.
 rewrite V1 B in V2. rewrite T.fit_at_width in V2;last by rewrite size_orB size_andB W NA NB.
 have R:=raw snap 81242%num 81243%num 31 1 m81242. rewrite V2 in R.
 exact (shift snap _ _ 1 31 _ m81240 R).
Qed.
Theorem data : size (Store.acc 81183%num s)=32 -> Store.acc 8413%num s=[::false] ->
 good te s 81182%num 32 (next s).
Proof.
 move=> W Off.
 have [Y [A N]]:=normal W.
 have [Z _]:=shift snap 81241%num 81248%num 1 31 _ m81241 (raw snap _ _ 31 1 m81248).
 have [D V]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m81182)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref in V. cbn [E.type_of_fexpr] in D,V.
 rewrite Z Y in D V. rewrite Off A in V.
 split;first exact D. split;last exact N.
 change (Store.acc 81182%num s=C.fit (Fuint 32) (zext 0 (next s))) in V.
 by rewrite V zext0 (T.fit_at_width _ _ N).
Qed.
End Run.
Print Assumptions data.
End RFJointScoreUpdate.
