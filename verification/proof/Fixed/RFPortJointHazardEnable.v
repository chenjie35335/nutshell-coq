From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerWiring.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows.
From NutFixed Require Import ForwardNodes.
Import ForwardNodes.ForwardNodes.
From NutProof Require ValueFlowCertificates.
From NutProof Require Import ValueFlowTypedTargets.
From NutFixed Require Import DUTAdd64Cone.
From NutFixed Require Import RFPortForwardTypes RFPortForwardBank RFPortForwardOperands.
From NutFixed Require Import CheckerWiring RFPortForwardDependency RFPortJointHazardWords.
From NutFixed Require Import RFPortJointHazardPair.
Module RFJointHazardEnable.
Import CSRRead RFForwardOperands RFForwardDependency.
Lemma p8429:chain S.table S.base regs 1 8429%num 9613%num [::94038;93038].
Proof. vm_compute;reflexivity. Qed.
Lemma m81261:check_node dictionary lo_module_0_stmt_16476.
Proof. vm_compute;reflexivity. Qed.
Definition source p e s:=let i:=to_nat (Store.acc (B.src p) s) in
 (i!=0)&&(to_nat (Store.acc (dest e) s)==i)&&live (Store.acc (en e) s).
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma enabled e : Store.acc (en e) s=[::live (Store.acc (en e) s)].
Proof.
 have Width:size (Store.acc (en e) s) = 1.
 { destruct e;last by rewrite /en (path_value snap _ _ _ _ p8429) T.fit_uint_low size_low.
   have Ty:=RFForwardTypes.types snap _ _ (witnesses true true).
   have Y:=Ty (en true) ltac:(by rewrite !in_cons eqxx orTb !orbT).
   have [TypeV V]:=T.node_legacy _ _ _ _ _ _ _
     (S.nodes snap _ _ (find_member _ m81261)) Logic.eq_refl.
   change (TE.vtyp 81261%num te=Fuint 1) in Y.
   by rewrite /en V -TypeV Y T.fit_uint_low size_low. }
 generalize Width. generalize (Store.acc (en e) s).
 by case=>[|[] [|a xs]].
Qed.
Lemma formula p e : Store.acc (dep p e) s=[::source p e s].
Proof.
 have Ty:=RFForwardTypes.types snap _ _ (witnesses p e).
 exact (RFJointHazardPair.gate snap _ _ _ _ _ (n1 p e)
    (Ty (pair p e) ltac:(by rewrite !in_cons eqxx orTb))
    (Ty (en e) ltac:(by rewrite !in_cons eqxx orTb !orbT))
    (RFJointHazardPair.indices snap p e) (enabled e)).
Qed.
End Runtime.
Print Assumptions formula.
End RFJointHazardEnable.
