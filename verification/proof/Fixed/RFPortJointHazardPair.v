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
Module RFJointHazardPair.
Import CSRRead RFForwardOperands RFForwardDependency.
Lemma p8419:chain S.table S.base regs 5 8419%num 8362%num [::94043;23201].
Proof. vm_compute;reflexivity. Qed.
Lemma p8427:chain S.table S.base regs 5 8427%num 8274%num [::94039;93039].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma bits e : size (Store.acc (dest e) s)=5.
Proof.
 unfold dest. case:e.
 - by rewrite (path_value snap _ _ _ _ p8419) T.fit_uint_low size_low.
 - by rewrite (path_value snap _ _ _ _ p8427) T.fit_uint_low size_low.
Qed.
Lemma gate z a b x y : hit z (both a b) -> TE.vtyp a te=Fuint 1 -> TE.vtyp b te=Fuint 1 ->
 Store.acc a s=[::x] -> Store.acc b s=[::y] -> Store.acc z s=[::x && y].
Proof.
 move=> H A B0 X Y. have [_ V]:=read snap _ _ H Logic.eq_refl.
 unfold both,bin,ref in V. rewrite LoExpressionFacts.value_binary !T.value_ref in V.
 cbn [E.type_of_fexpr] in V. by rewrite A B0 X Y in V;destruct x,y.
Qed.
Theorem indices p e : let i:=to_nat (Store.acc (B.src p) s) in
 Store.acc (pair p e) s=[::(i!=0)&&(to_nat (Store.acc (dest e) s)==i)].
Proof.
 move=> i. have Ty:=RFForwardTypes.types snap _ _ (witnesses p e).
 have [_ U]:=read snap _ _ (n3 p e) Logic.eq_refl.
 have [_ V]:=read snap _ _ (n4 p e) Logic.eq_refl.
 unfold bin,ref,blank,num in U. unfold bin,ref in V.
 rewrite LoExpressionFacts.value_binary !T.value_ref T.value_literal in U.
 rewrite LoExpressionFacts.value_binary !T.value_ref in V.
 cbn [E.type_of_fexpr] in U,V. rewrite (B.src_t snap p) in U.
 rewrite (B.src_t snap p) (wire snap _ _ (dest_ok e)) in V.
 have [Eq Nz]:=RFJointHazardWords.compare_words _ _ (B.index_width snap p) (bits e).
 exact (gate _ _ _ _ _ (n2 p e) (Ty (nz p e) ltac:(by rewrite !in_cons eqxx orTb !orbT))
  (Ty (same p e) ltac:(by rewrite !in_cons eqxx orTb !orbT)) (Logic.eq_trans U Nz) (Logic.eq_trans V Eq)).
Qed.
End Runtime.
Print Assumptions indices.
End RFJointHazardPair.
