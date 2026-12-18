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
From NutFixed Require Import CSRPortPCTrapWidth ForwardNodes RFPortJointBits.
Module CSRPortPCEpcTarget.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone ForwardNodes.ForwardNodes.
Lemma m78446:check_node dictionary lo_module_0_stmt_20858. Proof. vm_compute;reflexivity. Qed.
Lemma m78448:check_node dictionary lo_module_0_stmt_20860. Proof. vm_compute;reflexivity. Qed.
Lemma m78449:check_node dictionary lo_module_0_stmt_20862. Proof. vm_compute;reflexivity. Qed.
Lemma m78447:check_node dictionary lo_module_0_stmt_20863. Proof. vm_compute;reflexivity. Qed.
Lemma m78445:check_node dictionary lo_module_0_stmt_20864. Proof. vm_compute;reflexivity. Qed.
Lemma m78444:check_node dictionary lo_module_0_stmt_20865. Proof. vm_compute;reflexivity. Qed.
Lemma m78442:check_node dictionary lo_module_0_stmt_20866. Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Definition enabled x (super:bool):=
 is_zero (Store.acc 78033%num x)=true /\
 is_zero (Store.acc 78131%num x)= ~~super /\
 (super=false -> is_zero (Store.acc 78233%num x)=false).
Definition epc x (super:bool):=Store.acc (if super then 76571%num else 76583%num) x.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma mux n c a b:
 check_node dictionary (@Snode VarOrder.T n (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T a) (@Eref VarOrder.T b))) ->
 TE.vtyp a te=Fuint 39 ->TE.vtyp b te=Fuint 39 ->
 TE.vtyp n te=Fuint 39 /\ Store.acc n s=C.fit (Fuint 39)
 (if is_zero (Store.acc c s) then Store.acc b s else Store.acc a s).
Proof.
 move=> M A B. have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ M)) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr] in T,V. rewrite A B in T V.
 split;first exact T. change (Store.acc n s=C.fit (Fuint 39)
 (if ~~is_zero (Store.acc c s) then zext 0 (Store.acc a s) else zext 0 (Store.acc b s))) in V.
 by rewrite V !zext0;case:(is_zero _).
Qed.
Theorem actual super:enabled s super -> Store.acc 78442%num s=low 39 (epc s super).
Proof.
 move=> [No [S0 M0]].
 have [U _]:=RFJointBits.raw snap 78446%num 76663%num 38 0 m78446.
 have [P [A _]]:=RFJointBits.raw snap 78448%num 76571%num 38 0 m78448.
 have [Q [B _]]:=RFJointBits.raw snap 78449%num 76583%num 38 0 m78449.
 have [T [w [Ev Value]]]:=S.nodes snap _ _ (find_member _ m78447).
 cbn [L.type_of_fexpr] in T,Value. rewrite Q in T Value.
 have [X C0]:=mux _ _ _ _ m78445 P T.
 have [Y D]:=mux _ _ _ _ m78444 U X.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m78442)) Logic.eq_refl.
 rewrite value_ref in V. cbn [L.type_of_fexpr] in V. rewrite Y in V.
 rewrite V D No C0 S0 /epc. destruct super.
 - by rewrite A -(@low_as_extract 39 _ (Logic.eq_refl true)) !fit_uint_low !(low_low _ (leqnn 39)).
 cbn [F.formal_value F.formal_value_at] in Ev.
 rewrite (M0 Logic.eq_refl) in Ev. inversion Ev;subst w.
 by rewrite Value B -(@low_as_extract 39 _ (Logic.eq_refl true)) !fit_uint_low !(low_low _ (leqnn 39)).
Qed.
End Snap.
Print Assumptions actual.
End CSRPortPCEpcTarget.
