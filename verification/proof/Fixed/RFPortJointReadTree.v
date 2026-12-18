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
From NutFixed Require Import RFPortLoadReference.
From NutFixed Require Import RFPortJointReadRows.
Module RFJointReadTree.
Import RFJointReadRows.
Local Notation nodes:=CheckerSnapshot.CheckerSnapshot.nodes.
Definition top ks:=match ks with [::]=>19186%num | k::_=>head k end.
Fixpoint links ks:=match ks with [::]=>true | k::tail0=>(tail k==top tail0)&&links tail0 end.
Lemma connected:links lanes.
Proof. vm_compute;reflexivity. Qed.
Lemma same a b:gate a=gate b -> guard a=guard b.
Proof. destruct a,b;first [discriminate|reflexivity]. Qed.
Lemma fallback:List.In (node 19186%num zero) lo_module_0_stmts.
Proof.
 have M:nth (@Sskip VarOrder.T) lo_module_0_stmts 38685=node 19186%num zero by vm_compute;reflexivity.
 rewrite -M. apply nth_list_member. vm_compute;reflexivity.
Qed.
Lemma asserted b : size b = 1 -> is_zero b=false -> b=[::true].
Proof. by case:b=>[|[] [|x xs]]. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Actual.
Context {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma allowed k:
 TE.vtyp (allow k) te=Fuint 1 /\
 (is_zero (Store.acc (guard k) s)=false -> Store.acc (allow k) s=[::true]).
Proof.
 have A:=nodes snap _ _ (member k (node (guard k) (invert (exc k))) ltac:(do 2 right;by left)).
 have B:=nodes snap _ _ (member k (node (allow k) (invert (exc k))) ltac:(do 3 right;by left)).
 split;first exact (proj1 B).
 have [_ Eq]:=node_legacy _ _ _ _ _ _ _ A Logic.eq_refl.
 have [_ Alt]:=node_legacy _ _ _ _ _ _ _ B Logic.eq_refl.
 have Ty:TE.vtyp (guard k) te=Fuint 1:=proj1 A.
 have [w [_ Norm]]:=proj2 A.
 have Size:size (Store.acc (guard k) s) = 1 by rewrite Norm -(proj1 A) Ty fit_uint_low size_low.
 rewrite Alt -Eq. exact (asserted _ Size).
Qed.
Lemma choose n c x y:
 N.final_node_equation choices phase [::] te s n (mux c x y) ->
 TE.vtyp x te=Fuint 1 -> TE.vtyp y te=Fuint 1 ->
 TE.vtyp n te=Fuint 1 /\ Store.acc n s=C.fit (Fuint 1)
  (if is_zero (Store.acc c s) then Store.acc y s else Store.acc x s).
Proof.
 move=> E X Y. have [T V]:=node_legacy _ _ _ _ _ _ _ E Logic.eq_refl.
 rewrite /mux value_mux !value_ref in V.
 cbn [L.type_of_fexpr mux ref] in T,V. rewrite X Y in T V.
 split;first exact T.
 change (Store.acc n s=C.fit (Fuint 1) (if ~~is_zero (Store.acc c s)
  then zext 0 (Store.acc x s) else zext 0 (Store.acc y s))) in V.
 by rewrite V !zext0;case:(is_zero _).
Qed.
Definition onehot:=forall a b,is_zero (Store.acc (gate a) s)=false ->
 is_zero (Store.acc (gate b) s)=false ->gate a=gate b.
Theorem tree ks:onehot -> links ks ->
 TE.vtyp (top ks) te=Fuint 1 /\
 (forall k,List.In k ks -> is_zero (Store.acc (gate k) s)=false ->
   is_zero (Store.acc (guard k) s)=false -> Store.acc (top ks) s=[::true]).
Proof.
 move=> Unique. elim:ks=>[|a ks IH].
 - move=> _. split;first exact (proj1 (nodes snap _ _ fallback)). by move=> k [].
 move/andP=>[/eqP Path Rest]. have [T J]:=IH Rest.
 have E:=nodes snap _ _ (member a (node (head a) (mux (gate a) (allow a) (tail a))) ltac:(do 4 right;by left)).
 rewrite Path in E. have [A B]:=allowed a. have [Width Value]:=choose _ _ _ _ E A T.
 split;first exact Width. move=> k M Active Permit.
 change (Store.acc (head a) s=[::true]). rewrite Value.
 case Live:(is_zero (Store.acc (gate a) s)).
 - case:M=>[Eq|Found].
   + subst k. by rewrite Live in Active.
   + by rewrite (J _ Found Active Permit).
 - have G:=same a k (Unique a k Live Active).
   by rewrite (B ltac:(rewrite G;exact Permit)).
Qed.
End Actual.
Print Assumptions tree.
End RFJointReadTree.
