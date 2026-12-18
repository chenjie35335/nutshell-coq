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
From NutProof Require DecoderMaskProjection.
From NutFixed Require Import RFPortJointSignature RFPortJointRightNonwriter RFPortJointReadWord.
From NutFixed Require Import RFPortJointSignatureMask ForwardNodes.
Module RFJointRightNonwriterMask.
Import RFJointSignature RFJointSignatureMask RFJointRightNonwriter.
Local Notation nodes:=CheckerSnapshot.CheckerSnapshot.nodes.
Lemma parts k : List.In k others ->
 (size (pattern_bits k)<=32 /\ size (literal k)<=32) /\
 is_true (match extra k with Direct=>gate k==cmp k|Boolean _=>true|Other flag=>flag \in flags end).
Proof.
 move=> K. have /and3P [A B C]:=N.all_list_member _ _ _ _ checks K.
 exact (conj (conj A B) C).
Qed.
Lemma key:ForwardNodes.check_node ForwardNodes.dictionary lo_module_0_stmt_28496.
Proof. vm_compute;reflexivity. Qed.
Lemma only f:f \in RFJointRightNonwriter.flags -> f=73975%num.
Proof. rewrite /flags in_cons in_nil orbF. exact (elimT eqP). Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Actual.
Context {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma compare k (K:List.In k others) : Store.acc (cmp k) s=[::pattern k (Store.acc 19145%num s)].
Proof.
 have Em:=nodes snap _ _ (member k K (node (mask k) (@Eprim_binop VarOrder.T Band (ref 19145%num) (lit (pattern_bits k)))) ltac:(by left)).
 have Ec:=nodes snap _ _ (member k K (node (cmp k) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit (literal k)) (ref (mask k)))) ltac:(right;by left)).
 have [T V]:=band_literal_node _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 (parts k K))) Logic.eq_refl (RFJointReadWord.typed snap) Em.
 have Size:size (Store.acc (mask k) s) = 32 by rewrite V fit_uint_low size_low.
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ _ (proj2 (proj1 (parts k K))) Logic.eq_refl Size T Ec.
 by rewrite Eq V fit_uint_low.
Qed.
Lemma from_gate k (K:List.In k others) :
 is_zero (Store.acc (gate k) s)=false -> pattern k (Store.acc 19145%num s).
Proof.
 move=> On. have Eq:=compare k K.
 case Match:(pattern k (Store.acc 19145%num s)) in Eq |- *;first reflexivity.
 have Link:=proj2 (parts k K).
 have N3:=nodes snap _ _ (member k K (node (cmp k) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit (literal k)) (ref (mask k)))) ltac:(right;by left)).
 have T3:TE.vtyp (cmp k) te=Fuint 1:=proj1 N3.
 case E:(extra k)=>[|b|flag] in Link.
 - by rewrite (eqP Link) Eq in On.
 - have N2:=nodes snap _ _ (member k K (node (gate k) (@Eprim_binop VarOrder.T Band (ref (cmp k)) (lit [::b])))
     ltac:(rewrite /gates E;right;right;by left)).
   have [_ V]:=node_legacy _ _ _ _ _ _ _ N2 Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary in V.
   cbn [L.type_of_fexpr ref lit] in V. rewrite T3 in V.
   change (Store.acc (gate k) s=C.fit (Fuint 1) (andB (zext 0 (Store.acc (cmp k) s)) (zext 0 [::b]))) in V.
   rewrite V Eq in On. by destruct b.
 - have N2:=nodes snap _ _ (member k K (node (gate k) (@Eprim_binop VarOrder.T Band (ref (cmp k)) (ref flag)))
     ltac:(rewrite /gates E;right;right;by left)).
   have T1:TE.vtyp flag te=Fuint 1.
   { rewrite (only _ Link). exact (proj1 (nodes snap _ _ (ForwardNodes.find_member _ key))). }
   have [_ V]:=node_legacy _ _ _ _ _ _ _ N2 Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary in V.
   cbn [L.type_of_fexpr ref] in V. rewrite T3 T1 in V.
   change (Store.acc (gate k) s=C.fit (Fuint 1) (andB (zext 0 (Store.acc (cmp k) s)) (zext 0 (Store.acc flag s)))) in V.
   rewrite V Eq !zext0 fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB in On.
   have Sz:=size_low 1 (Store.acc flag s).
   move:On Sz. by case:(low 1 (Store.acc flag s))=>[|[] [|x xs]].
Qed.
End Actual.
Print Assumptions from_gate.
End RFJointRightNonwriterMask.
