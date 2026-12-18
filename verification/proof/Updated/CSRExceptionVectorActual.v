From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutProof Require ValueFlowCertificates ValueFlowTypedTargets.
From NutUpdated Require Import UpdatedStatic CheckerSnapshot
 CSRExceptionVectorBindings CSRExceptionVectorMath CSRZero DUTMisalignmentExceptionBindings.

(* Reuse the node-equation argument of IMCExceptionInactiveVector with the
   current snapshot. The caller supplies the 23 upstream values and types. *)
Module CSRExceptionVectorActual.
Import CheckerSnapshot.CheckerSnapshot.
Import CSRExceptionVectorBindings.CSRExceptionVectorBindings.
Import CSRExceptionVectorMath.CSRExceptionVectorMath.
Local Opaque lo_module_0_stmts TE.vtyp.
Section Current.
Context {choices phase states state te}
  (snap : snapshot choices phase states state te).
Local Notation store := (C.current_values state).

Lemma vector_equations :
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation
   choices phase [::] te store) CSRExceptionVectorBindings.CSRExceptionVectorBindings.nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag := N.all_list_member _ _ _ _ node_tags Member.
 have Pending := node_pending st Member.
 unfold C.pending in Pending.
 apply List.filter_In in Pending as [Source _].
 destruct st; try discriminate Tag.
 exact (CheckerSnapshot.CheckerSnapshot.nodes snap _ _ Source).
Qed.

Theorem vector_value p q r s :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (frontier p q r s) ->
 TE.vtyp 78454%num te = Fuint 16 /\ Store.acc 78454%num store = expected p q r s.
Proof.
 move=> Front.
 exact (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
   _ _ _ _ _ choices phase [::] _ _ Front vector_equations (certificate p q r s)).
Qed.

Theorem clear_iff p q r s :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (frontier p q r s) ->
 is_zero (Store.acc 78454%num store) = ((~~p && ~~q) && (~~r && ~~s)).
Proof.
 move=> Front. have [_ Value] := vector_value p q r s Front.
 by rewrite Value expected_zero.
Qed.
Theorem raise_exception p q r s :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (frontier p q r s) ->
 Store.acc 76924%num store = [::p || q || r || s].
Proof.
 move=> Front.
 have [_ Value] := vector_value p q r s Front.
 have Member : List.In lo_module_0_stmt_20801 lo_module_0_stmts.
 { apply DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.control_equation_member.
   unfold DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.control_equation_statements.
   do 6 right. by left. }
 have Eq := CheckerSnapshot.CheckerSnapshot.nodes snap _ _ Member.
 have [_ Actual] := CSRZero.CSRZero.node _ _ _ _ _ _ _ Eq Logic.eq_refl.
 change (Store.acc 76924%num store =
   C.fit (Fuint 1) [::foldr orb false (Store.acc 78454%num store)]) in Actual.
 rewrite Value in Actual. rewrite Actual.
 destruct p,q,r,s; reflexivity.
Qed.
End Current.
Print Assumptions clear_iff.
Print Assumptions raise_exception.
End CSRExceptionVectorActual.
