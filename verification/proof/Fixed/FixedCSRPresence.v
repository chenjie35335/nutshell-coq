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
From NutFixed Require Import CheckerSnapshot FixedCSRGuards FixedCSRImplemented.
Module FixedCSRPresence.
Import FixedCSRImplemented.FixedCSRImplemented.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation nodes := CheckerSnapshot.CheckerSnapshot.nodes.
Definition keys := map key (rows GateRW).
Lemma same f : map key (rows f) = keys.
Proof. by destruct f. Qed.
Definition full r := size (key r) == 12.
Lemma full_all f : all full (rows f).
Proof. destruct f;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp keys.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Local Notation addr := (Store.acc 19671%num s).
Lemma evaluate xs : (forall st,List.In st (circuit xs)->List.In st lo_module_0_stmts) ->
 all full xs -> C.value (below xs) s te = [::addr \in map key xs].
Proof.
 have [Width Len]:=FixedCSRGuards.FixedCSRGuards.address snap.
 elim:xs=>[|r tail IH] H;first reflexivity.
 move/andP=> [/eqP Key Rest].
 have Sub:forall st,List.In st (circuit tail)->List.In st lo_module_0_stmts.
 { move=> st M. apply H. do 2 right. exact M. }
 have Old:=IH Sub Rest.
 have T:=proj1 (implemented (nodes snap) Width tail Sub).
 have [Ty V] := node_legacy _ _ _ _ _ _ _ (nodes snap _ _ (H (@Snode VarOrder.T (sink r) (step r tail))
  ltac:(right;by left))) ltac:(destruct tail;reflexivity).
 unfold step in Ty,V. rewrite value_mux value_ref in V.
 change (TE.vtyp (sink r) te =
  L.type_of_fexpr (@Emux VarOrder.T (@Eref VarOrder.T (test r)) (flag true) (below tail)) te) in Ty.
 have TT : TE.vtyp (sink r) te = Fuint 1.
 { rewrite Ty. cbn [L.type_of_fexpr flag]. rewrite T. reflexivity. }
 rewrite -Ty TT T in V.
 change (Store.acc (sink r) s = C.fit (Fuint 1) (if ~~is_zero (Store.acc (test r) s) then [::true]
     else zext 0 (C.value (below tail) s te))) in V.
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ _ (leqnn 12) Key Len Width
     (nodes snap _ _ (H (@Snode VarOrder.T (test r) (compare r)) ltac:(by left))).
 rewrite subnn zext0 eq_sym in Eq.
 cbn [map below]. rewrite value_ref V Eq Old inE.
 by case:(addr == key r);case:(addr \in map key tail).
Qed.
Theorem actual f : Store.acc (port f) s=[::addr \in keys].
Proof.
 have V:=evaluate _ (member f) (full_all f).
 rewrite (same f) in V. destruct f;exact V.
Qed.
End Runtime.
Print Assumptions actual.
End FixedCSRPresence.
