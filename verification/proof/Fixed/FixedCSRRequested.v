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
From NutFixed Require Import CheckerSnapshot FixedCSRGuards FixedCSRPermit.
Module FixedCSRRequested.
Import FixedCSRPermit.FixedCSRPermit.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation nodes := CheckerSnapshot.CheckerSnapshot.nodes.
Definition request s f := match f with RW | RWI=>true | _=>Store.acc 26367%num s != zeros 5 end.
Definition comparator x := @Snode VarOrder.T x (@Eprim_binop VarOrder.T (Bcomp Beq) (ref 26367%num) zero).
Definition positions := [::35672;34958;33532;32818].
Definition gates := map (fun f=>comparator (zero_source f)) [::RS;RC;RSI;RCI].
Lemma locations : select positions = gates.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma in_gates st : List.In st gates -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i X. exact (N.all_list_member _ _ _ _ bounds X).
Qed.
Lemma compare5 x : size x=5 -> run_binop (Bcomp Beq) 5 1 x [::false] = [::x == zeros 5].
Proof.
 destruct x as [|a [|b [|c [|d [|e [|u t]]]]]];try discriminate.
 by destruct a,b,c,d,e.
Qed.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Local Notation node := (N.final_node_equation choices phase [::] te s).
Lemma unconditional x : node x (@Eprim_binop VarOrder.T (Bcomp Beq) zero zero) ->
 Store.acc x s = [::true].
Proof. move=> H. exact (proj2 (node_legacy _ _ _ _ _ _ _ H Logic.eq_refl)). Qed.
Lemma conditional x z : node x (@Eprim_binop VarOrder.T (Bcomp Beq) (ref z) zero) ->
 List.In (comparator z) gates -> Store.acc x s = [::Store.acc 26367%num s != zeros 5].
Proof.
 move=> H Incl. have E:=nodes snap _ _ (in_gates _ Incl).
 have [T Size]:=FixedCSRGuards.FixedCSRGuards.regnum snap.
 have Z:=rhs _ _ _ _ _ _ _ _ _ _ E T.
 change (Store.acc z s = run_binop (Bcomp Beq) 5 1 (Store.acc 26367%num s) [::false]) in Z.
 rewrite (compare5 _ Size) in Z.
 have U:TE.vtyp z te=Fuint 1:=proj1 E.
 rewrite (rhs _ _ _ _ _ _ _ _ _ _ H U) Z.
 by case:(Store.acc 26367%num s == zeros 5).
Qed.
Theorem actual f : Store.acc (writing f) s=[::request s f].
Proof.
 have E9:=nodes snap _ _ (member f (@Snode VarOrder.T (writing f) (@Eprim_binop VarOrder.T (Bcomp Beq) (check f) zero)) ltac:(do 9 right;by left)).
 destruct f.
 - exact (unconditional _ E9).
 - exact (conditional _ _ E9 ltac:(by left)).
 - exact (conditional _ _ E9 ltac:(right;by left)).
 - exact (unconditional _ E9).
 - exact (conditional _ _ E9 ltac:(do 2 right;by left)).
 - exact (conditional _ _ E9 ltac:(do 3 right;by left)).
Qed.
End Runtime.
Print Assumptions actual.
End FixedCSRRequested.
