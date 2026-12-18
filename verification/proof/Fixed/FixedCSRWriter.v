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
From NutFixed Require Import CheckerSnapshot FixedCSRWriteWidths FixedCSRWriterBindings.
Module FixedCSRWriter.
Module S := CheckerSnapshot.CheckerSnapshot.
Import FixedCSRWriterBindings.FixedCSRWriterBindings.
Definition live (s:Store.t) (x:id) := ~~is_zero (Store.acc x s).
Definition data (s:Store.t) (x:id) := low 64 (Store.acc x s).
Definition go s (xs:seq (id*id)) := all (fun p=>live s p.2) xs.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp S.table W.required.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma step x c y z : typed y -> typed z -> List.In (gate x c y z) lo_module_0_stmts ->
 data s x=if live s c then data s y else data s z.
Proof.
 move=> Y Z Incl.
 have A:=W.widths snap y 64 Y. have B:=W.widths snap z 64 Z.
 have [T Val]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ Incl) Logic.eq_refl.
 have Ty:TE.vtyp x te=Fuint 64 by cbn [L.type_of_fexpr] in T;rewrite T A B.
 rewrite -T Ty (value_mux64 (@Eref VarOrder.T c) (@Eref VarOrder.T y) (@Eref VarOrder.T z) s te A B) !value_ref in Val.
 unfold data,live. rewrite Val -!fit_uint_low fit_idempotent.
 by case:(is_zero _).
Qed.
Lemma chain xs v z : prepared xs v -> typed z ->
 (forall st,List.In st (gates xs v z) -> List.In st lo_module_0_stmts) ->
 data s (start xs v) = if go s xs then data s v else data s z.
Proof.
 elim:xs=>[|[x c] xs IH];first reflexivity.
 move/andP=> [Next Later] Z Mem.
 have E:=step x c (start xs v) z Next Z (Mem _ ltac:(by left)).
 have Tail:=IH Later Z ltac:(move=>st H;apply Mem;by right).
 rewrite /go in Tail |- *. cbn [start all snd] in E,Tail |- *.
 rewrite E Tail. by case:(live s c).
Qed.
Theorem selected k f : let b:=row k f in
 data s (entry b)=if go s (stages b) then data s (value b) else data s (previous k f).
Proof.
 move=> b. have [_ Check]:=andP (widths k).
 have [Z Ready]:=andP (N.all_list_member _ _ _ _ Check (listed f)).
 have Eq:=chain (stages b) (value b) (prior b) Ready Z (within k f).
 unfold b in *. by rewrite (previous_row k f) in Eq.
Qed.
Theorem enabled k :
 data s (root k) = if live s 11610%num then data s (entry (row k RCI)) else data s (old k).
Proof.
 have [/andP [Z Y] _]:=andP (widths k).
 exact (step (root k) 11610%num _ _ Y Z (member k _ ltac:(by left))).
Qed.
End Runtime.
Print Assumptions selected.
Print Assumptions enabled.
End FixedCSRWriter.
