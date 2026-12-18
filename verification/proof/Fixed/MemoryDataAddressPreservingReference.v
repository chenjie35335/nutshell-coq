From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot
  MemoryDataRequest MemoryDataAddressTypes.
From NutFixed Require Import MemoryDataAddressReference.
Module MemoryDataAddressPreservingReference.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryDataAddressReference.MemoryDataAddressReference.
Fixpoint selected xs s base offset : Prop :=
 match xs with
 | [::] => False
 | x::tl => if is_zero (Store.acc (decode x) s) then selected tl s base offset else
      (is_zero (Store.acc (translation x) s) = true \/
       C.fit (Fuint 64) (Store.acc (translated x) s) = effective base offset) /\
      Store.acc (operand x) s = base /\ Store.acc 52564%num s = offset
 end.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma evaluate xs fallback :
 (forall v, List.In v (tree xs fallback) -> List.In v cone) ->
 (forall v, List.In v (fields xs) -> List.In v Types.targets) ->
 TE.vtyp fallback te = Fuint 64 ->
 TE.vtyp (first xs fallback) te = Fuint 64 /\
 forall base offset, selected xs s base offset -> Store.acc (first xs fallback) s = effective base offset.
Proof.
 elim: xs => [|x tl IH] All Fields Zero.
 - split; first exact Zero. by move=> a b [].
 - have [T R] := IH ltac:(move=> v M;apply All;do 5 right;exact M)
     ltac:(move=> v M;apply Fields;do 3 right;exact M) Zero.
   have [Tr Vr] := MemoryDataAddressReference.MemoryDataAddressReference.addition snap x (All _ ltac:(do 4 right;by left)) (All _ ltac:(do 3 right;by left))
     (Types.typed snap _ (Fields _ ltac:(by left))).
   have [Tm Vm] := MemoryDataAddressReference.MemoryDataAddressReference.choose snap (mux x) (translation x) (translated x) (raw x)
     (All _ ltac:(do 2 right;by left)) (Types.typed snap _ (Fields _ ltac:(right;by left))) Tr.
   have [Tb Vb] := MemoryDataAddressReference.MemoryDataAddressReference.linked snap (body x) (mux x) (All _ ltac:(right;by left)) Tm.
   have [Td Vd] := MemoryDataAddressReference.MemoryDataAddressReference.choose snap (dest x) (decode x) (body x) (first tl fallback)
     (All _ ltac:(by left)) Tb T.
   split; first exact Td.
   move=> a b. cbn [selected first]. rewrite Vd.
   case D:(is_zero (Store.acc (decode x) s)).
   + move=> Next. by rewrite (R a b Next) /effective fit_idempotent.
   + move=> [Translation [Base Off]]. rewrite Vb Vm.
     case Bare:(is_zero (Store.acc (translation x) s)).
     * by rewrite Vr Base Off /effective !fit_idempotent.
     * destruct Translation as [NoTranslation|Preserved].
       -- by rewrite Bare in NoTranslation.
       -- by rewrite !fit_idempotent Preserved.
Qed.
Lemma store a b : selected st s a b ->
 is_zero (Store.acc 11610%num s) = false -> Store.acc 13837%num s = effective a b.
Proof.
 move=> D V. have Z := Types.typed snap 41159%num ltac:(do 3 right;by left).
 have [T E] := evaluate st 41159%num ltac:(move=> v H;apply List.in_or_app;by left)
   ltac:(move=> v H;rewrite layout;apply List.in_or_app;right;apply List.in_or_app;by left) Z.
 exact (MemoryDataAddressReference.MemoryDataAddressReference.terminal snap 13837%num 41158%num 41160%num 41159%num a b ltac:(by left) ltac:(right;by left)
   T Z (E a b D) V).
Qed.
Lemma load a b : selected ld s a b ->
 is_zero (Store.acc 11610%num s) = false -> Store.acc 13840%num s = effective a b.
Proof.
 move=> D V. have Z := Types.typed snap 41156%num ltac:(do 4 right;by left).
 have [T E] := evaluate ld 41156%num ltac:(move=> v H;apply List.in_or_app;right;apply List.in_or_app;by left)
   ltac:(move=> v H;rewrite layout;apply List.in_or_app;right;apply List.in_or_app;by right) Z.
 exact (MemoryDataAddressReference.MemoryDataAddressReference.terminal snap 13840%num 41155%num 41157%num 41156%num a b ltac:(do 2 right;by left) ltac:(do 3 right;by left)
   T Z (E a b D) V).
Qed.
End Runtime.
Print Assumptions store.
Print Assumptions load.
End MemoryDataAddressPreservingReference.
