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
From NutFixed Require Import MemoryDataAddressReference MemoryDataAddress MemoryDataAddressRoute.
Module MemoryPayloadAddress.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 MemoryDataAddressReference.MemoryDataAddressReference.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Definition rows (read:bool):=if read then ld else st.
Fixpoint first_hit (xs:seq lane) s:option lane :=
 match xs with
 | [::]=>None
 | x::tl=>if is_zero (Store.acc (decode x) s) then first_hit tl s else Some x
 end.
Definition operands r s:=effective (Store.acc (operand r) s) (Store.acc 52564%num s).
Definition chosen r s:=
 if is_zero (Store.acc (translation r) s) then operands r s
 else C.fit (Fuint 64) (Store.acc (translated r) s).
Definition report word:=MemoryDataAddressRoute.MemoryDataAddressRoute.address_format (C.fit (Fuint 39) word).
(* The monitor samples before EmbeddedTLB.  When translation is selected,
   only the resulting address matters, including a coincident mapping. *)
Definition comparable r s:Prop:=
 if is_zero (Store.acc (translation r) s)
 then MemoryCanonicalAddress39.canonical (operands r s)
 else report (operands r s)=C.fit (Fuint 64) (Store.acc (translated r) s).
Lemma adequate r s:comparable r s -> report (operands r s)=chosen r s.
Proof.
 unfold comparable,chosen,report. case:(is_zero _);last by [].
 exact (MemoryCanonicalAddress39.format_roundtrip _).
Qed.
Lemma fitted r s:C.fit (Fuint 64) (chosen r s)=chosen r s.
Proof. unfold chosen,operands,effective. by case:(is_zero _);rewrite fit_idempotent. Qed.
Section Runtime.
Context {choices phase states state te} (snap : S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma evaluate xs fallback :
 (forall v, List.In v (tree xs fallback) -> List.In v cone) ->
 (forall v, List.In v (fields xs) -> List.In v Types.targets) ->
 TE.vtyp fallback te = Fuint 64 ->
 TE.vtyp (first xs fallback) te = Fuint 64 /\
 forall r, first_hit xs s = Some r -> Store.acc (first xs fallback) s = chosen r s.
Proof.
 elim: xs => [|x tl IH] All Fields Zero.
 - split; first exact Zero. by move=> r [].
 - have [T R] := IH ltac:(move=> v M;apply All;do 5 right;exact M)
     ltac:(move=> v M;apply Fields;do 3 right;exact M) Zero.
   have [Tr Vr] := addition snap x (All _ ltac:(do 4 right;by left)) (All _ ltac:(do 3 right;by left))
     (Types.typed snap _ (Fields _ ltac:(by left))).
   have [Tm Vm] := choose snap (mux x) (translation x) (translated x) (raw x)
     (All _ ltac:(do 2 right;by left)) (Types.typed snap _ (Fields _ ltac:(right;by left))) Tr.
   have [Tb Vb] := linked snap (body x) (mux x) (All _ ltac:(right;by left)) Tm.
   have [Td Vd] := choose snap (dest x) (decode x) (body x) (first tl fallback)
     (All _ ltac:(by left)) Tb T.
   split; first exact Td.
   move=> r. cbn [first_hit first]. rewrite Vd.
   case D:(is_zero (Store.acc (decode x) s)).
   + move=> Next. by rewrite (R r Next) fitted.
   + move=> E. injection E as Eq. subst r.
     rewrite Vb Vm Vr /chosen /operands /effective.
     by case:(is_zero (Store.acc (translation x) s));rewrite !fit_idempotent.
Qed.
Lemma terminal v top live zero r :
 List.In (mux_node top 11610%num live zero) ends -> List.In (alias v top) ends ->
 TE.vtyp live te = Fuint 64 -> TE.vtyp zero te = Fuint 64 ->
 Store.acc live s = chosen r s -> is_zero (Store.acc 11610%num s) = false ->
 Store.acc v s = chosen r s.
Proof.
 move=> M A T Z E Valid.
 have Tail st0 : List.In st0 ends -> List.In st0 cone.
 { move=> H. do 2 (apply List.in_or_app;right). exact H. }
 have [T1 V] := choose snap top 11610%num live zero (Tail _ M) T Z.
 have [_ W] := linked snap v top (Tail _ A) T1.
 by rewrite W V Valid E !fitted.
Qed.
Lemma store r : first_hit st s = Some r ->
 is_zero (Store.acc 11610%num s) = false -> Store.acc 13837%num s = chosen r s.
Proof.
 move=> D V. have Z := Types.typed snap 41159%num ltac:(do 3 right;by left).
 have [T E] := evaluate st 41159%num ltac:(move=> v H;apply List.in_or_app;by left)
   ltac:(move=> v H;rewrite layout;apply List.in_or_app;right;apply List.in_or_app;by left) Z.
 exact (terminal 13837%num 41158%num 41160%num 41159%num r ltac:(by left) ltac:(right;by left)
   T Z (E r D) V).
Qed.
Lemma load r : first_hit ld s = Some r ->
 is_zero (Store.acc 11610%num s) = false -> Store.acc 13840%num s = chosen r s.
Proof.
 move=> D V. have Z := Types.typed snap 41156%num ltac:(do 4 right;by left).
 have [T E] := evaluate ld 41156%num ltac:(move=> v H;apply List.in_or_app;right;apply List.in_or_app;by left)
   ltac:(move=> v H;rewrite layout;apply List.in_or_app;right;apply List.in_or_app;by right) Z.
 exact (terminal 13840%num 41155%num 41157%num 41156%num r ltac:(do 2 right;by left) ltac:(do 3 right;by left)
   T Z (E r D) V).
Qed.
Theorem actual (read:bool) r:first_hit (rows read) s=Some r ->
 is_zero (Store.acc 11610%num s)=false ->
 Store.acc (if read then 13840%num else 13837%num) s=chosen r s.
Proof. destruct read;[exact (load r)|exact (store r)]. Qed.
End Runtime.
Print Assumptions actual.
Print Assumptions adequate.
End MemoryPayloadAddress.
