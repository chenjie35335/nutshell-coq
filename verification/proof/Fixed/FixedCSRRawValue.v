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
From NutFixed Require Import CheckerSnapshot FixedCSRWidths FixedCSRGuards
 FixedCSRReadPorts FixedCSRBank FixedCSRRaw FixedCSRVendor.
Module FixedCSRRawValue.
Module S := CheckerSnapshot.CheckerSnapshot.
Module W := FixedCSRWidths.FixedCSRWidths.
Module G := FixedCSRGuards.FixedCSRGuards.
Module B := FixedCSRBank.FixedCSRBank.
Module R := FixedCSRRaw.FixedCSRRaw.
Module V := FixedCSRVendor.FixedCSRVendor.
Import FixedCSRReadPorts.FixedCSRReadPorts.
Definition wide f := R.head f ++ [::R.penult f].
Definition word r := if B.data r is B.Wire x then (x,64) \in W.required else false.
Lemma common f : map B.data (wide f) = map B.data (wide ReadRW).
Proof. by destruct f. Qed.
Lemma verified : all word (wide ReadRW).
Proof. vm_compute. reflexivity. Qed.
Lemma vendor f : B.data (R.last f) = B.Wire 21532%num.
Proof. by destruct f. Qed.
Lemma same f : map (fun r=>(B.tag r,B.data r)) (R.rows f) =
 map (fun r=>(B.tag r,B.data r)) (R.rows ReadRW).
Proof. by destruct f. Qed.
Lemma lookup_same (a:bits) xs ys :
 map (fun r=>(B.tag r,B.data r)) xs = map (fun r=>(B.tag r,B.data r)) ys ->
 B.lookup a xs = B.lookup a ys.
Proof.
 elim:xs ys=> [|x xs IH] [|y ys] //=. move=> H. injection H as Tags Data Rest.
 by rewrite Tags Data (IH ys Rest).
Qed.
Local Opaque lo_module_0_stmts S.table C.type_env TE.vtyp W.required R.head R.last R.penult.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma types f : List.Forall (V.typed te) (wide f).
Proof.
 apply List.Forall_forall. move=> r M.
 have In:List.In (B.data r) (map B.data (wide f)) := List.in_map _ _ _ M.
 rewrite common in In. have [q [Eq Incl]]:=proj1 (List.in_map_iff B.data (wide ReadRW) (B.data r)) In.
 have Wd:=N.all_list_member _ _ _ _ verified Incl.
 rewrite /V.typed /B.valid64 -Eq. unfold word in Wd. destruct (B.data q) as [x|w b]; last discriminate.
 exact (W.widths snap _ _ Wd).
Qed.
Theorem actual f : TE.vtyp (raw f) te = Fuint 64 /\
 Store.acc (raw f) s = B.pick s (B.lookup (Store.acc 19671%num s) (R.rows ReadRW)).
Proof.
 have [A Size]:=G.address snap.
 have [Ty Len]:=G.vendor snap.
 have Last:V.narrow te (R.last f) by rewrite /V.narrow vendor.
 have LenLast:V.vendor_size s (R.last f) by rewrite /V.vendor_size vendor.
 have Bound:=V.bind _ _ (R.small f) (R.member f).
 have [T Val]:=V.decode (S.nodes snap) _ (R.head f) (R.penult f) (R.last f) A Size Bound (types f) Last LenLast.
 fold (R.rows f) in T,Val. rewrite (R.ports f) in T Val.
 rewrite (lookup_same _ _ _ (same f)) in Val. exact (conj T Val).
Qed.
End Runtime.
Print Assumptions actual.
End FixedCSRRawValue.
