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
From NutFixed Require Import CheckerSnapshot FixedCSRGuards
 FixedCSRReadPorts FixedCSRBank FixedCSRMask FixedCSRConstants.
Module FixedCSRMaskValue.
Module S := CheckerSnapshot.CheckerSnapshot.
Module G := FixedCSRGuards.FixedCSRGuards.
Module B := FixedCSRBank.FixedCSRBank.
Module M := FixedCSRMask.FixedCSRMask.
Import FixedCSRReadPorts.FixedCSRReadPorts FixedCSRConstants.FixedCSRConstants.
Definition constant e :=
 match e with
 | Computed k=>C.fit (Fuint 64) (B.view Store.empty (expression k))
 | Immediate x=>zext (64-size x) x
 end.
Fixpoint lookup a (ys:seq (bits*source)) :=
 if ys is e::rest then if a == B.target e.1 then low 64 (constant e.2)
 else lookup a rest else B.zeros64.
Definition valid te (r:B.row) := B.valid64 te (B.body (B.data r)).
Local Opaque lo_module_0_stmts S.table C.type_env TE.vtyp entries M.rows.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma driver x k : List.In (@Snode VarOrder.T x (expression k)) lo_module_0_stmts ->
 TE.vtyp x te = Fuint 64 /\ Store.acc x s = constant (Computed k).
Proof.
 move=> Mem.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ Mem) ltac:(by destruct k).
 split; [rewrite T|rewrite V];by destruct k.
Qed.
Lemma columns xs ys a : consistent xs ys ->
 (forall st,List.In st (circuit xs ys) -> List.In st lo_module_0_stmts) ->
 List.Forall (valid te) xs /\ B.pick s (B.lookup a xs) = lookup a ys.
Proof.
 elim:xs ys=> [|r rs IH] [|[tag src] es]; try discriminate.
 - move=> _ _. split; [constructor|reflexivity].
 cbn [consistent]. move/andP=> [Here Tail] Mem.
 have [Types Value]:=IH es Tail ltac:(move=>st H; apply Mem;cbn [circuit snd];destruct (B.data r),src;first [exact H|right;exact H]).
 unfold aligned in Here. move/andP:Here=> [/eqP Tag Ok].
 have Cell:valid te r /\ B.field_val s (B.data r) = constant src.
 { unfold valid, B.valid64. cbn [circuit snd] in Mem.
   destruct (B.data r) as [x|w b]; destruct src as [k|y];try discriminate.
   - exact (driver x k (Mem _ ltac:(by left))).
   - move/andP:Ok=> [/eqP -> /eqP ->]. by split. }
 split; first by constructor;[exact (proj1 Cell)|exact Types].
 cbn [B.lookup lookup snd fst]. cbn [fst] in Tag. rewrite Tag. case:(_ == _); last exact Value.
 cbn [B.pick]. by rewrite (proj2 Cell).
Qed.
Theorem actual f : TE.vtyp (mask f) te = Fuint 64 /\
 Store.acc (mask f) s = lookup (Store.acc 19671%num s) entries.
Proof.
 have [A Size]:=G.address snap.
 have [Types Eq]:=columns _ _ (Store.acc 19671%num s) (matches f) (member f).
 have [T V]:=B.decode (S.nodes snap) _ _ A Size (M.small f) (M.member f) Types.
 rewrite (M.ports f) in T V. rewrite Eq in V. exact (conj T V).
Qed.
End Runtime.
Print Assumptions actual.
End FixedCSRMaskValue.
