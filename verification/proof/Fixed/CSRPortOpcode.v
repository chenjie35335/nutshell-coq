From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require DecoderMaskProjection.
From NutFixed Require Import DUTAdd64Cone CSRPortOwnerFlow CSRPortDecode CSRPortALU CSRPortData.
Module CSRPortOpcode.
Import CSRPortDecode.CSRPortDecode CSRPortData.CSRPortData CSRPortALU.CSRPortALU.
Module Flow := CSRPortOwnerFlow.CSRPortOwnerFlow.
Export SharedCircuitAliases.ExportCircuit.
Inductive form := RW | RS | RC | RWI | RSI | RCI.
Definition f3 f := match f with RW=>1|RS=>2|RC=>3|RWI=>5|RSI=>6|RCI=>7 end.
(* Same mask and literal convention as CSRRegisterSourceKindDecode.
   The projection below adapts CSRReadOnlyReferenceDecodeMath to all six forms. *)
Definition literal32 f := from_nat 32 (115+4096*f3 f).
Definition pattern f word :=
 (from_nat 64 (115+4096*f3 f) == low 64 (andB word (from_nat 64 28799))) = true.
Definition instruction word := C.fit (Fuint 32) (extract 31 0 word).
Lemma decode f word : pattern f word -> opcode (instruction word) = literal32 f.
Proof.
 move=> /eqP Pattern. have Project := f_equal (low 32) Pattern.
 have K : low 32 (from_nat 64 (115 + 4096 * f3 f)) = literal32 f by destruct f; vm_compute; reflexivity.
 have M : low 32 (from_nat 64 28799) = from_nat 32 28799 by vm_compute.
 rewrite K (low_low _ (Logic.eq_refl true : 32<=64))
   DecoderMaskProjection.DecoderMaskProjection.low_andB M in Project.
 have Word : instruction word = low 32 word.
 { unfold instruction. rewrite Flow.bottom dut_fit_uint_low. exact (low_low _ (leqnn 32)). }
 rewrite Word.
 change (C.fit (Fuint 32) (andB (zext 0 (low 32 word)) (from_nat 32 28799)) = literal32 f).
 rewrite zext0 -Project. apply dut_fit_at_width. exact (size_from_nat 32 (115+4096*f3 f)).
Qed.
Lemma not_nop f word : opcode word = literal32 f -> word <> from_nat 32 19.
Proof. move=> H E. rewrite E in H. destruct f; vm_compute in H; discriminate. Qed.
Definition group op word := match op with
 | RW => testL 32 13 (from_nat 13 4211) word
 | RS => testL 32 14 (from_nat 14 8307) word
 | RC => testL 32 14 (from_nat 14 12403) word
 | RWI => testL 32 15 (from_nat 15 20595) word
 | RSI => testL 32 15 (from_nat 15 24691) word
 | RCI => testL 32 15 (from_nat 15 28787) word
 end.
Definition same a b := f3 a == f3 b.
Lemma onehot a b : group a (literal32 b) = same a b.
Proof. destruct a,b; vm_compute; reflexivity. Qed.
Definition reference_gate f := match f with
 | RW => (30588%num)
 | RS => (28418%num)
 | RC => (26247%num)
 | RWI => (24051%num)
 | RSI => (21887%num)
 | RCI => (19553%num)
 end.
Lemma control s f : operands s ->
 active s (reference_gate f) = group f (opcode (Store.acc 19145%num s)).
Proof.
 move=> [_ [_ [_ [_ [_ [_ [_ [A [B [D [E [F G]]]]]]]]]]]].
 destruct f; rewrite /active /reference_gate; [rewrite G|rewrite F|rewrite E|rewrite D|rewrite B|rewrite A]; reflexivity.
Qed.
Definition drive f s := match f with
 | RW => op0 s
 | RS => op1 s
 | RC => op2 s
 | RWI => op3 s
 | RSI => op4 s
 | RCI => op5 s
 end.
Definition incoming f x y := match f with
 | RW => Store.acc 76039%num x = Store.acc 30773%num y
 | RS => Store.acc 76039%num x = Store.acc 30773%num y /\ Store.acc 76944%num x = Store.acc 45407%num y
 | RC => Store.acc 76039%num x = Store.acc 30773%num y /\ Store.acc 76944%num x = Store.acc 46612%num y
 | RWI => immediate (Store.acc 76035%num x) = Store.acc 26367%num y
 | RSI => immediate (Store.acc 76035%num x) = Store.acc 26367%num y /\ Store.acc 76944%num x = Store.acc 47823%num y
 | RCI => immediate (Store.acc 76035%num x) = Store.acc 26367%num y /\ Store.acc 76944%num x = Store.acc 49028%num y
 end.
Lemma request f x y : Store.acc 76037%num x = from_nat 7 (f3 f) ->
 incoming f x y -> ex_request x = drive f y.
Proof.
 rewrite /ex_request. move=> ->. destruct f; cbn [incoming drive f3].
 - move=> ->. reflexivity.
 - move=> [-> ->]. reflexivity.
 - move=> [-> ->]. reflexivity.
 - move=> ->. reflexivity.
 - move=> [-> ->]. reflexivity.
 - move=> [-> ->]. reflexivity.
Qed.
Print Assumptions decode.
Print Assumptions request.
End CSRPortOpcode.
