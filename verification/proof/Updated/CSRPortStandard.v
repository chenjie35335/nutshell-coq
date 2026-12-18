From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require DecoderMaskProjection.
From NutUpdated Require Import DUTAdd64Cone CSRPortOwnerFlow CSRPortDecode CSRPortALU CSRPortData.
From NutUpdated Require Import CSRPortInverse CSRPortPriority CSRPortOpcode.
Module CSRPortStandard.
Import CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode CSRPortPriority.CSRPortPriority.
Definition custom word := from_nat 64 107 = low 64 (andB word mask64).
Lemma split_tag k : List.In k CSRPortInverse.CSRPortInverse.tags -> from_nat 64 k = from_nat 64 107 \/ exists f,from_nat 64 k = from_nat 64 (115 + 4096*f3 f).
Proof.
 move=> [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; first by left.
 all:right.
 - exists RW. vm_compute. reflexivity.
 - exists RS. vm_compute. reflexivity.
 - exists RC. vm_compute. reflexivity.
 - exists RWI. vm_compute. reflexivity.
 - exists RSI. vm_compute. reflexivity.
 - exists RCI. vm_compute. reflexivity.
Qed.
Theorem standard word :
 CSRPortInverse.CSRPortInverse.decoded word ->
 custom word \/ exists f, opcode (instruction (C.fit (Fuint 64) word)) = literal32 f.
Proof.
 move=> [k [Tag Eq]].
 case:(split_tag k Tag)=> [K|[f K]].
 - left. rewrite K in Eq. exact Eq.
 right. exists f. rewrite K in Eq.
 have Instruction:instruction (C.fit (Fuint 64) word) = instruction word.
 { unfold instruction. rewrite !Flow.bottom !dut_fit_uint_low (low_low _ (Logic.eq_refl true : 32 <= 64)).
   reflexivity. }
 rewrite Instruction. apply (CSRPortOpcode.CSRPortOpcode.decode f word). apply/eqP. exact Eq.
Qed.
Print Assumptions standard.
End CSRPortStandard.
