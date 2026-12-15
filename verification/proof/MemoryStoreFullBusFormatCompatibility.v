From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Seqs.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryStoreFormatData MemoryStoreFormatProjection ParameterizedRFTransitionCone.
Module MemoryStoreFullBusFormatCompatibility.
Module D:=DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.
Module M:=MemoryStoreFormatProjection.MemoryStoreFormatProjection.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module C:=LoCircuit.LoCircuit.
Definition reference_format(a b:bool)word:=match a,b with
 |true,true=>C.fit(Fuint 64)word
 |true,false=>C.fit(Fuint 64)(zext 48(extract 15 0(C.fit(Fuint 64)word)))
 |false,true=>C.fit(Fuint 64)(zext 32(extract 31 0(C.fit(Fuint 64)word)))
 |false,false=>C.fit(Fuint 64)(zext 56(extract 7 0(C.fit(Fuint 64)word)))end.
Definition compatible(a b:bool)word:Prop:=
 a&&b=true \/extract(if b then 31 else if a then 15 else 7)0 word=zeros(if b then 32 else if a then 16 else 8).
Lemma duplicate_padded_requires_zero n piece tail padding:
 size piece=n ->piece++(piece++tail)=zext padding piece ->piece=zeros n.
Proof.
 move=>Width Equal. unfold zext in Equal.
 have Rest:piece++tail=zeros padding.
 { exact(@catsl_inj bool piece (piece++tail)(zeros padding)Equal). }
 have Low:=f_equal(low n)Rest.
 by rewrite(@low_size_cat n piece tail Width)low_zeros in Low.
Qed.
Lemma extract_fit hi word:hi+1<=64 ->extract hi 0(C.fit(Fuint 64)word)=extract hi 0 word.
Proof. move=>Bound. by rewrite !M.extract_low P.fit_uint_low(low_low _ Bound). Qed.
Lemma repeat8_width piece n:size piece=n ->size(D.repeat8 piece)= 8*n.
Proof. move=>Width. rewrite /D.repeat8 /D.repeat4 /D.repeat2 !size_cat Width. by rewrite !mulSn ?mul0n ?addn0 ?addnA. Qed.
Lemma repeat4_width piece n:size piece=n ->size(D.repeat4 piece)= 4*n.
Proof. move=>Width. rewrite /D.repeat4 /D.repeat2 !size_cat Width. by rewrite !mulSn ?mul0n ?addn0 ?addnA. Qed.
Lemma repeat2_width piece n:size piece=n ->size(D.repeat2 piece)= 2*n.
Proof. move=>Width. rewrite /D.repeat2 size_cat Width. by rewrite !mulSn ?mul0n ?addn0 ?addnA. Qed.
Lemma padding_width piece n pad:size piece=n ->size(zext pad piece)=pad+n.
Proof. move=>Width. by rewrite size_zext Width addnC. Qed.
Lemma repeat8_split piece:D.repeat8 piece=piece ++ piece ++ piece ++ piece ++ piece ++ piece ++ piece ++ piece.
Proof. by rewrite /D.repeat8 /D.repeat4 /D.repeat2 -!catA. Qed.
Lemma repeat4_split piece:D.repeat4 piece=piece ++ piece ++ piece ++ piece.
Proof. by rewrite /D.repeat4 /D.repeat2 -!catA. Qed.
Lemma repeat2_split piece:D.repeat2 piece=piece ++ piece.
Proof. reflexivity. Qed.
Lemma byte_iff source:
 D.format false false source=reference_format false false source <->extract 7 0 source=zeros 8.
Proof.
 rewrite M.format_selected /M.selected /reference_format.
 rewrite(extract_fit 7 source(erefl true)).
 have WR:size(D.repeat8(extract 7 0 source))= 64.
 { exact(repeat8_width (extract 7 0 source) 8 (size_extract 7 0 source)). }
 have WZ:size(zext 56(extract 7 0 source))= 64 := padding_width (extract 7 0 source) 8 56 (size_extract 7 0 source).
 rewrite(P.fit_at_width 64 _ WR)(P.fit_at_width 64 _ WZ).
 split.
 - move=>Equal. apply(duplicate_padded_requires_zero 8(extract 7 0 source)((extract 7 0 source) ++ (extract 7 0 source) ++ (extract 7 0 source) ++ (extract 7 0 source) ++ (extract 7 0 source) ++ (extract 7 0 source))56(size_extract 7 0 source)).
   rewrite repeat8_split in Equal. exact Equal.
 - move=>Zero. rewrite Zero. vm_compute;reflexivity.
Qed.
Lemma half_iff source:
 D.format true false source=reference_format true false source <->extract 15 0 source=zeros 16.
Proof.
 rewrite M.format_selected /M.selected /reference_format.
 rewrite(extract_fit 15 source(erefl true)).
 have WR:size(D.repeat4(extract 15 0 source))= 64.
 { exact(repeat4_width (extract 15 0 source) 16 (size_extract 15 0 source)). }
 have WZ:size(zext 48(extract 15 0 source))= 64 := padding_width (extract 15 0 source) 16 48 (size_extract 15 0 source).
 rewrite(P.fit_at_width 64 _ WR)(P.fit_at_width 64 _ WZ).
 split.
 - move=>Equal. apply(duplicate_padded_requires_zero 16(extract 15 0 source)((extract 15 0 source) ++ (extract 15 0 source))48(size_extract 15 0 source)).
   rewrite repeat4_split in Equal. exact Equal.
 - move=>Zero. rewrite Zero. vm_compute;reflexivity.
Qed.
Lemma word_iff source:
 D.format false true source=reference_format false true source <->extract 31 0 source=zeros 32.
Proof.
 rewrite M.format_selected /M.selected /reference_format.
 rewrite(extract_fit 31 source(erefl true)).
 have WR:size(D.repeat2(extract 31 0 source))= 64.
 { exact(repeat2_width (extract 31 0 source) 32 (size_extract 31 0 source)). }
 have WZ:size(zext 32(extract 31 0 source))= 64 := padding_width (extract 31 0 source) 32 32 (size_extract 31 0 source).
 rewrite(P.fit_at_width 64 _ WR)(P.fit_at_width 64 _ WZ).
 split.
 - move=>Equal. apply(duplicate_padded_requires_zero 32(extract 31 0 source)([::])32(size_extract 31 0 source)).
   rewrite repeat2_split in Equal. rewrite cats0. exact Equal.
 - move=>Zero. rewrite Zero. vm_compute;reflexivity.
Qed.
Theorem format_iff a b word:D.format a b word=reference_format a b word <->compatible a b word.
Proof.
 destruct a,b;cbn[compatible].
 - rewrite M.format_selected /M.selected /reference_format. split;[move=>_;left;reflexivity|move=>_;reflexivity].
 - rewrite half_iff. split;[move=>Low;right;exact Low|move=>[Bad|Low];[discriminate Bad|exact Low]].
 - rewrite word_iff. split;[move=>Low;right;exact Low|move=>[Bad|Low];[discriminate Bad|exact Low]].
 - rewrite byte_iff. split;[move=>Low;right;exact Low|move=>[Bad|Low];[discriminate Bad|exact Low]].
Qed.
End MemoryStoreFullBusFormatCompatibility.
Print Assumptions MemoryStoreFullBusFormatCompatibility.format_iff.
