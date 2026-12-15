From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTMemoryStoreFormatData DUTMemoryStoreDoubleDataFacts ALUWritebackPipelineContracts ParameterizedRFTransitionCone.
Module MemoryStoreFormatProjection.


Definition selected(a b:bool)word:=
 if b then(if a then LoCircuit.LoCircuit.fit(Fuint 64)word else LoCircuit.LoCircuit.fit(Fuint 64)(NutProof.DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.repeat2(extract 31 0 word)))
 else(if a then LoCircuit.LoCircuit.fit(Fuint 64)(NutProof.DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.repeat4(extract 15 0 word))else LoCircuit.LoCircuit.fit(Fuint 64)(NutProof.DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.repeat8(extract 7 0 word))).
Lemma right_zero word:orB(LoCircuit.LoCircuit.fit(Fuint 64)word)(zeros 64)=LoCircuit.LoCircuit.fit(Fuint 64)word.
Proof. have W:size(LoCircuit.LoCircuit.fit(Fuint 64)word)=64 by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. have Z:=orB0(LoCircuit.LoCircuit.fit(Fuint 64)word). rewrite W in Z. exact Z. Qed.
Lemma format_selected a b word:NutProof.DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.format a b word=selected a b word.
Proof.
 destruct a,b;rewrite /NutProof.DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.format /selected;cbn [negb andb];
 repeat first[rewrite DUTMemoryStoreDoubleDataFacts.DUTMemoryStoreDoubleDataFacts.or_zero_fit|rewrite right_zero|rewrite ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent];reflexivity.
Qed.

Lemma extract_low hi word:extract hi 0 word=low(hi+1)word.
Proof. unfold extract. rewrite subn0. rewrite -{1}(size_low(hi+1)word). exact(high_size _). Qed.
Lemma repeat2_low n word:size word=n ->low n(NutProof.DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.repeat2 word)=word.
Proof. move=>Width. exact(@low_size_cat n word word Width). Qed.
Lemma repeat4_low n word:size word=n ->low n(NutProof.DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.repeat4 word)=word.
Proof. move=>Width. rewrite /NutProof.DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.repeat4 /NutProof.DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.repeat2 -!catA. exact(@low_size_cat n word _ Width). Qed.
Lemma repeat8_low n word:size word=n ->low n(NutProof.DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.repeat8 word)=word.
Proof. move=>Width. rewrite /NutProof.DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.repeat8 /NutProof.DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.repeat4 /NutProof.DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.repeat2 -!catA. exact(@low_size_cat n word _ Width). Qed.
Definition width(a b:bool):nat:=if b then(if a then 64 else 32)else(if a then 16 else 8).
Theorem low_format a b word:low(width a b)(NutProof.DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.format a b word)=low(width a b)word.
Proof.
 rewrite format_selected. destruct a,b;cbn [width selected].
 - by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (leqnn 64)).
 - rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:16<=64))(repeat4_low 16 _ (size_extract 15 0 _))extract_low. reflexivity.
 - rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:32<=64))(repeat2_low 32 _ (size_extract 31 0 _))extract_low. reflexivity.
 - rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:8<=64))(repeat8_low 8 _ (size_extract 7 0 _))extract_low. reflexivity.
Qed.
Print Assumptions low_format.
Theorem idle_low_data {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)a b:
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 3 ->
 Store.acc 45253%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b] ->
 low(width a b)(Store.acc 95%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=
 low(width a b)(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 7572%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof. move=>Idle Size. by rewrite(NutProof.DUTMemoryStoreFormatData.DUTMemoryStoreFormatData.idle_format_data view a b Idle Size)low_format. Qed.
Print Assumptions idle_low_data.
End MemoryStoreFormatProjection.
