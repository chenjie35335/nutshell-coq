From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortPCFetchCells CSRPortPCFetchFrontier
 CSRPortPCFIFO FetchQueueRingAlgebra.
Module CSRPortPCFetchStep.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortPCFetchCells.CSRPortPCFetchCells CSRPortPCFIFO.CSRPortPCFIFO
 FetchQueueRingAlgebra.FetchQueueRingAlgebra CSRPortPCFetchFrontier.CSRPortPCFetchFrontier.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base R.eval_module.
Lemma bound reset flush h e:pointer_next reset flush h e<4.
Proof.
 unfold pointer_next. case:(reset||flush);first reflexivity.
 apply/ltP. apply Nat.mod_upper_bound. discriminate.
Qed.
Lemma cold_start {choices p0 prev i0 s0} (v:edge_view choices p0 prev i0 s0) sample:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true=Some prev ->
 position (lane_store v) 0 0 false.
Proof.
 move=> Init.
 have Blank b:Store.acc (reg b) (lane_store v)=zeros (width b).
 { have [st [Root W]]:=initial _ _ _ b Init. by rewrite (carry v _ _ Root) W. }
 exact (conj Logic.eq_refl (conj Logic.eq_refl (conj (Blank Put) (conj (Blank Take) (Blank Full))))).
Qed.
Section Pair.
Context {choices p0 p1 prev i0 s0 i1 s1}
 (v:edge_view choices p0 prev i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Local Notation te:=(view_types v).
Lemma driver b n z value:
 body b=@Emux VarOrder.T (@Eref VarOrder.T 81614%num)
  (@Econst VarOrder.T (Fuint n) (zeros n)) (@Eref VarOrder.T z) ->
 n=width b ->TE.vtyp z te=Fuint n -> Store.acc z x=value ->size value=n ->
 Store.acc 2%num x=[::cold x] ->
 Store.acc (reg b) y=(if cold x then zeros n else value).
Proof.
 move=> Body Width Ty V Size Reset.
 have R:Store.acc 81614%num x=[::cold x].
 { have Eq:Store.acc 81614%num x=C.fit (Fuint 1) (Store.acc 2%num x):=path_value (ActualEdgeSnapshot.snap v) _ _ _ _ p81614.
   by rewrite Eq Reset;case:(cold x). }
 rewrite (carry w _ _ (view_root v)) (next v) Body -Width value_mux value_literal !value_ref R.
 cbn [L.type_of_fexpr]. rewrite Ty V size_zeros Nat.max_id subnn !zext0.
 case:(cold x);apply fit_at_width;[exact (size_zeros _)|exact Size].
Qed.
Theorem step h t b:
 Store.acc 2%num x=[::cold x] -> position x h t b ->
 position y (pointer_next (cold x) (clear x) h (enq x))
 (pointer_next (cold x) (clear x) t (deq x)) (full_next (cold x) (clear x) b (enq x) (deq x)).
Proof.
 move=> R At. have [_ [P [Q [[A J] [[B K] [D U]]]]]]:=controls v _ _ _ At.
 have Pos:=driver Put 2 82730%num _ Logic.eq_refl Logic.eq_refl A J (size_from_nat _ _) R.
 have Tail:=driver Take 2 82728%num _ Logic.eq_refl Logic.eq_refl B K (size_from_nat _ _) R.
 have Flag:=driver Full 1 82726%num _ Logic.eq_refl Logic.eq_refl D U Logic.eq_refl R.
 split;first apply bound. split;first apply bound.
 cbn [reg] in Pos,Tail,Flag.
 rewrite P Q Pos Tail Flag. by case:(cold x);repeat split.
Qed.
End Pair.
Print Assumptions step.
End CSRPortPCFetchStep.
