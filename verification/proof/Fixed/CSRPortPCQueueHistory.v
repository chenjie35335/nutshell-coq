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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation RFPortProduct
 CSRPortPCQueueCells CSRPortPCQueueCurrent CSRPortPCQueueRead CSRPortPCFIFO
 CSRPortHistoryExtras PCPortQueue QueueRingWrittenAlgebra.
Module CSRPortPCQueueHistory.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortPCQueueCells.CSRPortPCQueueCells CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCQueueRead.CSRPortPCQueueRead.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma transition {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1) b p fire :
 typed (view_types v) (lane_store v) (mux b) 2
   (from_nat 2 (if clear (lane_store v) then 0 else Nat.modulo (p+delta fire) 4)) ->
 Store.acc (reg b) (lane_store w)=from_nat 2 (after (lane_store v) p fire).
Proof.
 move=> [T V].
 rewrite (carry w b _ (view_root v)) (next v b) /body /ref value_mux value_literal !value_ref.
 cbn [L.type_of_fexpr width]. rewrite T V /after /QueueRingWrittenAlgebra.pointer_next /cold.
 case:(is_zero (Store.acc 2%num (lane_store v)));last reflexivity.
 change (C.fit (Fuint 2) (zext 0 (from_nat 2 (if clear (lane_store v) then 0 else Nat.modulo (p+delta fire) 4)))=
  from_nat 2 (if clear (lane_store v) then 0 else Nat.modulo (p+delta fire) 4)).
 rewrite zext0. apply fit_at_width. apply size_from_nat.
Qed.
Lemma origin {choices phase init start sample states} (v:edge_view choices phase start sample states):
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 at_pointer (lane_store v) 0 0.
Proof.
 move=> Init.
 have [a [A R0]]:=initial _ _ _ Rear Init.
 have [b [B F0]]:=initial _ _ _ Front Init.
 split;first reflexivity. split;first reflexivity.
 split;[exact (Logic.eq_trans (carry v Rear a A) R0)|exact (Logic.eq_trans (carry v Front b B) F0)].
Qed.
Theorem actual choices init start xs final past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final past ->
 forall phase sample states (w:edge_view choices phase final sample states),
 exists h t,at_pointer (lane_store w) h t /\ CSRPortPCFIFO.CSRPortPCFIFO.state past h t.
Proof.
 move=> Init Log. induction Log as [|p prev old i states st Tail IH Eval Root].
 - move=> phase sample states w. exists 0,0. split;first exact (origin w Init).
   exact (conj Logic.eq_refl (conj Logic.eq_refl Logic.eq_refl)).
 move=> phase sample final w.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 have [h [t [At Old]]]:=IH _ _ _ v.
 have [V [W D]]:=CSRPortPCQueueCurrent.CSRPortPCQueueCurrent.controls
   (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) _ _ At.
 have A:=advance (lane_store v) _ _ _ Old V.
 exists (after (lane_store v) h (push (lane_store v))),(after (lane_store v) t (pop (lane_store v))).
 split;last exact A.
 exact (conj (proj1 A) (conj (proj1 (proj2 A)) (conj
   (transition v w Rear h (push (lane_store v)) W) (transition v w Front t (pop (lane_store v)) D)))).
Qed.
Theorem issue choices init start xs final s past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (s::past) ->
 is_zero (Store.acc 8924%num s)=false ->
 exists f packet, Store.acc 312%num s=PCPortQueue.PCPortQueue.index f /\
    walk past=Some(packet,true)::behead (walk past) /\ RFCSRPush.written f past=Some(packet,true).
Proof.
 move=> Init Log Pop.
 have [p [prev [i [v [Tail [Q _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log. subst s.
 have [h [t [At St]]]:=actual _ _ _ _ _ _ Init Tail _ _ _ v.
 have [V _]:=CSRPortPCQueueCurrent.CSRPortPCQueueCurrent.controls (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) _ _ At.
 have On:pop (lane_store v)=true by rewrite /pop Pop.
 have [packet [Front0 Written]]:=CSRPortPCFIFO.CSRPortPCFIFO.selected _ _ _ _ St V On.
 exists (slot_of t),packet. split;last exact (conj Front0 Written).
 have [_ [T [_ Tail0]]]:=At. by rewrite Tail0 (member_slot _ T).
Qed.
Print Assumptions actual.
Print Assumptions issue.
End CSRPortPCQueueHistory.
