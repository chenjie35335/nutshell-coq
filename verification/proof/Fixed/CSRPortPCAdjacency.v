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
From NutFixed Require Import TLBExecution RFPortObservation RFPortJointPC RFPortProduct PCPortReference
 CSRPortModeTime CSRPortPCResolved CSRPortPCPulse CSRPortData.
Module CSRPortPCAdjacency.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Fixpoint pending (xs:seq Store.t) :=
 if xs is w::past then if fires w then next w past else pending past
 else PCPortReference.PCPortReference.boot.
Fixpoint adjacent (xs:seq Store.t):Prop :=
 if xs is w::past then (fires w=true -> pending past=head w) /\ adjacent past else True.
Fixpoint targets (xs:seq Store.t):Prop :=
 if xs is u::prior then
  (if prior is w::past then fires w=true -> control u w past else True) /\ targets prior
 else True.
Lemma step u w past :
 is_zero (Store.acc 10444%num u)=true ->
 ~~is_zero (Store.acc 11610%num u)=fires w ->
 earlier (w::past) -> expected (w::past)=Some (pending past) ->
 (fires w=true -> pending past=head w) -> (fires w=true -> control u w past) ->
 earlier (u::w::past) /\ expected (u::w::past)=Some (pending (w::past)).
Proof.
 move=> Run Pulse Past Value Next Correct.
 rewrite [earlier (u::_)]/earlier [expected (u::_)]/expected Run [pending (w::_)]/pending.
 case On:(is_zero (Store.acc 11610%num u));rewrite On in Pulse; rewrite -Pulse.
 - by split;first split.
 have Fired:fires w=true by rewrite -Pulse.
 split;last reflexivity. split;first exact Past. move=> _. split;last exact (Correct Fired).
 change (expected (w::past)=Some (head w)). by rewrite Value (Next Fired).
Qed.
Theorem chain choices inputs result initial xs states stores :
 generated_lo_run choices inputs=Some result ->
 RFObservation.logged choices initial xs states stores ->
 forall rest,samples inputs=cat xs rest ->
 adjacent stores -> targets stores ->
 earlier stores /\ (stores<>[::] -> expected stores=Some (pending (behead stores))).
Proof.
 move=> Run Log. induction Log as [|prefix previous prior i states st Log IH Eval Root].
 - move=> rest _ _ _. split;first done. by move=> Bad;case:Bad.
 move=> rest Split.
 rewrite -cats1 -catA in Split.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 have Rbit:=proj2 (CSRPortModeTime.CSRPortModeTime.sampled v prefix rest Run Split Eval).
 have Reset:=Logic.eq_trans Rbit (f_equal (fun n:nat=>n==0) (RFJointPC.length _ _ _ _ _ Log)).
 unfold CSRPortData.CSRPortData.active in Reset.
 change (adjacent (lane_store v::prior) -> targets (lane_store v::prior) ->
  earlier (lane_store v::prior) /\ (lane_store v::prior<>[::] ->
   expected (lane_store v::prior)=Some (pending prior))).
 destruct prior as [|w past].
 - move=> _ _. change (~~is_zero (Store.acc 10444%num (lane_store v))=true) in Reset. cbn [earlier expected].
   have Off:is_zero (Store.acc 10444%num (lane_store v))=false:=negbTE Reset.
   rewrite Off. split;first exact Logic.I. move=> _. reflexivity.
 move=> [_ A] [T B]. have [Old Code]:=IH (i::rest) Split A B.
 have [p [prev [j [wv [Tail [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Pulse:=proj1 (pulse wv v). rewrite -W in Pulse.
 have Cold:is_zero (Store.acc 10444%num (lane_store v))=true.
 { change (~~is_zero (Store.acc 10444%num (lane_store v))=false) in Reset. exact (negbFE Reset). }
 have [L R0]:=step _ _ _ Cold Pulse Old (Code ltac:(discriminate)) (proj1 A) T.
 by split.
Qed.
Print Assumptions chain.
End CSRPortPCAdjacency.
