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
From NutFixed Require Import TLBExecution RFPortObservation RFPortJointPC RFPortProduct
 CSRPortModeTime CSRPortPCResolved CSRPortPCPulse CSRPortData CSRPortPCAdjacency CSRPortPCResolvedViews CSRPortPCResolved77.
Module CSRPortPCProtocol.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortPCResolved.CSRPortPCResolved CSRPortPCPulse.CSRPortPCPulse CSRPortPCAdjacency.CSRPortPCAdjacency.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma peel choices initial xs states s stores :
 RFObservation.logged choices initial xs states (s::stores) ->
 exists prefix previous sample (view:edge_view choices (F.Cycle (size prefix)) previous sample states),
 RFObservation.logged choices initial prefix previous stores /\ s=lane_store view /\ xs=rcons prefix sample /\
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] 0%num [::] previous sample false=Some states.
Proof.
 move=> Log. remember (s::stores) as ss eqn:Eq in Log.
 destruct Log as [|p prev prior sample states st Log Eval Root];first discriminate Eq.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 injection Eq as Curr Past. subst prior. subst s.
 exists p,prev,sample,v. split;first exact Log.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 exact (conj Logic.eq_refl (conj Logic.eq_refl Eval)).
Qed.
Definition source choices inputs :=
 forall start xs final u w past rest,
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (u::w::past) ->
 adjacent past -> targets (w::past) ->
 fires w=true -> pending past=head w /\ (ordered (w::past) -> rest<>[::] -> control u w past).
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Hypothesis Source:source choices inputs.
Lemma previous start xs final stores:
 ProtocolRun.initial_run choices inputs start ->
 RFObservation.logged choices start xs final stores ->
 forall rest,samples inputs=cat xs rest ->
 adjacent (behead stores) /\ targets (behead stores) /\
 (rest<>[::] -> targets stores).
Proof.
 move=> Init Log. induction Log as [|prefix previous prior i states st Log IH Eval Root].
 - move=> rest _. exact (conj Logic.I (conj Logic.I (fun _=>Logic.I))).
 move=> rest Split. have Cut:samples inputs=cat prefix (i::rest) by rewrite Split -cats1 -catA.
 have [A [B T]]:=IH (i::rest) Cut. have Y:=T ltac:(discriminate).
 destruct prior as [|w past].
 - exact (conj Logic.I (conj Logic.I (fun _=>conj Logic.I Logic.I))).
 have Whole:=RFObservation.append _ _ _ _ _ _ _ _ Log Eval Root.
 have N:=Source _ _ _ _ _ _ _ Init Split Whole A Y.
 have Prior:adjacent (w::past):=conj (fun Live=>proj1 (N Live)) A.
 have [Old Eq]:=chain _ _ _ _ _ _ _ Run Log _ Cut Prior Y.
 split;first exact Prior. split;first exact Y. move=> Rest. split;last exact Y.
 move=> Live. refine (proj2 (N Live) _ Rest). split;first exact Old.
 change (expected (w::past)=Some (head w)).
 by rewrite (Eq ltac:(discriminate)) (proj1 (N Live)).
Qed.
Lemma prior start xs final u w past rest :
 ProtocolRun.initial_run choices inputs start ->
 samples inputs=cat xs rest ->
 RFObservation.logged choices start xs final (u::w::past) ->
 (is_zero (Store.acc 9959%num u)=false \/ ~~is_zero (Store.acc 11610%num u)=true) ->
 ordered (w::past).
Proof.
 move=> Init Split Log Active.
 have [A [B _]]:=previous _ _ _ _ Init Log _ Split.
 have [p [prev [i [uv [Tail [U [P _]]]]]]]:=peel _ _ _ _ _ _ Log.
 have [q [prev1 [j [wv [_ [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [Ref Dut]:=pulse wv uv. rewrite -U -W in Ref Dut.
 have Live:fires w=true.
 { case:Active=>[On|On];first by rewrite -Dut On. by rewrite -Ref On. }
 have Cut:samples inputs=cat p (i::rest) by rewrite Split P -cats1 -catA.
 have [E H]:=chain _ _ _ _ _ _ _ Run Tail _ Cut A B.
 split;first exact E.
 change (expected (w::past)=Some (head w)).
 by rewrite (H ltac:(discriminate)) (proj1 A Live).
Qed.
Theorem assertion77:
 lo_assert_backend_wbu_checker_checker_assert_10_77 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 apply (CSRPortPCResolved77.CSRPortPCResolved77.assertion77 _ _ _ Run).
 move=> start u w past Init Log On.
 exact (prior _ _ _ _ _ _ [::] Init (Logic.eq_sym (cats0 _)) Log (or_introl On)).
Qed.
Theorem traps:CSRPortModeTime.CSRPortModeTime.windows choices inputs (CSRPortPCResolvedViews.CSRPortPCResolvedViews.origin choices).
Proof.
 move=> start xs i0 i1 i2 rest older s0 s1 s2 v w u Init Split Trace EX Mid WB.
 move=> On _ middle past Log.
 refine (prior _ _ _ _ _ _ rest Init _ Log (or_intror On)).
 by rewrite Split -!cats1 -!catA.
Qed.
End Run.
Print Assumptions assertion77.
Print Assumptions traps.
End CSRPortPCProtocol.
