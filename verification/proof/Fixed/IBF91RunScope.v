From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone
 ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerSnapshot
 CheckerWiring ForwardNodes ActualEdgeSnapshot FetchQueueOutputs CSRPortPCFetchFrontier
 CSRPortPCFetchCells CSRPortPCIBFRegister CSRPortIFUTagWalk CSRPortPCProtocol CSRPortPCResolved77
 RFPortObservation CSRPortLog IBF91Cone IBF91Observation IBF91Protocol.
Module IBF91RunScope.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 ProtocolRun ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
(* The sampled FIFO entry must have either the cross-line jump tag
   or the sequential-fetch tag. A contemporaneous flush is not an
   assertion disable. An empty queue requires no tag. *)
Definition admissible x owner :=
 lsb (Store.acc 2%num x)=false ->
 CSRPortPCFetchFrontier.CSRPortPCFetchFrontier.entering x=true ->
 IBF91Cone.idle_or_extra x=true ->
 IBF91Cone.offset_six x=true ->
 IBF91Cone.ordinary32 x=true ->
 let tag:=CSRPortIFUTagWalk.CSRPortIFUTagWalk.payload owner in
 lsb (NBitsDef.extract 2 2 tag) || lsb (NBitsDef.extract 3 3 tag).
Definition supported choices inputs :=
 forall start final x past owner rest,
 initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) final (x::past) ->
 CSRPortIFUTagWalk.CSRPortIFUTagWalk.pending past=owner::rest ->
 admissible x owner.
(* At initialization there is no transition view. Use the same three
   inactive-self declarations and the checked FetchQueueOutputs circuit. *)
Section Initialization.
Import CSRPortPCFetchCells.CSRPortPCFetchCells.
Lemma start_zero choices inputs init st b:
 initial_run choices inputs init ->C.state_at [::] init=Some st ->
 Store.acc (reg b) (C.current_values st)=zeros (width b).
Proof.
 move=> Init At.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 have [s [Root [Current _]]]:=RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] 0%num
    [::] [::] (head (C.zero_sample lo_module_0_ports) (samples inputs)) init
    _ _ _ _ _ _ _ nutcore_top_lookup (declared b) Q Frame Init.
 rewrite At in Root. have E:=Some_inj Root. subst s. by destruct b.
Qed.
Import CSRPortPCFetchFrontier.CSRPortPCFetchFrontier.
Lemma initial_safe choices inputs init st:
 initial_run choices inputs init ->C.state_at [::] init=Some st ->
 IBF91Cone.protocol (C.current_values st)=true.
Proof.
 move=> Init At.
 have [s [te Snap]]:=S.evaluated _ _ _ _ _ _ Init.
 have Root:=S.root Snap. rewrite At in Root. have Same:=Some_inj Root. subst s.
 have Zero:=start_zero _ _ _ _ Put Init At.
 have End0:=start_zero _ _ _ _ Take Init At.
 have Full0:=start_zero _ _ _ _ Full Init At.
 have Facts:ValueFlowCertificates.ValueFlowCertificates.frontier_facts te (C.current_values st)
     (FetchQueueOutputs.FetchQueueOutputs.frontier 0 0 false).
 { constructor;first exact (conj (wire Snap _ _ t82731) Zero).
   constructor;first exact (conj (wire Snap _ _ t82729) End0).
   constructor;first exact (conj (wire Snap _ _ t82727) Full0). constructor. }
 have Member:List.In (83241%num,(Fuint 1,[::false]))
     (FetchQueueOutputs.FetchQueueOutputs.targets 0 0 false) by right;left.
 have Check:=N.all_list_member _ _ _ _
   (FetchQueueOutputs.FetchQueueOutputs.certificate 0 0 false Logic.eq_refl Logic.eq_refl) Member.
 have [_ Value]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound
    (FetchQueueOutputs.FetchQueueOutputs.frontier 0 0 false) FetchQueueOutputs.FetchQueueOutputs.nodes
    83241%num (Fuint 1) [::false] choices F.Initial [::] te (C.current_values st)
    Facts (ForwardNodes.ForwardNodes.equations Snap _ FetchQueueOutputs.FetchQueueOutputs.checked) Check.
 rewrite /IBF91Cone.protocol /IBF91Cone.dangerous_input
   (path_value Snap _ _ _ _ p81785) (path_value Snap _ _ _ _ p81784) Value.
 change (lsb (Store.acc 81786%num (C.current_values st)) ||
    ~~(IBF91Cone.idle_or_extra (C.current_values st) &&
      (IBF91Cone.offset_six (C.current_values st) && IBF91Cone.ordinary32 (C.current_values st) &&
       ~~IBF91Cone.bit2 (C.current_values st)) && false) || IBF91Cone.bit3 (C.current_values st)=true).
 by rewrite andbF /= orbT.
Qed.
End Initialization.
Lemma condition r e h o w j t:
 (r || ~~(h && (o && w && ~~j) && e) || t=true <->
  (r=false ->e=true ->h=true ->o=true ->w=true ->j||t)).
Proof.
 split.
 - move=> Pass R0 E H O W. rewrite R0 E H O W in Pass.
   by destruct j,t.
 - move=> Pass. case R0:r;first reflexivity.
   case E:e;last by rewrite andbF.
   case H:h;last reflexivity. case O:o;last reflexivity. case W:w;last reflexivity.
   have Both:=Pass R0 E H O W. by destruct j,t.
Qed.
Section Actual.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Lemma sampling start final x past:
 initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) final (x::past) ->
 IBF91Cone.protocol x=true <->
 (forall owner rest,CSRPortIFUTagWalk.CSRPortIFUTagWalk.pending past=owner::rest ->admissible x owner).
Proof.
 move=> Init Log.
 have Repr:=CSRPortIFUTagWalk.CSRPortIFUTagWalk.retained _ _ _ Run start past Init (samples inputs) final [::] x
     ltac:(by rewrite cats0) Log.
 have [pre [prev [i [v [_ [X _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Log.
 subst x.
 have Reset:=path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) _ _ _ _
   CSRPortPCIBFRegister.CSRPortPCIBFRegister.reset.
 have Bit:lsb (Store.acc 81786%num (lane_store v))=lsb (Store.acc 2%num (lane_store v)).
 { by unfold lane_store;rewrite Reset IBF91Cone.fit_one. }
 rewrite /IBF91Cone.protocol /IBF91Cone.dangerous_input Bit condition.
 split.
 - move=> Good owner rest Head Warm Valid Normal Offset Word.
   have [old [tail [Q Tags]]]:=CSRPortIFUTagWalk.CSRPortIFUTagWalk.read v past Repr Valid.
   rewrite Head in Q. injection Q as Eq Rest. subst old.
   have H:=Good Warm Valid Normal Offset Word. by rewrite /IBF91Cone.bit2 /IBF91Cone.bit3 Tags in H.
 move=> Good Warm Valid Normal Offset Word.
 have [old [tail [Q Tags]]]:=CSRPortIFUTagWalk.CSRPortIFUTagWalk.read v past Repr Valid.
 rewrite /IBF91Cone.bit2 /IBF91Cone.bit3 Tags.
 exact (Good old tail Q Warm Valid Normal Offset Word).
Qed.
Theorem assertion_iff:
 lo_assert_frontend_ibf_assert_91 choices (R.observation_phase inputs) (C.final_state result) <->
 supported choices inputs.
Proof.
 rewrite (IBF91Protocol.generated_ibf91_iff _ _ _ Run).
 have [st [stores [At [[first [Init Actual]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 split.
 - move=> Check start final x past owner rest Start Log Head.
   have Eq:=Some_inj (Logic.eq_trans (Logic.eq_sym Init) Start). subst start.
   have Same:=CSRPortLog.CSRPortLog.unique _ _ _ _ _ _ _ Actual Log.
   rewrite Same in Actual.
   have [pre [prev [i [v [_ [X _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Actual.
   have Good:=Check _ (view_root v).
   have Val:IBF91Cone.protocol x=true by rewrite X;exact Good.
   exact (proj1 (sampling _ _ _ _ Init Actual) Val owner rest Head).
 move=> Safe state Root.
 destruct stores as [|x past].
 - have Eq:=proj2 (CSRPortPCResolved77.CSRPortPCResolved77.base _ _ _ _ _ Actual Logic.eq_refl).
   rewrite Eq in Root. exact (initial_safe _ _ _ _ Init Root).
 have [pre [prev [i [v [_ [X _]]]]]]:=CSRPortPCProtocol.CSRPortPCProtocol.peel _ _ _ _ _ _ Actual.
 rewrite (view_root v) in Root. have Eq:=Some_inj Root. subst state.
 have Good:IBF91Cone.protocol x=true.
 { apply (proj2 (sampling _ _ _ _ Init Actual)). move=> owner rest Head.
   exact (Safe _ _ _ _ _ _ Init Actual Head). }
 rewrite X in Good. exact Good.
Qed.
Theorem assertion91 :supported choices inputs ->
 lo_assert_frontend_ibf_assert_91 choices (R.observation_phase inputs) (C.final_state result).
Proof. exact (proj2 assertion_iff). Qed.
End Actual.
End IBF91RunScope.
Print Assumptions IBF91RunScope.assertion_iff.
Print Assumptions IBF91RunScope.assertion91.
