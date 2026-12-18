From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CSRZero CSRPortData CSRPortWindow CSRPortCursorBase CSRPortResetWarm
 RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow.
From NutFixed Require LatestVisibleWrite LatestBoolSources.
From NutFixed Require Import RFPortJointIRQVisible CSRPortArithmetic CSRPortALU
 CSRPortData CSRPortWindow CSRPortReserved CSRPortIRQMasks CSRPortIRQPolicy CSRPortIRQIntent CSRPortDecode.

From NutFixed Require Import RFPortJointIRQRules RFPortJointScoreBits.
From NutFixed Require Import RFPortJointIRQStep RFPortJointPC CSRPortModeTime CSRPortOpcode CSRPortIRQRoute CSRPortTransactionSlim CSRPortRS1Prior CSRPortWritePolicy.
From NutFixed Require Import CSRPortActiveState CSRPortResetWarm RFPortJointActive EventPortCommit.
Module RFJointIRQInduction.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 LoRunPrefixSamples.LoRunPrefixSamples ProtocolRun
 CSRPortData.CSRPortData CSRPortIRQPolicy.CSRPortIRQPolicy
 RFJointIRQLedger RFJointIRQRules RFJointIRQOperands RFJointIRQPrior RFJointIRQStep.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma inactive b s:active s 11610%num=false -> reported b s=None.
Proof.
 move=> Off. destruct b.
 - change (CSRPortActiveState.ActiveIRQ.sip_enabled s (active s 11610%num)=None). by rewrite Off.
 change (CSRPortActiveState.ActiveIRQ.sie_enabled s (active s 11610%num)=None). by rewrite Off.
Qed.
Section Cold.
Context {choices init start}
 (Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start).
Lemma idle xs states stores:
 RFObservation.logged choices start xs states stores -> size stores<3 ->
 CSRPortResetWarm.CSRPortResetWarm.idle states.
Proof.
 move=> Log Few.
 have [Z First]:=CSRPortResetWarm.CSRPortResetWarm.startup _ _ _ Init.
 destruct stores as [|y [|w [|x rest]]];last discriminate Few.
   - have E:=RFJointActive.nil_log _ _ _ _ Log. rewrite E. exact Z.
   - have [p [prev [i [v [Tail [_ [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
     have Nil:p=[::] /\ prev=start.
     { inversion Tail. by split. }
     rewrite (proj1 Nil) (proj2 Nil) in Eval. exact (proj1 (First _ _ Eval)).
   have [p [prev [i [v [Tail [_ [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   have [q [older [j [wv [Old [_ [Len EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
   have Nil:q=[::] /\ older=start.
   { inversion Old. by split. }
   rewrite (proj1 Nil) (proj2 Nil) in EX.
   rewrite Len (proj1 Nil) in Eval. exact (proj2 (First _ _ EX) _ _ Eval).
Qed.
Lemma no_report b xs states y stores:
 RFObservation.logged choices start xs states (y::stores) -> size (y::stores)<3 ->
 reported b y=None.
Proof.
 move=> Log Few. have Off:=idle _ _ _ Log Few.
 have [p [prev [j [v [_ [Y _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 apply inactive. rewrite Y /lane_store /active.
 case L:(is_zero (Store.acc 11610%num (C.current_values (view_state v))));first reflexivity.
 have High:=EventPortCommit.EventPortCommit.from_reference Snap L.
 by rewrite (Off _ (S.root Snap)) in High.
Qed.
Theorem cold b i xs states stores:
 RFObservation.logged choices start xs states stores -> size stores<3 -> covered b i stores.
Proof.
 move=> Log Few. destruct stores as [|y [|w [|x rest]]];last discriminate Few;first reflexivity.
 - have Off:=no_report b _ _ _ _ Log Few.
   change (false=update_bit (pulse (checked_bit i) (reported b y)) false).
   by rewrite Off.
 have Off:=no_report b _ _ _ _ Log Few.
 have [p [prev [j [v [Tail _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Cold:=no_report b _ _ _ _ Tail Logic.eq_refl.
 change (false=update_bit (pulse (checked_bit i) (reported b y))
   (first (rport b i) [::(true,w)])).
 rewrite Off apply_first /rport /= Cold.
 by case:(active w 10444%num).
Qed.
End Cold.
Definition quiet b i y x :=
 pulse (local_bit i) (issued b x)=None /\ pulse (checked_bit i) (reported b y)=None.
Lemma no_effect b i y w x past :
 (active x 76042%num=true -> past=[::]) ->
 first (dport b i) past=first (rport b i) (tagged (w::x::past)) ->
 quiet b i y x -> covered b i (y::w::x::past).
Proof.
 move=> Initial Earlier [D R0].
 change (first (dport b i) (x::past)=first (rport b i) ((false,y)::tagged (w::x::past))).
 rewrite (apply_first (dport b i) x past) (apply_first (rport b i) (false,y) (tagged (w::x::past))) -Earlier.
 have RD:rport b i (false,y)=None by exact R0.
 rewrite RD. change (update_bit (dport b i x) (first (dport b i) past)=first (dport b i) past).
 unfold dport at 1. rewrite /CSRPortWindow.CSRPortWindow.reset D.
 case Reset:(active x 76042%num);last reflexivity.
 by rewrite (Initial Reset).
Qed.
Definition routed accept b i y w x past :=
 quiet b i y x \/ exists sup f,
 CSRPortTransactionSlim.CSRPortTransactionSlim.fetched f y /\
 CSRPortTransactionSlim.CSRPortTransactionSlim.packet f x /\
 Store.acc 19671%num y=addr b sup /\ FixedCSRXLen.FixedCSRXLen.rv64 y /\
 CSRPortRS1Prior.CSRPortRS1Prior.earlier accept (y::w::x::past) /\
 @source_window y w x past f /\ selected b sup i /\
 remains (first (dport b i) past) (requested i (CSRPortOpcode.CSRPortOpcode.drive f y))
  (CSRPortIRQRoute.CSRPortIRQRoute.writing x) (CSRPortWritePolicy.CSRPortWritePolicy.permit f y).
Fixpoint progress accept b i stores:Prop:=
 match stores with
 | y::((w::x::past) as tail)=>routed accept b i y w x past /\ progress accept b i tail
 | _=>True
 end.
Theorem sound accept (Valid:NutFixed.RFPortJoint.RFJoint.proved accept) b i choices inputs result init start:
 generated_lo_run choices inputs=Some result ->
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 i<64 -> forall stores xs final rest,RFObservation.logged choices start xs final stores ->
 samples inputs=xs++rest ->progress accept b i stores -> covered b i stores.
Proof.
 move=> Run Init N. elim=>[|y stores IH] xs final rest Log At Policy;first reflexivity.
 destruct stores as [|w [|x past]].
 - exact (cold Init b i xs final _ Log Logic.eq_refl).
 - exact (cold Init b i xs final _ Log Logic.eq_refl).
 have [p [prev [a [u [Earlier [_ [Y _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Split:samples inputs=p++a::rest by rewrite At Y cat_rcons.
 have Short:=IH p prev (a::rest) Earlier Split (proj2 Policy).
 move:(proj1 Policy)=> [Hold|[sup [f [Fetch [Packet [Addr [Mode [GPR [Window [Sel State]]]]]]]]]].
 - exact (no_effect _ _ _ _ _ _ (initial_ex Run At Log) (shifted Run At Log b i Short) Hold).
 exact (proj2 (transition Run At Log _ Valid b sup i f init Init Fetch Packet Addr Mode GPR Window N Sel Short) State).
Qed.
Definition outside b ss:=forall i,i<64 -> common b i=false ->
 RFJointIRQRules.required b i (behead (behead ss)) (samples_at_output ss).
Theorem remaining accept (Valid:NutFixed.RFPortJoint.RFJoint.proved accept) b choices inputs result init start stores:
 generated_lo_run choices inputs=Some result ->
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) stores ->
 (forall i,i<64 -> common b i -> progress accept b i stores) ->
 (reduced b stores <-> outside b stores).
Proof.
 move=> Run Init Log Ready. split.
 - move=> H i Bound _. exact (H i Bound).
 move=> H i Bound. case G:(common b i);last exact (H i Bound G).
 have Old:=sound _ Valid _ _ _ _ _ _ _ Run Init Bound stores _ _ [::] Log
               (Logic.eq_sym (cats0 _)) (Ready i Bound G).
 exact (proj1 (RFJointIRQRules.simplify _ _ _ _ Bound)
    (proj1 (LatestBoolSources.LatestBoolSources.latest_pair_iff _ _ _ _ _ _) Old)).
Qed.
Definition on_check b sup choices inputs result (p:seq Store.t->Prop):=
 forall start stores state,initial_run choices inputs start ->
 RFObservation.logged choices start (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 CheckerRows.CheckerRows.enabled (line b sup) choices (R.observation_phase inputs) state ->p stores.
Theorem scope accept (Valid:NutFixed.RFPortJoint.RFJoint.proved accept) b sup choices inputs result:
 generated_lo_run choices inputs=Some result ->
 on_check b sup choices inputs result (fun ss=>forall i,i<64 -> common b i -> progress accept b i ss) ->
 (CheckerRows.CheckerRows.property (line b sup) choices (R.observation_phase inputs) (C.final_state result)
  <-> on_check b sup choices inputs result (outside b)).
Proof.
 move=> Run Policy. refine (iff_trans (RFJointIRQRules.exact_scope b sup _ _ _ Run) _).
 split;move=> H start stores st Init Log Root On.
 - exact (proj1 (remaining _ Valid _ _ _ _ _ _ _ Run Init Log (Policy _ _ _ Init Log Root On))
     (H _ _ _ Init Log Root On)).
 exact (proj2 (remaining _ Valid _ _ _ _ _ _ _ Run Init Log (Policy _ _ _ Init Log Root On))
     (H _ _ _ Init Log Root On)).
Qed.
End RFJointIRQInduction.

Definition irq_induction_audit :=
 (@RFJointIRQInduction.inactive,
  @RFJointIRQInduction.idle,
  @RFJointIRQInduction.no_report,
  @RFJointIRQInduction.cold,
  @RFJointIRQInduction.no_effect,
  @RFJointIRQInduction.sound,
  @RFJointIRQInduction.remaining,
  @RFJointIRQInduction.scope).
Print Assumptions irq_induction_audit.
