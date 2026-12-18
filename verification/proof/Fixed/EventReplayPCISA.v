From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutProof Require Import DecoderMaskProjection LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CheckerSnapshot CheckerWiring CheckerRoutes RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow
 ActualEdgeSnapshot CSRPortResetWarm RFPortJointActive EventPortCommit CSRPortResetFacts
 CSRPortPCResolved77 CSRPortPCResolvedViews CSRPortPCPulse CommitPCContract RFPortJointPC EventReplayPacket.
Module EventReplayPCISA.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base R.eval_module.
Local Notation fit:=(C.fit (Fuint 64)).
Local Notation sign:=CommitPCContract.CommitPCContract.pc_sign_extension39.
Local Notation now:=route_PC_now.
Definition produced x past:=fit (sign (EventReplayPacket.issue_pc x past)).
Definition expected u w x past:=fit (EventReplayPacket.reference u (w::x::past)).
Definition agrees stores:=match stores with
 |u::w::x::past=>produced x past=expected u w x past
 |_=>True end.
Lemma exact_ports {choices ph states st te} (snap:S.snapshot choices ph states st te):
 property PC_now choices ph states <->
 (enabled PC_now choices ph st ->
 fit (Store.acc 8988%num (C.current_values st))=
 fit (Store.acc 11601%num (C.current_values st))).
Proof.
 have In:=CSRPortPCResolved77.CSRPortPCResolved77.here.
 have [L R0]:=routed_operands snap _ (N.all_list_member _ _ _ _ all_routes_checked In).
 have Row:List.In (target now) rows by rewrite -all_targets;apply List.in_map.
 have Sizes:=CheckerRowsExact.CheckerRowsExact.property_iff snap _ Row
   ltac:(rewrite L fit_uint_low size_low;reflexivity) ltac:(rewrite R0 fit_uint_low size_low;reflexivity).
 rewrite Sizes L R0. reflexivity.
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Local Notation tick:=(R.observation_phase inputs).
Local Notation final:=(C.final_state result).
Definition rule:=forall initial stores state,
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) final stores ->
 C.state_at [::] final=Some state ->
 enabled PC_now choices tick state ->agrees stores.
Lemma actual initial stores state te (snap:S.snapshot choices tick final state te):
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) final stores ->
 enabled PC_now choices tick state ->
 (fit (Store.acc 8988%num (C.current_values state))=
 fit (Store.acc 11601%num (C.current_values state)) <->agrees stores).
Proof.
 move=> Init Log On.
 have Commit:=CSRPortResetFacts.CSRPortResetFacts.selected_commit PC_now 10091%num choices tick state Logic.eq_refl On.
 case Few:(size stores<3).
 { have [Z First]:=CSRPortResetWarm.CSRPortResetWarm.startup _ _ _ Init.
 have Off:CSRPortResetWarm.CSRPortResetWarm.idle (C.final_state result).
 { destruct stores as [|y [|w [|x rest]]];last discriminate Few.
   - have E:=RFJointActive.nil_log _ _ _ _ Log. rewrite E. exact Z.
   - have [p [prev [i [v [Tail [_ [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
     have Nil:p=[::] /\ prev=initial.
     { inversion Tail. by split. }
     rewrite (proj1 Nil) (proj2 Nil) in Eval. exact (proj1 (First _ _ Eval)).
   have [p [prev [i [v [Tail [_ [_ Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   have [q [older [j [wv [Old [_ [Len EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
   have Nil:q=[::] /\ older=initial.
   { inversion Old. by split. }
   rewrite (proj1 Nil) (proj2 Nil) in EX.
   rewrite Len (proj1 Nil) in Eval. exact (proj2 (First _ _ EX) _ _ Eval). }
   by rewrite (CSRPortResetFacts.CSRPortResetFacts.rooted snap (Off state (S.root snap))) in Commit. }
 destruct stores as [|y [|z [|x past]]];try discriminate Few.
 have [p2 [s1 [k [uv [Tail [U [Full Eval]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [p1 [s0 [j [wv [LogX [W [S1 Mid]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have [pre [prev [i [v [Old [X [S0 EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ LogX.
 subst y z x p2 p1.
 have Last:=view_root uv. rewrite (S.root snap) in Last. have Eq:=Some_inj Last. subst state.
 have [Live Gate]:=CSRPortPCPulse.CSRPortPCPulse.pulse wv uv.
 have Fire:is_zero (Store.acc 11610%num (lane_store uv))=false.
 { apply/negbTE. rewrite Live -Gate. exact (negbT Commit). }
 have WB:=CSRPortPCResolvedViews.CSRPortPCResolvedViews.back v wv uv Fire.
 have Capture:=CommitPCContract.CommitPCContract.commit_pc_two_views _ _ _ _ _ _ _ _ wv uv.
 have View:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have EXPC:=path_value View _ _ _ _ RFJointPC.ex_path.
 have [_ [P A]]:=EventReplayPacket.actual _ _ _ _ _ _ _ _ v Old.
 have Arch:=EventReplayPacket.advance wv uv _ (EventReplayPacket.advance v wv _ A).
 change (fit (Store.acc 8988%num (lane_store uv))=fit (Store.acc 11601%num (lane_store uv)) <->
  produced (lane_store v) past=expected (lane_store uv) (lane_store wv) (lane_store v) past).
 rewrite Capture WB /produced /expected Arch -P.
 unfold lane_store. rewrite EXPC. reflexivity.
Qed.
Theorem iff77:lo_assert_backend_wbu_checker_checker_assert_10_77 choices tick final <->rule.
Proof.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 refine (iff_trans (exact_ports Snap) _). split.
 - move=> Check initial stores state Init Log Root On.
   rewrite (S.root Snap) in Root. have E:=Some_inj Root. subst state.
   exact (proj1 (actual _ _ _ _ Snap Init Log On) (Check On)).
 move=> Sources On.
 have [state [stores [Here [[start [Init Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 exact (proj2 (actual _ _ _ _ Snap Init Log On) (Sources start stores st Init Log (S.root Snap) On)).
Qed.
End Run.
Print Assumptions iff77.
End EventReplayPCISA.
