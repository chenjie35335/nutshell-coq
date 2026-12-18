From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutFixed Require Import RFPortRun CheckerRows CheckerRoutes CheckerWiring.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import MemoryPayloadWalkStep RFPortJointExitRun RFPortJointTokenHistory
 RFPortJointWalkLaunch RFPortJointWalkLedger RFPortJointWalkHistory RFPortJointWalkWait
 RFPortJointWalkMark RFPortJointWalkSelect RFPortObservation RFPortJointWindow
 RFPortStorage ForwardNodes CheckerSnapshot TLBAddressPath.
From NutFixed Require Import RFPortJointBus RFPortJointExitProtocol.
From NutProof Require MscratchWriteOwnerZero.
From NutFixed Require Import TLBReadMuxGeneral.
From NutFixed Require Import MemoryPayloadRespond TLBWalkLink RFPortJointTokenQuietTypes
 RFPortJointWalkRegister RFPortJointWalkActive.
Module MemoryPayloadBegin.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone LoRunPrefixSamples.LoRunPrefixSamples
 ForwardNodes.ForwardNodes ForwardNodes.CSRRead MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Lemma veto:hit 5199%num (bin Band (ref 5210%num) (ref 4947%num)).
Proof. vm_compute;reflexivity. Qed.
Lemma row5384:check_node dictionary lo_module_0_stmt_97468.
Proof. vm_compute;reflexivity. Qed.
Lemma row5386:check_node dictionary lo_module_0_stmt_97470.
Proof. vm_compute;reflexivity. Qed.
Lemma row5385:check_node dictionary lo_module_0_stmt_97471.
Proof. vm_compute;reflexivity. Qed.
Lemma row5383:check_node dictionary lo_module_0_stmt_97472.
Proof. vm_compute;reflexivity. Qed.
Lemma row5382:check_node dictionary lo_module_0_stmt_97473.
Proof. vm_compute;reflexivity. Qed.
Lemma row5381:check_node dictionary lo_module_0_stmt_97474.
Proof. vm_compute;reflexivity. Qed.
Lemma row5380:check_node dictionary lo_module_0_stmt_97476.
Proof. vm_compute;reflexivity. Qed.
Lemma row5243:check_node dictionary lo_module_0_stmt_97477.
Proof. vm_compute;reflexivity. Qed.
Lemma row5242:check_node dictionary lo_module_0_stmt_97645.
Proof. vm_compute;reflexivity. Qed.
Lemma row4947:check_node dictionary lo_module_0_stmt_97646.
Proof. vm_compute;reflexivity. Qed.
Lemma row5210:check_node dictionary lo_module_0_stmt_97704.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary R.eval_module.
Section Start.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma root : RFJointWalkLedger.launch s -> Store.acc 4936%num s=[::false] ->
 TLBAddressPath.start s=true.
Proof.
 move=> [Zero Input] Miss.
 have T4936:=RFJointTokenQuietTypes.typed snap 4936%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have T5384:TE.vtyp 5384%num te=Fuint 1 by exact (proj1 (S.nodes snap _ _ (find_member _ row5384))).
 have T5386:TE.vtyp 5386%num te=Fuint 1 by exact (proj1 (S.nodes snap _ _ (find_member _ row5386))).
 have T5385:TE.vtyp 5385%num te=Fuint 1 by exact (proj1 (S.nodes snap _ _ (find_member _ row5385))).
 have T5383:TE.vtyp 5383%num te=Fuint 1. { have H:=(proj1 (S.nodes snap _ _ (find_member _ row5383))). cbn [LoFirrtl.type_of_fexpr] in H. rewrite T5386 T5385 in H. exact H. }
 have T5382:TE.vtyp 5382%num te=Fuint 1. { have H:=(proj1 (S.nodes snap _ _ (find_member _ row5382))). cbn [LoFirrtl.type_of_fexpr] in H. rewrite T5384 T5383 in H. exact H. }
 have T5381:TE.vtyp 5381%num te=Fuint 1. { have H:=(proj1 (S.nodes snap _ _ (find_member _ row5381))). cbn [LoFirrtl.type_of_fexpr] in H. rewrite T4936 T5382 in H. exact H. }
 have T5380:TE.vtyp 5380%num te=Fuint 1 by exact (proj1 (S.nodes snap _ _ (find_member _ row5380))).
 have T5243:TE.vtyp 5243%num te=Fuint 1. { have H:=(proj1 (S.nodes snap _ _ (find_member _ row5243))). cbn [LoFirrtl.type_of_fexpr] in H. rewrite T5381 T5380 in H. exact H. }
 have T5242:TE.vtyp 5242%num te=Fuint 1 by exact (proj1 (S.nodes snap _ _ (find_member _ row5242))).
 have T4947:TE.vtyp 4947%num te=Fuint 1. { have H:=(proj1 (S.nodes snap _ _ (find_member _ row4947))). cbn [LoFirrtl.type_of_fexpr] in H. rewrite T5243 T5242 in H. exact H. }
 have T5210:TE.vtyp 5210%num te=Fuint 1 by exact (proj1 (S.nodes snap _ _ (find_member _ row5210))).
 have /andP[A /andP[B D]]:=MemoryPayloadRespond.gates.
 have No:is_zero (Store.acc 4936%num s)=true by rewrite Miss.
 have Stop:=MemoryPayloadRespond.off snap _ _ _ D (MemoryPayloadRespond.off snap _ _ _ B
    (MemoryPayloadRespond.off snap _ _ _ A No)).
 have Clean:is_zero (Store.acc 5199%num s)=true.
 { have [_ E]:=read snap _ _ veto Logic.eq_refl.
   rewrite E /bin /ref LoExpressionFacts.value_binary !value_ref.
   apply zero_fit. cbn [LoFirrtl.type_of_fexpr]. rewrite T5210 T4947.
   exact (zero_band_uint_right 1 1 _ _ Stop). }
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ RFJointWalkSelect.m5017)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref value_literal in E.
 cbn [LoFirrtl.type_of_fexpr] in E. rewrite (RFJointWalkSelect.t4298 snap) Zero in E.
 by rewrite /TLBAddressPath.start /TLBAddressPath.bit Input Clean E.
Qed.
End Start.
Section Trace.
Variables (choices:F.invalid_choices) (init:C.sample) (initial:C.circuit_state).
Hypothesis Init:R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial.
Theorem active xs prev past:RFObservation.logged choices initial xs prev past ->
 forall phase sample states (w:edge_view choices phase prev sample states),
 RFJointWalkLedger.pending (lane_store w) ->
 exists r,TLBWalkLink.launch past=Some r.
Proof.
 move=> Log. induction Log as [|p prev tail i final st Old IH Eval Root];move=> ph j n w Busy.
 - have [old [At [_ Cold]]]:=RFJointWalkRegister.initialized choices _ _ Init.
   unfold RFJointWalkLedger.pending,RFJointWalkActive.in_walk in Busy.
   rewrite (RFJointWalkRegister.current_carry w _ At) Cold in Busy.
   by case:Busy;discriminate.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. injection Root as Eq. subst st.
 have Snap:=RFStorage.snapshot v.
 unfold RFJointWalkLedger.pending in Busy.
 rewrite (RFJointWalkRegister.current_carry w _ (view_root v))
     (RFJointWalkRegister.next_value v (RFJointWalkSelect.t4297 Snap)) in Busy.
 case On:(is_zero (Store.acc 3623%num (lane_store v))) in Busy;last by case:Busy;discriminate.
 have Trace:=RFJointBus.execution _ _ _ _ _ Old.
 have Width:=RFJointWalkWait.width choices _ initial p _ _ _ _ v Init Trace.
 have [First|[Running _]]:=RFJointWalkActive.previous Snap Width Busy.
 - have [old [At Prev]]:=RFJointTokenHistory.history choices _ initial Init p prev Trace.
   have [a [b [X _]]]:=RFJointTokenHistory.current choices _ _ _ _ v old At Prev.
   have [Yes Miss]:=RFJointWalkLaunch.launched Snap _ X (proj2 First).
   exists (lane_store v). cbn [TLBWalkLink.launch]. by rewrite (root Snap First Miss).
 cbn [TLBWalkLink.launch].
 case:(TLBAddressPath.start (lane_store v)||TLBAddressPath.advance (lane_store v)).
 - by exists (lane_store v).
 exact (IH _ _ _ v Running).
Qed.
Theorem reported xs prev span y past:
 RFObservation.logged choices initial xs prev (span++y::past) ->
 TLBReadMuxGeneral.TLBReadMuxGeneral.selected y=true ->
 exists r,TLBWalkLink.launch past=Some r.
Proof.
 move=> Log /andP[/andP[_ Wait] _].
 revert xs prev Log. induction span as [|x t IH];move=> xs prev Log.
 - have [p [a [i [v [Old [Eq _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
   subst y.
   have Trace:=RFJointBus.execution _ _ _ _ _ Old.
   have Width:=RFJointWalkWait.width choices _ initial p _ _ _ _ v Init Trace.
   exact (active _ _ _ Old _ _ _ v (or_intror
      (RFJointWalkSelect.detects5059 (RFStorage.snapshot v) Width (negbTE Wait)))).
 have [p [a [i [v [Old _]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 exact (IH _ _ Old).
Qed.
End Trace.
Print Assumptions reported.
End MemoryPayloadBegin.
