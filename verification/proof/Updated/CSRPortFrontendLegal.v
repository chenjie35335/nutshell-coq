From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutProof Require Import DecoderMaskProjection.
From NutUpdated Require Import CSRPortFrontendOpcode CSRPortFrontendGate CSRPortFrontendRoute CSRPortFrontendReplay
 CSRPortStandard CSRPortPriority CSRPortQueueDecode CSRPortDecoderPaths DUTFrontendPipelineHistory.
Module CSRPortFrontendLegal.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortFrontendReplay.CSRPortFrontendReplay CSRPortStandard.CSRPortStandard
 CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortQueueDecode.CSRPortQueueDecode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma project raw : custom raw -> low 7 raw = from_nat 7 107.
Proof.
 move=> H. have Eq:=f_equal (low 7) H.
 have Tag:low 7 (from_nat 64 107) = from_nat 7 107 by vm_compute.
 have Mask:low 7 CSRPortPriority.CSRPortPriority.mask64 = ones 7 by vm_compute.
 have A:=andB1 (low 7 raw). rewrite size_low in A.
 rewrite Tag (low_low _ (Logic.eq_refl true : 7<=64))
    DecoderMaskProjection.DecoderMaskProjection.low_andB Mask A in Eq.
 exact (Logic.eq_sym Eq).
Qed.
Definition accepted (s:Store.t) := low 7 (Store.acc 82663%num s) <> from_nat 7 107.
Lemma guard choices inputs start :
 ProtocolRun.initial_run choices inputs start -> lo_assumptions_along choices inputs ->
 check choices start inputs accepted.
Proof.
 move=> Init Along prefix suffix previous sample states v Whole Run Valid Reset.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have Pos:0 < size (rcons prefix sample) by rewrite size_rcons.
 have Hit:=CSRPortFrontendGate.CSRPortFrontendGate.predicate choices inputs start _ suffix states _ _ _
     Snap Init Along Whole Pos Run Valid Reset.
 move=> Op. have Z:=CSRPortFrontendOpcode.CSRPortFrontendOpcode.zero_81427 Snap Op.
 rewrite Z in Hit. discriminate.
Qed.
Theorem legal choices inputs start xs rest issue packet p :
 ProtocolRun.initial_run choices inputs start -> lo_assumptions_along choices inputs ->
 samples inputs = cat xs rest ->
 from_queue choices start xs issue packet p ->
 p = true /\ ~ custom (Store.acc (word p) packet).
Proof.
 move=> Init Along Whole [prefix [sample [suffix [before [after [v [slot [List [_ [_ [_ [_ [_ Push]]]]]]]]]]]]].
 destruct Push as [pre [x [post [s0 [s1 [u [At [Trace [Edge [Clear [En Eq]]]]]]]]]]].
 have Path:samples inputs = cat pre (cat (x::post) (cat (sample::suffix) rest)).
 { by rewrite Whole List At !mathcomp.ssreflect.seq.catA. }
 have [entry [[Live Word] Safe]]:=replay choices start inputs accepted Init (guard _ _ _ Init Along) pre _ _ _ _ u Path Trace.
 have Snap:=PCPortRegisters.PCPortRegisters.snap u.
 have [Valid Port]:=CSRPortFrontendRoute.CSRPortFrontendRoute.selected Snap slot _ _ Live En.
 split;first exact Port. subst p packet.
 destruct entry as [[id source]|];last discriminate.
 have W:=Word id source Logic.eq_refl.
 move=> Trap. apply Safe. have Projection:=project _ Trap.
 change (low 7 (Store.acc 83840%num (lane_store u)) = from_nat 7 107) in Projection.
 unfold lane_store in Projection,W.
 rewrite (CSRPortFrontendRoute.CSRPortFrontendRoute.route Snap) W fitted_twice
    ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
    (low_low _ (Logic.eq_refl true : 7<=64)) in Projection.
 exact Projection.
Qed.
Print Assumptions legal.
End CSRPortFrontendLegal.
