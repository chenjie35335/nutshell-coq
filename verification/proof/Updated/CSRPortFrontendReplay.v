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
From NutUpdated Require Import DUTFrontendPipelineInitial DUTFrontendPipelineBits DUTFrontendPipelineStep
 DUTFrontendPipelineHistory DUTFrontendPipelineControl.
Module CSRPortFrontendReplay.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 DUTFrontendPipelineHistory.DUTFrontendPipelineHistory.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Capture.
Context (choices:F.invalid_choices) (start:C.circuit_state) (inputs:seq (VarOrder.T * seq bits))
 (allowed:Store.t -> Prop).
Definition conforms (entry:origin) := match entry with None => True | Some (_,src) => allowed src end.
Definition check :=
 forall prefix suffix previous sample states
 (view:edge_view choices (F.Cycle (size prefix)) previous sample states),
 samples inputs = cat (rcons prefix sample) suffix ->
 ProtocolRun.execute choices start (rcons prefix sample) states ->
 Store.acc 81429%num (lane_store view)=[::true] ->
 Store.acc 1343%num (lane_store view)=[::false] ->
 allowed (lane_store view).
Lemma step (Guard:check) xs tail older i0 s0
 (v:edge_view choices (F.Cycle (size xs)) older i0 s0) entry :
 samples inputs = cat (rcons xs i0) tail ->
 ProtocolRun.execute choices start (rcons xs i0) s0 ->
 correspondence (lane_store v) entry -> conforms entry ->
 conforms (advance (size xs) (lane_store v) entry).
Proof.
 move=> Whole Run [Old _] Prior.
 have [iv [ready [consume [flush [reset [Frontier Reset]]]]]]:=
    DUTFrontendPipelineBits.DUTFrontendPipelineBits.actual_frontier v (occupied entry) Old.
 have Input:=DUTFrontendPipelineStep.DUTFrontendPipelineStep.field_fact _ _ _ 81429%num (Fuint 1) [::iv]
    Frontier ltac:(cbn [DUTFrontendPipelineControl.DUTFrontendPipelineControl.frontier List.In];tauto).
 rewrite (advance_from_bits _ _ _ _ _ v _ _ _ _ _ _ (size xs) entry Frontier Reset).
 unfold control_advance. destruct reset;first exact Logic.I.
 destruct flush;first exact Logic.I.
 case Fired:(iv && ready).
 - have /andP[Valid _]:=Fired. rewrite Valid in Input.
   exact (Guard xs tail _ _ _ v Whole Run (proj2 Input) Reset).
 - destruct consume;[exact Logic.I|exact Prior].
Qed.
Theorem replay :
 ProtocolRun.initial_run choices inputs start -> check ->
 forall xs tail older sample states (v:edge_view choices (F.Cycle (size xs)) older sample states),
 samples inputs = cat xs tail ->
 ProtocolRun.execute choices start xs older ->
 exists entry, correspondence (lane_store v) entry /\ conforms entry.
Proof.
 move=> Init Guard xs. elim/last_ind: xs => [|xs i0 IH] tail older sample states v Whole Trace.
 - change (Some start = Some older) in Trace. have Same:=Some_inj Trace. subst older.
   exists None. split;last exact Logic.I. split;last by move=> id source.
   exact (DUTFrontendPipelineInitial.DUTFrontendPipelineInitial.first_valid_zero _ _ _ _ _ _ v Init).
 - have [prev [Before Edge]]:=ProtocolRun.split_last _ _ _ _ _ Trace.
   have [u _]:=successful_edge_view _ _ _ _ _ Edge.
   have [entry [Corr Safe]]:=IH (i0::tail) _ _ _ u ltac:(by rewrite Whole -cats1 -mathcomp.ssreflect.seq.catA) Before.
   exists (advance (size xs) (lane_store u) entry). split.
   + exact (advance_correspondence _ _ _ _ _ _ _ _ _ _ u v Corr).
   + exact (step Guard xs tail _ _ _ u entry Whole Trace Corr Safe).
Qed.
End Capture.
Print Assumptions replay.
End CSRPortFrontendReplay.
