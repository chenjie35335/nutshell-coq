From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 ActualEdgeSnapshot CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRPortEntryRegister CSRPortResetWarm CSRPortResetFacts.
From NutFixed Require Import CSRPortPlainInduct CSRPortResetRun CSRPortModeTime.
From NutFixed Require CSRPortPlainWalk.
Module CSRPortPrefixBase.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortData.CSRPortData CSRPortResetRun.CSRPortResetRun CSRPortResetFacts.CSRPortResetFacts
 CSRPortWindow.CSRPortWindow CSRPortPlainInduct.CSRPortPlainInduct CSRPortModeTime.CSRPortModeTime.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition ready_pair a b :=
 valid (Some a) /\ valid (Some b) /\ live (Some a) b.
Lemma base choices inputs result start i0 i1 rest s0 s1 :
 generated_lo_run choices inputs=Some result ->
 ProtocolRun.initial_run choices inputs start ->
 samples inputs = i0::i1::rest ->
 R.eval_module choices (F.Cycle 0) 1 [::lo_module_0] 0%num [::] start i0 false=Some s0 ->
 R.eval_module choices (F.Cycle 1) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 ready_pair s0 s1.
Proof.
 move=> Run Init Split EX Mid.
 have [Bound [At High]]:=timing choices inputs result [::] i0 (i1::rest) Run Split.
 have [Bound1 [At1 _]]:=timing choices inputs result [::i0] i1 rest Run Split.
 have Low:C.lookup 2%num i1=Some [::false].
 { rewrite At1. exact (ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ Bound1). }
 rewrite /ProtocolRun.initial_run Split in Init.
 change (R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] i0 true=Some start) in Init.
 have [I [RI DI]]:=sample_reset _ _ _ _ _ _ true Init High.
 have [A [RA DA]]:=sample_reset _ _ _ _ _ _ true EX High.
 have [B [RB DB]]:=sample_reset _ _ _ _ _ _ false Mid Low.
 have [Init0 More]:=CSRPortResetWarm.CSRPortResetWarm.startup choices _ _ Init.
 have [Idle0 Later]:=More _ _ EX. have Idle1:=Later _ _ Mid.
 have CI:cold (values (Some start))=true by rewrite /values RI;exact (proj1 DI).
 have CA:cold (values (Some s0))=true by rewrite /values RA;exact (proj1 DA).
 have GI:=early None None _ _ _ RI DI Init0 Logic.eq_refl Logic.eq_refl (fun _=>Logic.eq_refl).
 have GA:=early None (Some start) _ _ _ RA DA Idle0 Logic.eq_refl CI (fun _=>Logic.eq_refl).
 have GB:=early (Some start) (Some s0) _ _ _ RB DB Idle1 CI CA ltac:(by rewrite /values RA).
 have QI:=CSRPortPlainWalk.CSRPortPlainWalk.start_req None None _ _ _ _ _ _ Init Init0 Logic.eq_refl.
 have QA:=CSRPortPlainWalk.CSRPortPlainWalk.start_req None (Some start) _ _ _ _ _ _ EX Idle0 Logic.eq_refl.
 have QB:=CSRPortPlainWalk.CSRPortPlainWalk.start_req (Some start) (Some s0) _ _ _ _ _ _ Mid Idle1 CI.
 have Empty:valid None:=conj Logic.I (conj Logic.I Logic.I).
 have [VI LI]:=next_live _ _ _ _ true _ None Logic.eq_refl Empty Init GI QI.
 have [VA LA]:=next_live _ _ _ _ false _ None LI Empty EX GA QA.
 exact (conj VA (next_live _ _ _ _ false _ (Some start) LA VI Mid GB QB)).
Qed.
Lemma advance choices inputs result (xs:seq C.sample) i0 i1 i2 rest s0 s1 s2 :
 generated_lo_run choices inputs=Some result ->
 samples inputs=cat xs (i0::i1::i2::rest) ->
 R.eval_module choices (F.Cycle (size xs).+1) 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 R.eval_module choices (F.Cycle (size xs).+2) 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 ready_pair s0 s1 -> conditional (Some s0) (Some s1) s2 -> ready_pair s1 s2.
Proof.
 move=> Run Split Mid WB [V0 [V1 Live]] Next.
 have At1:samples inputs=cat (rcons xs i0) (i1::i2::rest).
 { by rewrite Split -cats1 -mathcomp.ssreflect.seq.catA. }
 have At2:samples inputs=cat (rcons (rcons xs i0) i1) (i2::rest).
 { by rewrite Split -!cats1 -!mathcomp.ssreflect.seq.catA. }
 have [N1 [T1 _]]:=timing _ _ _ _ _ _ Run At1.
 have [N2 [T2 _]]:=timing _ _ _ _ _ _ Run At2.
 have Low1:C.lookup 2%num i1=Some [::false].
 { rewrite T1. have E:=ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ N1. rewrite !size_rcons. rewrite !size_rcons in E. exact E. }
 have Low2:C.lookup 2%num i2=Some [::false].
 { rewrite T2. have E:=ResetExecution.ResetExecution.actual_reset_samples _ _ _ Run _ N2. rewrite !size_rcons. rewrite !size_rcons in E. exact E. }
 have [m [Root1 [R1 _]]]:=sample_reset _ _ _ _ _ _ _ Mid Low1.
 have [s [Root [Reset [Master [Sync _]]]]]:=sample_reset _ _ _ _ _ _ _ WB Low2.
 have Prior:cold (values (Some s1))=false by rewrite /values Root1; exact R1.
 have G:gate (Some s0) (Some s1) s2.
 { rewrite /gate Root. split;last exact (fun _=>Prior).
   split;first by rewrite Reset. split.
   - move=> Empty. rewrite Empty in Prior. discriminate Prior.
   split;first by rewrite Prior.
   split;first exact (fun _=>Prior).
   exact (Logic.eq_trans Master (Logic.eq_sym Reset)). }
 exact (conj V1 (next_live _ _ _ _ false _ (Some s0) Live V0 WB G (Next Live))).
Qed.
Print Assumptions base.
Print Assumptions advance.
End CSRPortPrefixBase.
