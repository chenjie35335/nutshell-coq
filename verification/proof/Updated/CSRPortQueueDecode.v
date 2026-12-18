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
From NutUpdated Require Import CSRPortOpcode CSRPortPattern CSRPortQueueRead CSRPortQueuePush CSRPortQueueOrigin
 CSRPortIssueRegisters CSRPortIssueCapture CSRPortIssueOrigin CSRPortDecoderOverride CSRPortDecoderFault CSRPortDecoderPaths
 DUTAdd64Cone.
Module CSRPortQueueDecode.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode CSRPortQueueRead.CSRPortQueueRead
 CSRPortQueuePush.CSRPortQueuePush CSRPortIssueRegisters.CSRPortIssueRegisters
 CSRPortIssueCapture.CSRPortIssueCapture CSRPortDecoderPaths.CSRPortDecoderPaths
 CSRPortDecoderOverride.CSRPortDecoderOverride CSRPortDecoderFault.CSRPortDecoderFault.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition from_queue choices start xs issue packet p :=
 exists prefix sample suffix before after (v:edge_view choices (F.Cycle (size prefix)) before sample after) slot,
 xs = prefix ++ sample :: suffix /\
 CSRPortIssueOrigin.CSRPortIssueOrigin.execute choices start prefix = Some before /\
 R.eval_module choices (F.Cycle (size prefix)) 1 [::lo_module_0] (0%num) [::] before sample false = Some after /\
 is_zero (Store.acc 8924%num (lane_store v)) = false /\ issue = lane_store v /\
 Store.acc 312%num issue = PCPortQueue.PCPortQueue.index slot /\
 CSRPortQueueOrigin.CSRPortQueueOrigin.pushed choices start prefix slot p packet.
Lemma source_snapshot choices start xs issue packet p :
 from_queue choices start xs issue packet p ->
 exists phase states state te, S.snapshot choices phase states state te /\ C.current_values state = packet.
Proof.
 move=> [prefix [sample [suffix [before [after [v [slot [_ [_ [_ [_ [_ [_ Push]]]]]]]]]]]]].
 destruct Push as [pre [x [post [s0 [s1 [u [_ [_ [_ [_ [_ Eq]]]]]]]]]]].
 exists (F.Cycle (size pre)),s1,(view_state u),(view_types u).
 split; first exact (PCPortRegisters.PCPortRegisters.snap u). exact (Logic.eq_sym Eq).
Qed.
Lemma zero f : opcode (instruction (C.fit (Fuint 64) (zeros 64))) <> literal32 f.
Proof. destruct f; vm_compute; discriminate. Qed.
Theorem decode choices init start xs issue f :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 CSRPortIssueOrigin.CSRPortIssueOrigin.captured choices start xs issue ->
 opcode (instruction (fresh Inst issue)) = literal32 f ->
 exists packet p, from_queue choices start xs issue packet p /\
 (forall z, Store.acc (output z) issue = decoded z p packet) /\
 pattern f (Store.acc (word p) packet) /\
 fresh Unit issue = from_nat 3 3 /\
 (clear p packet -> Store.acc (kind p) packet = from_nat 4 4 /\ fresh Func issue = from_nat 7 (f3 f)).
Proof.
 move=> Init [prefix [sample [suffix [before [after [v [List [Run [Eval [En At]]]]]]]]]] Code.
 have NZ:Store.acc 8978%num issue <> zeros 64.
 { move=> Z. apply (zero f). rewrite -Z. exact Code. }
 rewrite At in NZ.
 have [slot [p [packet [Pos [Push Fields]]]]] :=
   CSRPortQueueOrigin.CSRPortQueueOrigin.provenance _ _ _ prefix Init _ _ _ _ v Run NZ.
 rewrite -At in Pos Fields.
 have Origin:from_queue choices start xs issue packet p.
 { exists prefix,sample,suffix,before,after,v,slot.
   exact (conj List (conj Run (conj Eval (conj En (conj At (conj Pos Push)))))). }
 exists packet,p. split; first exact Origin. split; first exact Fields.
 have [phase [states [st [te [Snap Eq]]]]] := source_snapshot _ _ _ _ _ _ Origin.
 subst packet.
 have Ins : fresh Inst issue = C.fit (Fuint 64) (Store.acc (word p) (C.current_values st)).
 { change (C.fit (Fuint 64) (Store.acc (output Instruction) issue) = C.fit (Fuint 64) (Store.acc (word p) (C.current_values st))).
   rewrite Fields (word_value Snap). exact (fitted_twice _ _). }
 rewrite Ins in Code.
 have Pattern:=CSRPortPattern.CSRPortPattern.lift _ _ Code.
 split; first exact Pattern.
 have [U Decode]:=overrides Snap p f Pattern.
 split.
 - change (C.fit (Fuint 3) (Store.acc (output FunctionalUnit) issue) = from_nat 3 3).
   by rewrite Fields U.
 move=> Clean. have [K F]:=Decode (normal Snap p Clean).
 split; first exact K.
 change (C.fit (Fuint 7) (Store.acc (output Op) issue) = from_nat 7 (f3 f)).
 rewrite Fields F. apply dut_fit_at_width. apply size_from_nat.
Qed.
Print Assumptions decode.
End CSRPortQueueDecode.
