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
From NutUpdated Require Import CSRPortQueueDecode CSRPortOwnedOperation CSRPortQueuePush CSRPortQueueRead
 CSRPortDecoderPaths CSRPortDecoderOverride CSRPortDecoderFault CSRPortOpcode CSRPortTransaction
 CSRPortIssueOrigin CSRPortIssueRegisters CSRPortIssueCapture CSRPortReferenceAddress DUTAdd64Cone.
From NutUpdated Require RFPortCSRRight RFPortCSRInputs.
Module CSRPortQueuePacket.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode CSRPortQueueRead.CSRPortQueueRead
 CSRPortQueuePush.CSRPortQueuePush CSRPortIssueRegisters.CSRPortIssueRegisters
 CSRPortIssueCapture.CSRPortIssueCapture CSRPortDecoderPaths.CSRPortDecoderPaths
 CSRPortDecoderOverride.CSRPortDecoderOverride CSRPortDecoderFault.CSRPortDecoderFault
 CSRPortQueueDecode.CSRPortQueueDecode CSRPortOwnedOperation.CSRPortOwnedOperation
 CSRPortTransaction.CSRPortTransaction.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma packed choices start xs issue packet p f :
 from_queue choices start xs issue packet p ->
 (forall z, Store.acc (output z) issue = decoded z p packet) ->
 pattern f (Store.acc (word p) packet) ->
 Store.acc (kind p) packet = from_nat 4 4 -> fresh Func issue = from_nat 7 (f3 f) ->
 decode_issue f issue.
Proof.
 move=> Origin Fields Pattern Kind FuncCode.
 have [phase [states [st [te [Snap Eq]]]]] := source_snapshot _ _ _ _ _ _ Origin.
 subst packet.
 have [K [R I]]:=RFPortCSRInputs.RFCSRInputs.packet Snap p f Kind Pattern.
 destruct Origin as [pre [i [suffix [before [after [v [slot [_ [_ [_ [_ [At _]]]]]]]]]]]].
 subst issue.
 have KindIssue:=Logic.eq_trans (Fields SrcKind) K.
 have RegIssue:=Logic.eq_trans (Fields RfSrc) R.
 have ImmIssue:=Logic.eq_trans (Fields Immediate) I.
 have Bypass:=RFPortCSRRight.RFCSRRight.immediate (PCPortRegisters.PCPortRegisters.snap v) KindIssue RegIssue.
 split;last exact FuncCode.
 have EqWord:fresh Inst (lane_store v) = decoded Instruction p (C.current_values st).
 { change (C.fit (Fuint 64) (Store.acc (output Instruction) (lane_store v)) = decoded Instruction p (C.current_values st)).
   rewrite Fields. exact (fitted_twice _ _). }
 rewrite EqWord.
 change (C.fit (Fuint 64) (Store.acc 8925%num (lane_store v)) =
   sext 52 (extract 31 20 (instruction (decoded Instruction p (C.current_values st))))).
 change (Store.acc 8925%num (lane_store v) = low 64 (Store.acc (output Immediate) (lane_store v))) in Bypass.
 rewrite Bypass ImmIssue -dut_fit_uint_low fitted_twice.
 apply dut_fit_at_width. by rewrite size_sext size_extract.
Qed.
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Theorem operation f init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 CSRPortIssueOrigin.CSRPortIssueOrigin.execute choices start xs = Some older ->
 R.eval_module choices p0 1 [::lo_module_0] (0%num) [::] older i0 false = Some s0 ->
 R.eval_module choices p2 1 [::lo_module_0] (0%num) [::] s1 i2 false = Some s2 ->
 fetched f y ->
 exists issue packet p,
   from_queue choices start xs issue packet p /\
   pattern f (Store.acc (word p) packet) /\
   Store.acc 8367%num x = from_nat 3 3 /\
   (clear p packet -> reads f x y -> matched f x y).
Proof.
 move=> Init Prefix EX WB Fetch.
 have [issue [Past [Saved [Code Continue]]]] := owned v w u f init start xs Init Prefix EX WB Fetch.
 have [packet [p [Origin [Fields [Pattern [U Rest]]]]]] :=
   CSRPortQueueDecode.CSRPortQueueDecode.decode _ _ _ _ _ _ Init Past Code.
 exists issue,packet,p. split; first exact Origin. split; first exact Pattern.
 split; first exact (Logic.eq_trans (Saved Unit) U).
 move=> Clean. have [K F]:=Rest Clean.
 exact (Continue (packed _ _ _ _ _ _ _ Origin Fields Pattern K F)).
Qed.
End Triple.
Print Assumptions packed.
Print Assumptions operation.
End CSRPortQueuePacket.
