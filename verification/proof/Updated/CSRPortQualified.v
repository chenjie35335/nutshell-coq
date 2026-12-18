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
From NutUpdated Require Import CSRPortPlainFrame CSRPortPlainRead CSRPortQueuePacket CSRPortPlainDecision
 CSRPortReadSources CSRPortAnchors.
From NutUpdated Require RFPortCSRXLen.
From NutUpdated Require Import CSRPortNonzero CSRPortPlainDispatch.
From NutUpdated Require Import CSRPortPrivAccess CSRPortPlainAccess.
Module CSRPortQualified.
Import CSRPortPlainDispatch.CSRPortPlainDispatch CSRPortQueueRead.CSRPortQueueRead
 CSRPortQueuePush.CSRPortQueuePush.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode
 CSRPortIssueRegisters.CSRPortIssueRegisters CSRPortIssueCapture.CSRPortIssueCapture
 CSRPortDecoderPaths.CSRPortDecoderPaths CSRPortDecoderFault.CSRPortDecoderFault
 CSRPortQueueDecode.CSRPortQueueDecode CSRPortOwnedOperation.CSRPortOwnedOperation
 CSRPortTransaction.CSRPortTransaction CSRPortPlainFrame.CSRPortPlainFrame
 CSRPortPlainRead.CSRPortPlainRead CSRPortReadSources.CSRPortReadSources
 CSRPortPlainDecision.CSRPortPlainDecision CSRPortAnchors.CSRPortAnchors.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition allowed x y f := CSRPortPlainAccess.CSRPortPlainAccess.requests_write f y = true -> authorized x y.
Lemma allow_read {choices phase states state te} (snap:S.snapshot choices phase states state te) x f :
 let y:=C.current_values state in
 frame x y -> allowed x y f -> reads f x y -> matched f x y ->
 forall r, CSRPortPlainMatch.CSRPortPlainMatch.eligible x y f (register r) (number r).
Proof.
 move=> y Frame Valid Reads Match.
 case Bad:(CSRPortPrivAccess.CSRPortPrivAccess.insufficient x y).
 - case E:(CSRPortPlainAccess.CSRPortPlainAccess.requests_write f y).
   + exact (policy snap x f Frame (Valid E) Reads Match).
   + move=> r. have [_ [_ [_ [_ [Width [Len [Size _]]]]]]]:=Frame.
     exact (CSRPortPrivAccess.CSRPortPrivAccess.read_without_privilege snap x _ f _
       (CSRPortPlainDecision.CSRPortPlainDecision.member r) (CSRPortPlainDecision.CSRPortPlainDecision.regular r) Width Size Len (proj1 Match) Bad E).
 - exact (policy snap x f Frame (fun _ _ => Bad) Reads Match).
Qed.
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Theorem dispatch inputs result init start xs f :
 generated_lo_run choices inputs = Some result ->
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 CSRPortIssueOrigin.CSRPortIssueOrigin.execute choices start xs = Some older ->
 size xs < R.input_count inputs -> i0 = ResetExecution.ResetExecution.P.cycle_sample inputs (size xs) ->
 R.eval_module choices p0 1 [::lo_module_0] (0%num) [::] older i0 false = Some s0 ->
 R.eval_module choices p1 1 [::lo_module_0] (0%num) [::] s0 i1 false = Some s1 ->
 R.eval_module choices p2 1 [::lo_module_0] (0%num) [::] s1 i2 false = Some s2 ->
 fetched f y ->
 Store.acc 8366%num x <> zeros 7 ->
 aligned x y /\
 (selected y -> prior p1 s0 s1 -> RFPortCSRXLen.CSRXLen.rv64 y ->
  allowed x y f -> gpr f x y -> accepted f x y).
Proof.
 move=> Run Init Trace Bound Sample EX Mid WB Fetch.
 have [Frame _] := evidence v w u inputs result init start xs f Run Init Trace Bound Sample EX Mid WB Fetch.
 have [issue [Past [Saved [Code Continue]]]] := owned v w u f init start xs Init Trace EX WB Fetch.
 have [packet [p [Origin [Fields [Pattern [U Rest]]]]]] :=
   CSRPortQueueDecode.CSRPortQueueDecode.decode _ _ _ _ _ _ Init Past Code.
 move=> NZ.
 have [ph [states [st [te [Snapshot Eq]]]]]:=source_snapshot _ _ _ _ _ _ Origin.
 subst packet.
 have FromIssue:fresh Func issue = C.fit (Fuint 7) (decoded Op p (C.current_values st)).
 { change (C.fit (Fuint 7) (Store.acc (output Op) issue) =
           C.fit (Fuint 7) (decoded Op p (C.current_values st))). by rewrite Fields. }
 have Live:C.fit (Fuint 7) (decoded Op p (C.current_values st)) <> zeros 7.
 { move=> Zero. apply NZ. exact (Logic.eq_trans (Saved Func) (Logic.eq_trans FromIssue Zero)). }
 have [K Value]:=CSRPortNonzero.CSRPortNonzero.operating Snapshot p f Pattern Live.
 have Fnc:fresh Func issue = from_nat 7 (f3 f).
 { rewrite FromIssue Value. apply dut_fit_at_width. exact (size_from_nat _ _). }
 have Packed:=CSRPortQueuePacket.CSRPortQueuePacket.packed _ _ _ _ _ _ _ Origin Fields Pattern K Fnc.
 have Link : Store.acc 76023%num x = C.fit (Fuint 64) (CSRPortIssueCapture.CSRPortIssueCapture.held Inst x) :=
   path_value (PCPortRegisters.PCPortRegisters.snap v) _ _ _ _ EventPortSignals.EventPortSignals.dut.
 have Word : Store.acc 76023%num x = fresh Inst issue.
 { rewrite Link (Saved Inst). unfold fresh. cbn [CSRPortIssueRegisters.CSRPortIssueRegisters.width]. apply fitted_twice. }
 have Src: Store.acc 8355%num x = sext 52 (A.address (instruction (Store.acc 76023%num x))).
 { rewrite Word. exact (Logic.eq_trans (Saved Right) (proj1 Packed)). }
 have [_ [Addr _]]:=align v w u f (operands u WB) Fetch.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have [Root _]:=Three.ports Snap.
 have Same: Store.acc 78886%num x = Store.acc 19671%num y.
 { unfold lane_store in Src,Addr |- *. by rewrite Root Src projected Addr. }
 have Len:size (Store.acc 19671%num y) = 12 by rewrite Addr /A.address size_extract.
 split.
 - split; first exact Same. split;first exact Len.
   have [En Fix]:=W.strobes Snap. have X:=proj1 (operands v EX).
   unfold lane_store in X |- *. rewrite En X. exact (CSRPortPlainMatch.CSRPortPlainMatch.control_width x).
 - move=> [r Hit] Prior Mode Priv G.
   have Read:=source v w u r f Prior WB Mode Hit Same G.
   have Match:=Continue Packed Read.
   split;first exact Match. split;first exact Len.
   exact (allow_read (PCPortRegisters.PCPortRegisters.snap u) x f Frame Priv Read Match).
Qed.
End Triple.
Print Assumptions allow_read.
Print Assumptions dispatch.
End CSRPortQualified.
