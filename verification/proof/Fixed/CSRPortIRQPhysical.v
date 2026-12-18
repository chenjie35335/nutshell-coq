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
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import DUTAdd64Cone.
From NutFixed Require RFPortCSRBinding ForwardNodes.
From NutProof Require DecoderMaskProjection.
From NutFixed Require Import FixedCSRReadResult FixedCSRReadPorts FixedCSRPrefixWires FixedCSRPresence
 FixedCSRXLen CSRPortPlainRead CSRPortOpcode.
From NutFixed Require Import CSRPortPhysical CSRPortStored CSRPortUniform CSRPortGuardMasks CSRPortOldBank.
From NutFixed Require Import CSRPortViews CSRPortViewEvidence CSRPortPhysicalEvidence
 CSRPortHistoryUpdate CSRPortSelectors CSRPortWritePolicy CSRPortPlainAccess CSRPortIRQSlot CSRPortIRQSource CSRPortIRQPolicy
 CSRPortIRQFields CSRPortIRQExposure CSRPortIRQPorts.
Module CSRPortIRQPhysical.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFPortCSRBinding.CSRBinding
 CSRPortOpcode.CSRPortOpcode CSRPortPhysical.CSRPortPhysical.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Import CSRPortPlainAccess.CSRPortPlainAccess CSRPortIRQSlot.CSRPortIRQSlot.
Definition flags x y f n v :=
 CSRPortWritePolicy.CSRPortWritePolicy.hit y n=true -> match f with
 | RW | RWI=>True
 | _=>CSRPortIRQPolicy.CSRPortIRQPolicy.machine (CSRPortData.CSRPortData.read x v)
 end.
Definition restriction x y f :=
 flags x y f 772 76585%num /\ flags x y f 324 76587%num /\ flags x y f 836 76587%num /\
 CSRPortIRQSource.CSRPortIRQSource.condition x y f.
Section Pair.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store u).
Lemma matched_port r f :
 CSRPortStored.CSRPortStored.prior (CSRPortIRQFields.CSRPortIRQFields.row r) p1 (Some s0) s1 ->
 CSRPortData.CSRPortData.active x 76042%num=false ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 Store.acc 19671%num y=CSRPortIRQFields.CSRPortIRQFields.addr r ->
 CSRPortIRQFields.CSRPortIRQFields.shape r (CSRPortData.CSRPortData.read x (CSRPortPhysical.CSRPortPhysical.register (CSRPortIRQFields.CSRPortIRQFields.row r))) ->
 CSRPortOldBank.CSRPortOldBank.prior x y f.
Proof.
 move=> Live Warm WB A Clear.
 have L:=CSRPortStored.CSRPortStored.linked v w u (CSRPortIRQFields.CSRPortIRQFields.row r) Live Warm WB.
 have DX:=CSRPortIRQExposure.CSRPortIRQExposure.dut (PCPortRegisters.PCPortRegisters.snap v) r.
 have RY:=CSRPortIRQFields.CSRPortIRQFields.reference (PCPortRegisters.PCPortRegisters.snap u) r.
 have E:CSRPortOldBank.CSRPortOldBank.old x (Store.acc 19671%num y) =
   FixedCSRReadResult.FixedCSRReadResult.visible y (Store.acc 19671%num y).
 { rewrite A. rewrite L in RY. rewrite (CSRPortIRQFields.CSRPortIRQFields.agrees r _ Clear) in DX. exact (Logic.eq_trans DX (Logic.eq_sym RY)). }
 destruct f; try exact Logic.I; exact E.
Qed.
Theorem derive f :
 CSRPortHistoryUpdate.CSRPortHistoryUpdate.invIRQ (Some s0) s1 ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 CSRPortData.CSRPortData.active x 76042%num=false ->
 CSRPortSelectors.CSRPortSelectors.aligned x y ->
 selected y -> restriction x y f ->
 Store.acc 20533%num y = CSRPortIRQPorts.CSRPortIRQPorts.misa_reset ->
 CSRPortOldBank.CSRPortOldBank.prior x y f /\ CSRPortIRQSource.CSRPortIRQSource.condition x y f.
Proof.
 move=> [Inv _] WB Warm [_ [Len _]] [b [n [k Pick]]] [EnableOK [SIPok [MIPok Limits]]] Hist.
 split;last exact Limits.
 have [Member Hit]:=membership b y n k Pick.
 have Addr:=selected_address y n Len Hit.
 unfold addresses in Member. cbn [List.In] in Member.
 destruct Member as [E|[E|[E|[E|[E|[E|E]]]]]];last contradiction.
 - rewrite -E in Hit Addr. exact (CSRPortPhysicalEvidence.CSRPortPhysicalEvidence.unmasked v w u CSRPortUniform.CSRPortUniform.USatp f Inv Warm WB Addr).
 - rewrite -E in Hit Addr. refine (matched_port CSRPortIRQFields.CSRPortIRQFields.ISA f Inv Warm WB Addr _).
   have L:=CSRPortStored.CSRPortStored.linked v w u RMisa Inv Warm WB.
   have Y:=current (PCPortRegisters.PCPortRegisters.snap u) RMisa.
   exact (Logic.eq_trans (Logic.eq_sym L) (Logic.eq_trans (Logic.eq_sym Y) Hist)).
 - rewrite -E in Hit Addr. exact (CSRPortViewEvidence.CSRPortViewEvidence.projected v w u CSRPortViews.CSRPortViews.Sie f Inv Warm WB Addr).
 - rewrite -E in Hit Addr. have Good:=EnableOK Hit. destruct f;try exact Logic.I.
     exact (matched_port CSRPortIRQFields.CSRPortIRQFields.MIE RS Inv Warm WB Addr Good).
     exact (matched_port CSRPortIRQFields.CSRPortIRQFields.MIE RC Inv Warm WB Addr Good).
     exact (matched_port CSRPortIRQFields.CSRPortIRQFields.MIE RSI Inv Warm WB Addr Good).
     exact (matched_port CSRPortIRQFields.CSRPortIRQFields.MIE RCI Inv Warm WB Addr Good).
 - rewrite -E in Hit Addr. have Good:=SIPok Hit. destruct f;try exact Logic.I.
     exact (matched_port CSRPortIRQFields.CSRPortIRQFields.SIP RS Inv Warm WB Addr Good).
     exact (matched_port CSRPortIRQFields.CSRPortIRQFields.SIP RC Inv Warm WB Addr Good).
     exact (matched_port CSRPortIRQFields.CSRPortIRQFields.SIP RSI Inv Warm WB Addr Good).
     exact (matched_port CSRPortIRQFields.CSRPortIRQFields.SIP RCI Inv Warm WB Addr Good).
 - rewrite -E in Hit Addr. have Good:=MIPok Hit. destruct f;try exact Logic.I.
     exact (matched_port CSRPortIRQFields.CSRPortIRQFields.MIP RS Inv Warm WB Addr Good).
     exact (matched_port CSRPortIRQFields.CSRPortIRQFields.MIP RC Inv Warm WB Addr Good).
     exact (matched_port CSRPortIRQFields.CSRPortIRQFields.MIP RSI Inv Warm WB Addr Good).
     exact (matched_port CSRPortIRQFields.CSRPortIRQFields.MIP RCI Inv Warm WB Addr Good).
Qed.
End Pair.
Print Assumptions derive.
End CSRPortIRQPhysical.
