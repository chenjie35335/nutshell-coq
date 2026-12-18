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
From NutUpdated Require Import CSRPortRS1Prior CSRPortRS1Bank CSRPortZeroHistory CSRPortOpcode
 CSRPortReadSources RFPortJoint RFPortObservation RFPortRun DUTAdd64Cone.
Module CSRPortOperands.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortOpcode.CSRPortOpcode
 CSRPortReadSources.CSRPortReadSources CSRPortRS1Prior.CSRPortRS1Prior.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Definition index x := CSRPortDecode.CSRPortDecode.immediate (Store.acc 76023%num x).
Definition forwarded accept choices start path states x :=
 exists stores, RFObservation.logged choices start path states stores /\
 earlier accept stores /\
 Store.acc 76027%num x = CSRPortRS1Bank.CSRPortRS1Bank.select (values stores) (index x).
Definition required accept choices start path states x f :=
 match f with RW | RS | RC => forwarded accept choices start path states x | _ => True end.
Theorem register accept (Valid:RFJoint.proved accept)
 {choices phase previous sample states} (u:edge_view choices phase previous sample states)
 init start path x :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start path states ->
 Store.acc 11599%num (lane_store u) = zeros 64 ->
 Store.acc 26367%num (lane_store u) = index x ->
 forwarded accept choices start path states x ->
 Store.acc 76027%num x = Store.acc 30773%num (lane_store u).
Proof.
 move=> Init Trace Zero Imm [stores [Log [Earlier Val]]].
 have [st [Root [_ Hist]]]:=RFTrace.replay _ _ _ _ _ Init Trace.
 rewrite (view_root u) in Root. have Eq:=Some_inj Root. subst st.
 have W:size (Store.acc 26367%num (lane_store u)) = 5
   by rewrite Imm /index /CSRPortDecode.CSRPortDecode.immediate dut_fit_uint_low size_low.
 have Read:=CSRPortRS1Prior.CSRPortRS1Prior.operand accept Valid _ _ _ _ _ _ _ _ _
   (PCPortRegisters.PCPortRegisters.snap u) Init Hist Log Earlier Zero W.
 unfold lane_store in Imm |- *. by rewrite Read Imm Val.
Qed.
Theorem operand accept (Valid:RFJoint.proved accept)
 {choices phase previous sample states} (u:edge_view choices phase previous sample states)
 init start path x f :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start path states ->
 Store.acc 11599%num (lane_store u) = zeros 64 ->
 Store.acc 26367%num (lane_store u) = index x ->
 required accept choices start path states x f ->
 gpr f x (lane_store u).
Proof.
 move=> Init Trace Zero Imm. destruct f; try (move=> _;exact Logic.I);
 exact (register accept Valid u init start path x Init Trace Zero Imm).
Qed.
Print Assumptions operand.
End CSRPortOperands.
