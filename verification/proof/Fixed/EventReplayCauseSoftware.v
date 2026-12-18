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
From NutFixed Require Import CSRPortPhysical FixedCSRReadResult FixedCSRPlain FixedCSRBank
 FixedCSRRaw FixedCSRConstants FixedCSRReadPorts FixedCSRMaskValue FixedCSRPrefixWires.
From NutFixed Require Import CSRPortOpcode CSRPortUniform CSRPortPlainRead CSRPortOldBank
 CSRPortArithmetic FixedCSRPresence FixedCSRXLen.
Module EventReplayCauseSoftware.
Import CheckerRows.CheckerRows RFPortCSRBinding.CSRBinding CSRPortPhysical.CSRPortPhysical
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortArithmetic.CSRPortArithmetic
 CSRPortALU.CSRPortALU CSRPortOpcode.CSRPortOpcode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp entries.
Definition cell (sup:bool):=if sup then CSRPortUniform.CSRPortUniform.UScause else CSRPortUniform.CSRPortUniform.UMcause.
Definition address sup:=CSRPortUniform.CSRPortUniform.addr (cell sup).
Definition old_d (sup:bool) x:=read x (if sup then 76575%num else 76581%num).
Definition old_r (sup:bool) y:=read y (if sup then 11073%num else 11501%num).
Definition update (f:form) old reg imm:=match f with
 | RW=>norm reg | RS=>union old reg | RC=>inter old (invert reg)
 | RWI=>norm imm | RSI=>union old imm | RCI=>inter old (invert imm) end.
Definition core sup x f:=update f (old_d sup x) (Store.acc 76039%num x)
 (expand (immediate (Store.acc 76035%num x))).
Definition spec sup y f:=update f (old_r sup y) (Store.acc 30773%num y)
 (expand (Store.acc 26367%num y)).
Lemma listed sup:address sup \in FixedCSRPresence.FixedCSRPresence.keys.
Proof. destruct sup;vm_compute;reflexivity. Qed.
Lemma ordinary sup:(FixedCSRPrefixWires.FixedCSRPrefixWires.code==address sup)=false.
Proof. destruct sup;reflexivity. Qed.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma dut sup:Store.acc 78898%num s=address sup -> Store.acc 76944%num s=old_d sup s.
Proof.
 move=> A. rewrite (CSRPortPlainRead.CSRPortPlainRead.actual snap) /choice A.
 have D:=CSRPortUniform.CSRPortUniform.dut snap (cell sup).
 destruct sup;exact D.
Qed.
Lemma reference sup k:FixedCSRXLen.FixedCSRXLen.rv64 s -> Store.acc 19671%num s=address sup ->
 Store.acc (FixedCSRReadPorts.FixedCSRReadPorts.result k) s=old_r sup s.
Proof.
 move=> Mode A.
 have Present:FixedCSRReadResult.FixedCSRReadResult.implemented (Store.acc 19671%num s).
 { rewrite A. exact (CSRPortOldBank.CSRPortOldBank.member _ _ (listed sup)). }
 have Other:(FixedCSRPrefixWires.FixedCSRPrefixWires.code==Store.acc 19671%num s)=false
   by rewrite A ordinary.
 rewrite (FixedCSRReadResult.FixedCSRReadResult.actual snap k Mode Present Other) A.
 have D:=CSRPortUniform.CSRPortUniform.reference snap (cell sup).
 destruct sup;exact D.
Qed.
Definition encode (f:form) old reg imm:=match f with
 | RW=>Slots (Replace reg) Inactive Inactive Inactive Inactive Inactive
 | RS=>Slots Inactive (SetBits old reg) Inactive Inactive Inactive Inactive
 | RC=>Slots Inactive Inactive (ClearBits old reg) Inactive Inactive Inactive
 | RWI=>Slots Inactive Inactive Inactive (Replace imm) Inactive Inactive
 | RSI=>Slots Inactive Inactive Inactive Inactive (SetBits old imm) Inactive
 | RCI=>Slots Inactive Inactive Inactive Inactive Inactive (ClearBits old imm) end.
Lemma arithmetic f old reg imm:data (encode f old reg imm)=update f old reg imm.
Proof.
 destruct f;cbn [encode update data evaluate];
 rewrite ?both ?left_id ?right_id ?twice;try reflexivity;
 unfold union,inter;by rewrite ?twice.
Qed.
Theorem compute_d sup f:Store.acc 78898%num s=address sup ->
 Store.acc 76037%num s=from_nat 7 (f3 f) ->
 data (ex_request s)=core sup s f.
Proof.
 move=> A F0. rewrite /core -arithmetic /ex_request F0 (dut sup A).
 destruct f;reflexivity.
Qed.
Theorem compute_r sup f:FixedCSRXLen.FixedCSRXLen.rv64 s ->Store.acc 19671%num s=address sup ->
 data (drive f s)=spec sup s f.
Proof.
 move=> Mode A. rewrite /spec -arithmetic.
 have Use k:=reference sup k Mode A.
 destruct f;try reflexivity.
 - have O:=Use FixedCSRReadPorts.FixedCSRReadPorts.SourceRS. cbn [FixedCSRReadPorts.FixedCSRReadPorts.result] in O. rewrite -O. reflexivity.
 - have O:=Use FixedCSRReadPorts.FixedCSRReadPorts.SourceRC. cbn [FixedCSRReadPorts.FixedCSRReadPorts.result] in O. rewrite -O. reflexivity.
 - have O:=Use FixedCSRReadPorts.FixedCSRReadPorts.SourceRSI. cbn [FixedCSRReadPorts.FixedCSRReadPorts.result] in O. rewrite -O. reflexivity.
 have O:=Use FixedCSRReadPorts.FixedCSRReadPorts.SourceRCI. cbn [FixedCSRReadPorts.FixedCSRReadPorts.result] in O. rewrite -O. reflexivity.
Qed.
End Current.
Print Assumptions compute_d.
Print Assumptions compute_r.
End EventReplayCauseSoftware.
