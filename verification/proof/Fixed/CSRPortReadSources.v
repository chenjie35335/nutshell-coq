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
From NutFixed Require Import CSRPortPlainRead CSRPortAnchors CSRPortTransaction CSRPortOpcode.
From NutFixed Require FixedCSRWriterBindings FixedCSRReadPorts FixedCSRPlain FixedCSRXLen FixedCSRStateFrame.
Module CSRPortReadSources.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortPlainRead.CSRPortPlainRead
 CSRPortAnchors.CSRPortAnchors.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp R.eval_module.
Definition slot r := match r with
 | MScratch=>FixedCSRWriterBindings.FixedCSRWriterBindings.MScratch
 | SScratch=>FixedCSRWriterBindings.FixedCSRWriterBindings.SScratch
 | Config0=>FixedCSRWriterBindings.FixedCSRWriterBindings.PmpCfg0
 | Config1=>FixedCSRWriterBindings.FixedCSRWriterBindings.PmpCfg1
 | Addr3=>FixedCSRWriterBindings.FixedCSRWriterBindings.PmpAddr3
 | Addr2=>FixedCSRWriterBindings.FixedCSRWriterBindings.PmpAddr2
 | Addr1=>FixedCSRWriterBindings.FixedCSRWriterBindings.PmpAddr1
 | Addr0=>FixedCSRWriterBindings.FixedCSRWriterBindings.PmpAddr0
 | Config3=>FixedCSRWriterBindings.FixedCSRWriterBindings.PmpCfg3
 | Config2=>FixedCSRWriterBindings.FixedCSRWriterBindings.PmpCfg2
 | STVec=>FixedCSRWriterBindings.FixedCSRWriterBindings.STVec
 | SCounterEn=>FixedCSRWriterBindings.FixedCSRWriterBindings.SCounterEn
end.
Local Notation lhs := FixedCSRReadPorts.FixedCSRReadPorts.result.
Lemma address r : FixedCSRPlain.FixedCSRPlain.addr (slot r) = from_nat 12 (number r).
Proof. by destruct r. Qed.
Lemma reg_id r : FixedCSRStateFrame.FixedCSRStateFrame.register (slot r) = spec r.
Proof. by destruct r. Qed.
Section Read.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma ref_value k r :
 FixedCSRXLen.FixedCSRXLen.rv64 s ->
 Store.acc 19671%num s = from_nat 12 (number r) ->
 Store.acc (lhs k) s = CSRPortData.CSRPortData.read s (spec r).
Proof.
 move=> Mode Addr.
 have K:=FixedCSRPlain.FixedCSRPlain.source snap (slot r) k Mode (Logic.eq_trans Addr (Logic.eq_sym (address r))).
 rewrite (reg_id r) in K. rewrite /CSRPortData.CSRPortData.read /CSRPortData.CSRPortData.norm
   ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact K.
Qed.
End Read.
Import CSRPortOpcode.CSRPortOpcode.
Definition gpr f x y := match f with
 | RW | RS | RC => Store.acc 76039%num x = Store.acc 30773%num y
 | _ => True end.
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Theorem source r f :
 prior p1 s0 s1 ->
 R.eval_module choices p2 1 [::lo_module_0] (0%num) [::] s1 i2 false = Some s2 ->
 FixedCSRXLen.FixedCSRXLen.rv64 y ->
 Store.acc 19671%num y = from_nat 12 (number r) ->
 Store.acc 78898%num x = Store.acc 19671%num y ->
 gpr f x y -> CSRPortTransaction.CSRPortTransaction.reads f x y.
Proof.
 move=> Prior WB Mode Addr Same Reg.
 have Old k: Store.acc 76944%num x = Store.acc (lhs k) y.
 { have D:=old (PCPortRegisters.PCPortRegisters.snap v) r (Logic.eq_trans Same Addr).
   have Y:=ref_value (PCPortRegisters.PCPortRegisters.snap u) k r Mode Addr.
   exact (Logic.eq_trans D (Logic.eq_sym (Logic.eq_trans Y (linked v w u Prior WB r)))). }
 destruct f.
 - exact Reg.
 - exact (conj Reg (Old FixedCSRReadPorts.FixedCSRReadPorts.SourceRS)).
 - exact (conj Reg (Old FixedCSRReadPorts.FixedCSRReadPorts.SourceRC)).
 - exact Logic.I.
 - exact (Old FixedCSRReadPorts.FixedCSRReadPorts.SourceRSI).
 - exact (Old FixedCSRReadPorts.FixedCSRReadPorts.SourceRCI).
Qed.
End Triple.
Print Assumptions source.
End CSRPortReadSources.
