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
From NutUpdated Require Import CSRPortReadIso CSRPortPlainRead CSRPortAnchors CSRPortTransaction CSRPortOpcode.
From NutUpdated Require RFPortCSRReadback RFPortCSRPlain RFPortCSRXLen RFPortCSRColumns RFPortCSRPrefix.
Module CSRPortReadSources.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortPlainRead.CSRPortPlainRead
 CSRPortAnchors.CSRPortAnchors CSRPortReadIso.CSRPortReadIso.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp R.eval_module.
Definition column k := match k with
 | RS => RFPortCSRColumns.CSRColumns.RS
 | RC => RFPortCSRColumns.CSRColumns.RC
 | RSI => RFPortCSRColumns.CSRColumns.RSI
 | RCI => RFPortCSRColumns.CSRColumns.RCI end.
Section Read.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma ref_value k r :
 RFPortCSRXLen.CSRXLen.rv64 s ->
 Store.acc 19671%num s = from_nat 12 (number r) ->
 Store.acc (lhs k) s = CSRPortData.CSRPortData.read s (spec r).
Proof.
 move=> Mode Addr.
 have K:=RFPortCSRReadback.RFCSRReadback.reference snap (column k) Mode.
 have P:=RFPortCSRPlain.RFCSRPlain.old snap r (column k) Addr.
 have Eq : rhs k = RFPortCSRPrefix.CSRPrefix.slice (RFPortCSRPrefix.CSRPrefix.row (column k))
   by destruct k.
 have Reg : spec r = RFPortCSRPlain.RFCSRPlain.register r by destruct r.
 rewrite (same_read snap k) Eq K Reg. exact P.
Qed.
End Read.
Import CSRPortOpcode.CSRPortOpcode.
Definition gpr f x y := match f with
 | RW | RS | RC => Store.acc 76027%num x = Store.acc 30773%num y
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
 RFPortCSRXLen.CSRXLen.rv64 y ->
 Store.acc 19671%num y = from_nat 12 (number r) ->
 Store.acc 78886%num x = Store.acc 19671%num y ->
 gpr f x y -> CSRPortTransaction.CSRPortTransaction.reads f x y.
Proof.
 move=> Prior WB Mode Addr Same Reg.
 have Old k: Store.acc 76932%num x = Store.acc (lhs k) y.
 { have D:=old (PCPortRegisters.PCPortRegisters.snap v) r (Logic.eq_trans Same Addr).
   have Y:=ref_value (PCPortRegisters.PCPortRegisters.snap u) k r Mode Addr.
   exact (Logic.eq_trans D (Logic.eq_sym (Logic.eq_trans Y (linked v w u Prior WB r)))). }
 destruct f.
 - exact Reg.
 - exact (conj Reg (Old CSRPortReadIso.CSRPortReadIso.RS)).
 - exact (conj Reg (Old CSRPortReadIso.CSRPortReadIso.RC)).
 - exact Logic.I.
 - exact (Old CSRPortReadIso.CSRPortReadIso.RSI).
 - exact (Old CSRPortReadIso.CSRPortReadIso.RCI).
Qed.
End Triple.
Print Assumptions source.
End CSRPortReadSources.
