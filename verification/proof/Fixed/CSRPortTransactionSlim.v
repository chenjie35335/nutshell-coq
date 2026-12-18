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
From NutFixed Require Import DUTAdd64Cone CSRPortThreeView CSRPortIssueEnable CSRPortReferenceAddress
 CSRPortUImm CSRPortOpcode CSRPortLocal CSRPortOwnerFlow.
Module CSRPortTransactionSlim.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode.
(* Producer-side packet obligations remain at the issue/EX register boundary.
   RVZicsr.scala selects InstrI for all six instructions. *)
Definition packet f x :=
 Store.acc 8355%num x = sext 52 (CSRPortReferenceAddress.CSRPortReferenceAddress.address (instruction (Store.acc 76035%num x))) /\
 Store.acc 8366%num x = from_nat 7 (f3 f).
Definition reads f x y :=
 match f with
 | RW => Store.acc 76039%num x = Store.acc 30773%num y
 | RS => Store.acc 76039%num x = Store.acc 30773%num y /\ Store.acc 76944%num x = Store.acc 45407%num y
 | RC => Store.acc 76039%num x = Store.acc 30773%num y /\ Store.acc 76944%num x = Store.acc 46612%num y
 | RWI => True
 | RSI => Store.acc 76944%num x = Store.acc 47823%num y
 | RCI => Store.acc 76944%num x = Store.acc 49028%num y
 end.
Definition fetched f y :=
 active y 11610%num = true /\ opcode (Store.acc 19145%num y) = literal32 f.
Definition matched f x y :=
 Store.acc 78898%num x = Store.acc 19671%num y /\
 Store.acc 76037%num x = from_nat 7 (f3 f) /\
 CSRPortALU.CSRPortALU.ex_request x = drive f y /\
 (forall g, active y (reference_gate g) = same g f) /\
 Store.acc 79019%num x = CSRPortIssueEnable.CSRPortIssueEnable.control x /\ Store.acc 78923%num x = CSRPortIssueEnable.CSRPortIssueEnable.control x.
Lemma projected word : CSRPortThreeView.CSRPortThreeView.adr (CSRPortThreeView.CSRPortThreeView.src (sext 52 (CSRPortReferenceAddress.CSRPortReferenceAddress.address word))) = CSRPortReferenceAddress.CSRPortReferenceAddress.address word.
Proof.
 have Len : size (CSRPortReferenceAddress.CSRPortReferenceAddress.address word) = 12 by rewrite /CSRPortReferenceAddress.CSRPortReferenceAddress.address size_extract.
 rewrite /CSRPortThreeView.CSRPortThreeView.adr /CSRPortThreeView.CSRPortThreeView.src !CSRPortOwnerFlow.CSRPortOwnerFlow.bottom !dut_fit_uint_low.
 rewrite (low_low _ (leqnn 12)) (low_low _ (Logic.eq_refl true : 12<=64))
   (low_low _ (Logic.eq_refl true : 12<=64)).
 unfold sext. apply low_size_cat. exact Len.
Qed.
Lemma any f y : CSRPortALU.CSRPortALU.operands y -> opcode (Store.acc 19145%num y) = literal32 f -> CSRPortReferenceAddress.CSRPortReferenceAddress.decoded y = true.
Proof.
 move=> P E. have One := CSRPortOpcode.CSRPortOpcode.control y f P. rewrite E onehot in One.
 have Same : same f f = true by rewrite /same eqxx.
 rewrite Same in One. unfold CSRPortReferenceAddress.CSRPortReferenceAddress.decoded. destruct f; cbn [reference_gate] in One; by rewrite One ?orbT.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Lemma align f : CSRPortALU.CSRPortALU.operands y -> fetched f y ->
 Store.acc 19145%num y = instruction (Store.acc 76035%num x) /\
 Store.acc 19671%num y = CSRPortReferenceAddress.CSRPortReferenceAddress.address (instruction (Store.acc 76035%num x)) /\
 Store.acc 26367%num y = immediate (Store.acc 76035%num x) /\
 (forall g, active y (reference_gate g) = same g f).
Proof.
 move=> P [Live Code]. have Hit := any f y P Code.
 have Snap := PCPortRegisters.PCPortRegisters.snap u.
 have [Eq _] := CSRPortThreeView.CSRPortThreeView.committed v w u (negbTE Live) (not_nop f _ Code).
 split; first exact Eq.
 have Addr := CSRPortReferenceAddress.CSRPortReferenceAddress.reference Snap Live Hit. have Imm := CSRPortUImm.CSRPortUImm.actual Snap Live Hit.
 unfold lane_store in Eq |- *. rewrite Eq in Addr Imm. split; first exact Addr.
 split; first by rewrite Imm; exact (CSRPortUImm.CSRPortUImm.projection _).
 move=> g. exact (Logic.eq_trans (CSRPortOpcode.CSRPortOpcode.control y g P)
    (Logic.eq_trans (f_equal (group g) Code) (onehot g f))).
Qed.
Theorem transaction f : CSRPortALU.CSRPortALU.operands x -> CSRPortALU.CSRPortALU.operands y -> fetched f y ->
 packet f x -> reads f x y -> matched f x y.
Proof.
 move=> X Y F [Src Func] Read.
 have [_ [Addr [Imm Gates]]] := align f Y F.
 have Snap := PCPortRegisters.PCPortRegisters.snap v.
 have [Root [_ Op]] := CSRPortThreeView.CSRPortThreeView.ports Snap.
 have [En Fix] := CSRPortIssueEnable.CSRPortIssueEnable.strobes Snap.
 have D : Store.acc 76037%num x = from_nat 7 (f3 f).
 { unfold lane_store in Func |- *. rewrite Op Func. apply dut_fit_at_width. exact (size_from_nat _ _). }
 split.
 - unfold lane_store in Src,Addr |- *. by rewrite Root Src projected Addr.
 split; first exact D.
 split.
 - apply (CSRPortOpcode.CSRPortOpcode.request f x y D). destruct f; cbn [reads] in Read; cbn [incoming]; first exact Read.
   + exact Read.
   + exact Read.
   + exact (Logic.eq_sym Imm).
   + exact (conj (Logic.eq_sym Imm) Read).
   + exact (conj (Logic.eq_sym Imm) Read).
 split; first exact Gates. have Word := proj1 X.
 unfold lane_store in Word |- *. rewrite Fix En Word. split; reflexivity.
Qed.
End Triple.
Print Assumptions align.
Print Assumptions transaction.
End CSRPortTransactionSlim.
