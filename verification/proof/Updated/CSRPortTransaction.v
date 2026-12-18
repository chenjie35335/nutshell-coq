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
From NutUpdated Require Import DUTAdd64Cone CSRPortThreeView CSRPortIssueEnable CSRPortReferenceAddress
 CSRPortUImm CSRPortOpcode CSRPortLocal CSRPortOwnerFlow.
Module CSRPortTransaction.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortOpcode.CSRPortOpcode CSRPortDecode.CSRPortDecode.
Module A := CSRPortReferenceAddress.CSRPortReferenceAddress.
Module Three := CSRPortThreeView.CSRPortThreeView.
Module W := CSRPortIssueEnable.CSRPortIssueEnable.
Module I := CSRPortUImm.CSRPortUImm.
Module O := CSRPortOpcode.CSRPortOpcode.
Module ALU := CSRPortALU.CSRPortALU.
Module LocalFacts := CSRPortLocal.CSRPortLocal.
Module Flow := CSRPortOwnerFlow.CSRPortOwnerFlow.
(* Producer-side packet obligations remain at the issue/EX register boundary.
   RVZicsr.scala selects InstrI for all six instructions. *)
Definition packet f x :=
 Store.acc 8355%num x = sext 52 (A.address (instruction (Store.acc 76023%num x))) /\
 Store.acc 8366%num x = from_nat 7 (f3 f).
Definition reads f x y :=
 match f with
 | RW => Store.acc 76027%num x = Store.acc 30773%num y
 | RS => Store.acc 76027%num x = Store.acc 30773%num y /\ Store.acc 76932%num x = Store.acc 45407%num y
 | RC => Store.acc 76027%num x = Store.acc 30773%num y /\ Store.acc 76932%num x = Store.acc 46612%num y
 | RWI => True
 | RSI => Store.acc 76932%num x = Store.acc 47823%num y
 | RCI => Store.acc 76932%num x = Store.acc 49028%num y
 end.
Definition fetched f y :=
 active y 11610%num = true /\ opcode (Store.acc 19145%num y) = literal32 f.
Definition matched f x y :=
 Store.acc 78886%num x = Store.acc 19671%num y /\
 Store.acc 76025%num x = from_nat 7 (f3 f) /\
 ALU.ex_request x = drive f y /\
 (forall g, active y (reference_gate g) = same g f) /\
 Store.acc 79007%num x = W.control x /\ Store.acc 78911%num x = W.control x.
Lemma projected word : Three.adr (Three.src (sext 52 (A.address word))) = A.address word.
Proof.
 have Len : size (A.address word) = 12 by rewrite /A.address size_extract.
 rewrite /Three.adr /Three.src !Flow.bottom !dut_fit_uint_low.
 rewrite (low_low _ (leqnn 12)) (low_low _ (Logic.eq_refl true : 12<=64))
   (low_low _ (Logic.eq_refl true : 12<=64)).
 unfold sext. apply low_size_cat. exact Len.
Qed.
Lemma any f y : ALU.operands y -> opcode (Store.acc 19145%num y) = literal32 f -> A.decoded y = true.
Proof.
 move=> P E. have One := O.control y f P. rewrite E onehot in One.
 have Same : same f f = true by rewrite /same eqxx.
 rewrite Same in One. unfold A.decoded. destruct f; cbn [reference_gate] in One; by rewrite One ?orbT.
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Triple.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Lemma align f : ALU.operands y -> fetched f y ->
 Store.acc 19145%num y = instruction (Store.acc 76023%num x) /\
 Store.acc 19671%num y = A.address (instruction (Store.acc 76023%num x)) /\
 Store.acc 26367%num y = immediate (Store.acc 76023%num x) /\
 (forall g, active y (reference_gate g) = same g f).
Proof.
 move=> P [Live Code]. have Hit := any f y P Code.
 have Snap := PCPortRegisters.PCPortRegisters.snap u.
 have [Eq _] := Three.committed v w u (negbTE Live) (not_nop f _ Code).
 split; first exact Eq.
 have Addr := A.reference Snap Live Hit. have Imm := I.actual Snap Live Hit.
 unfold lane_store in Eq |- *. rewrite Eq in Addr Imm. split; first exact Addr.
 split; first by rewrite Imm; exact (I.projection _).
 move=> g. exact (Logic.eq_trans (O.control y g P)
    (Logic.eq_trans (f_equal (group g) Code) (onehot g f))).
Qed.
Theorem transaction f : ALU.operands x -> ALU.operands y -> fetched f y ->
 packet f x -> reads f x y -> matched f x y.
Proof.
 move=> X Y F [Src Func] Read.
 have [_ [Addr [Imm Gates]]] := align f Y F.
 have Snap := PCPortRegisters.PCPortRegisters.snap v.
 have [Root [_ Op]] := Three.ports Snap.
 have [En Fix] := W.strobes Snap.
 have D : Store.acc 76025%num x = from_nat 7 (f3 f).
 { unfold lane_store in Func |- *. rewrite Op Func. apply dut_fit_at_width. exact (size_from_nat _ _). }
 split.
 - unfold lane_store in Src,Addr |- *. by rewrite Root Src projected Addr.
 split; first exact D.
 split.
 - apply (O.request f x y D). destruct f; cbn [reads] in Read; cbn [incoming]; first exact Read.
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
End CSRPortTransaction.
