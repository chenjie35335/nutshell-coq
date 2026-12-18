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

From NutFixed Require Import EventPortSignals EventPortDelay.
From NutFixed Require Import EventPortShared CSRPortFetchPage CSRPortOpcode CSRPortCommandTable
 CSRPortReturnTest CSRPortAlternate CSRPortReturnBoundary FixedCSRForeignBindings CSRPortAtomInverse CSRPortXRetSignal.
Module CSRPortCommandCommit.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortReturnBoundary.CSRPortReturnBoundary CSRPortReturnTest.CSRPortReturnTest CSRPortAlternate.CSRPortAlternate
 CSRPortOpcode.CSRPortOpcode CSRPortCommandTable.CSRPortCommandTable.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Signals.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem quiet:active s 19315%num=false ->
 active s 65822%num=false /\ active s 65828%num=false /\ active s 65837%num=false.
Proof.
 move=> Low.
 have Eq:=EventPortShared.EventPortShared.shared snap.
 change (~~is_zero (Store.acc 19315%num s)=(~~is_zero (Store.acc 65822%num s)) || ((~~is_zero (Store.acc 65828%num s)) || ((~~is_zero (Store.acc 65834%num s)) || ((~~is_zero (Store.acc 65837%num s)) || ((~~is_zero (Store.acc 70270%num s)) || ((~~is_zero (Store.acc 70608%num s)) || ((~~is_zero (Store.acc 70614%num s)) || ((~~is_zero (Store.acc 70621%num s)) || ((~~is_zero (Store.acc 70629%num s)) || ((~~is_zero (Store.acc 70649%num s)) || ((~~is_zero (Store.acc 70675%num s)) || ((~~is_zero (Store.acc 72336%num s)) || ((~~is_zero (Store.acc 75862%num s)) || ((~~is_zero (Store.acc 75864%num s)) || false)))))))))))))) in Eq.
 unfold active in Low |- *. rewrite Low in Eq. symmetry in Eq.
 have [E Rest]:=proj1 (Bool.orb_false_iff _ _) Eq.
 have [P Rest1]:=proj1 (Bool.orb_false_iff _ _) Rest.
 have [_ Rest2]:=proj1 (Bool.orb_false_iff _ _) Rest1.
 exact (conj E (conj P (proj1 (proj1 (Bool.orb_false_iff _ _) Rest2)))).
Qed.
Lemma tags : active s 11610%num=true -> active s 65837%num=false ->
 machine s= (bits32 Mret == low 32 (Store.acc 19145%num s)) /\
 supervisor s= (bits32 Sret == low 32 (Store.acc 19145%num s)).
Proof.
 move=> Live Low.
 have Off:CSRPortXRetSignal.CSRPortXRetSignal.denied s=false.
 { case Q: (CSRPortXRetSignal.CSRPortXRetSignal.denied s);last reflexivity.
   have No:=CSRPortXRetSignal.CSRPortXRetSignal.asserted snap Live Q.
   by rewrite /active No in Low. }
 have [M S0]:=CSRPortReturnTest.CSRPortReturnTest.commands snap.
 rewrite /CSRPortXRetSignal.CSRPortXRetSignal.denied /active M S0 in Off.
 have MM:machine s=CSRPortReturnTest.CSRPortReturnTest.encoded s test45115 /\
    supervisor s=CSRPortReturnTest.CSRPortReturnTest.encoded s test45344.
 { unfold machine,supervisor,active.
   case:(CSRPortReturnTest.CSRPortReturnTest.encoded s test45115) in Off |- *;
   case:(CSRPortReturnTest.CSRPortReturnTest.encoded s test45344) in Off |- *;
   case:(is_zero (Store.acc 45128%num s)) in Off |- *;
   case:(is_zero (Store.acc 45354%num s)) in Off |- *;try discriminate; by split. }
 rewrite (proj1 MM) (proj2 MM) /CSRPortReturnTest.CSRPortReturnTest.encoded.
 split.
 - change ((bits32 Mret==low 32 (andB (Store.acc 19145%num s) (ones 32)))=(bits32 Mret==low 32 (Store.acc 19145%num s))).
   by rewrite (CSRPortAtomInverse.CSRPortAtomInverse.keep 32 _ (ones 32) Logic.eq_refl).
 - change ((bits32 Sret==low 32 (andB (Store.acc 19145%num s) (ones 32)))=(bits32 Sret==low 32 (Store.acc 19145%num s))).
   by rewrite (CSRPortAtomInverse.CSRPortAtomInverse.keep 32 _ (ones 32) Logic.eq_refl).
Qed.
End Signals.
Section Three.
Context {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2).
Local Notation ex := (lane_store v).
Local Notation obs := (lane_store u).
Theorem actual : active obs 11610%num=true -> active obs 65828%num=false ->
 Store.acc 19145%num obs=instruction (Store.acc 76035%num ex).
Proof.
 move=> Live Off.
 have SU:=PCPortRegisters.PCPortRegisters.snap u.
 have Fetch:=CSRPortFetchPage.CSRPortFetchPage.actual SU.
 change (active obs 65828%num=(active obs 11610%num && ~~active obs 75730%num)) in Fetch.
 rewrite Off Live andTb /active negbK in Fetch.
 have [Fire Valid]:=EventPortCommit.EventPortCommit.commit_capture v w u (negbTE Live).
 have [_ Transfer]:=EventPortDelay.EventPortDelay.instruction v w u Fire.
 have I:=EventPortSignals.EventPortSignals.instruction SU (negbTE Live) (Logic.eq_sym Fetch).
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 unfold lane_store in Transfer |- *. by rewrite I Transfer (path_value Snap _ _ _ _ EventPortSignals.EventPortSignals.dut).
Qed.
End Three.
Print Assumptions actual.
Print Assumptions tags.
End CSRPortCommandCommit.
