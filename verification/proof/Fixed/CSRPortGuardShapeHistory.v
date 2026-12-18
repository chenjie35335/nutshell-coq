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
From NutFixed Require Import CSRPortGuardShapeStep.
Module CSRPortGuardShapeHistory.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortGuardShapeStep.CSRPortGuardShapeStep.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma remainder choices rest :
 forall index start, saved start ->
 forall states, R.execute_samples choices index [::lo_module_0] (0%num) rest start = Some states ->
 saved states.
Proof.
 elim: rest=> [|x xs IH] index start Saved states Trace.
 - change (Some start = Some states) in Trace. have Same:=Some_inj Trace. subst states. exact Saved.
 - cbn [R.execute_samples] in Trace.
   case Ev:(R.eval_module choices (F.Cycle index) 1 [::lo_module_0] (0%num) [::] start x false)=>[next|] in Trace; last discriminate.
   exact (IH index.+1 next (proj1 (step _ _ _ _ _ Saved Ev)) states Trace).
Qed.
Theorem actual {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2)
 init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 R.execute_samples choices 0 [::lo_module_0] 0%num xs start=Some older ->
 R.eval_module choices p0 1 [::lo_module_0] 0%num [::] older i0 false=Some s0 ->
 R.eval_module choices p1 1 [::lo_module_0] 0%num [::] s0 i1 false=Some s1 ->
 R.eval_module choices p2 1 [::lo_module_0] 0%num [::] s1 i2 false=Some s2 ->
 sources (lane_store u).
Proof.
 move=> Init Trace EX Mid WB.
 have Prev:=remainder choices xs 0 start (initial _ _ _ Init) older Trace.
 have [A _]:=step _ _ _ _ _ Prev EX.
 have [B _]:=step _ _ _ _ _ A Mid.
 exact (proj2 (step _ _ _ _ _ B WB) _ (view_root u)).
Qed.
Print Assumptions actual.
End CSRPortGuardShapeHistory.
