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
Module CSRPortResetWarm.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Module WB := EventPortCommitRegisters.EventPortCommitRegisters.
Module Commit := EventPortCommit.EventPortCommit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma initial choices sample states bank :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc (WB.reg bank) (C.current_values state) = [::false] /\
 Store.acc (WB.reg bank) (C.next_registers state) = [::false].
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ WB.checked (WB.listed bank).
 exact (RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num)
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (WB.declared bank) Q Frame Init).
Qed.
Definition idle states := forall st, C.state_at [::] states = Some st ->
 is_zero (Store.acc (8990%num) (C.current_values st)) = true.
Lemma startup choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 idle states /\ forall x next,
 R.eval_module choices (F.Cycle 0) 1 [::lo_module_0] (0%num) [::] states x false = Some next ->
 idle next /\ forall y after,
 R.eval_module choices (F.Cycle 1) 1 [::lo_module_0] (0%num) [::] next y false = Some after ->
 idle after.
Proof.
 move=> Init.
 have [st [Root [Now Later]]] := initial choices sample states WB.ValidCommit Init.
 have [st' [Root' [_ Zero]]] := initial choices sample states WB.ValidWB Init.
 split.
 - move=> state. rewrite Root => [[<-]]. change (is_zero (Store.acc (WB.reg WB.ValidCommit) (C.current_values st)) = true). by rewrite Now.
 move=> x next Eval. have [v _] := successful_edge_view _ _ _ _ _ Eval.
 split.
 - move=> state. rewrite (view_root v) => [[<-]].
   change (is_zero (Store.acc (WB.reg WB.ValidCommit) (lane_store v)) = true).
   by rewrite (WB.carry v _ st Root) Later.
 move=> y after Step. have [u _] := successful_edge_view _ _ _ _ _ Step.
 move=> state. rewrite (view_root u) => [[<-]].
 change (is_zero (Store.acc (WB.reg WB.ValidCommit) (lane_store u)) = true).
 case E:(is_zero (Store.acc (WB.reg WB.ValidCommit) (lane_store u))); first reflexivity.
 have Snap := PCPortRegisters.PCPortRegisters.snap v.
 have Bit : TE.vtyp (8321%num) (view_types v) = Fuint 1 :=
    wire Snap _ _ (N.all_list_member _ _ _ _ Commit.bits1 ltac:(right;by left)).
 have Live := WB.live v WB.ValidCommit u Bit E.
 change (is_zero (C.fit (Fuint 1) (Store.acc (8321%num) (lane_store v)))=false) in Live.
 have Link : Store.acc (8321%num) (lane_store v) =
    C.fit (Fuint 1) (Store.acc (WB.reg WB.ValidWB) (lane_store v)) :=
    path_value Snap _ _ _ _ Commit.wb_valid.
 by rewrite Link (WB.carry v _ st' Root') Zero in Live.
Qed.
Print Assumptions startup.
End CSRPortResetWarm.
