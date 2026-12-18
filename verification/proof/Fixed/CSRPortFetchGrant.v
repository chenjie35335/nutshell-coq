From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import TLBExecution RFPortObservation RFPortProduct RFPortJointGranted RFPortJointGrant
 CSRPortOpcode CSRPortHistoryCriteria CSRPortTransaction CSRPortData.
Module CSRPortFetchGrant.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortOpcode.CSRPortOpcode
 CSRPortHistoryCriteria.CSRPortHistoryCriteria CSRPortTransaction.CSRPortTransaction.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem actual {choices phase previous i states} (v:edge_view choices phase previous i states)
 inputs start path x f :
 ProtocolRun.initial_run choices inputs start ->
 fetched f (lane_store v) -> eligible choices start path states x f.
Proof.
 move=> Init [Enabled _].
 have Grant:grant choices start path states x.
 { move=> u w past Log. apply (RFJointGranted.actual _ _ _ _ _ _ _ _ _ _ Init Log).
   have [p [prev [j [uv [_ [Value _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   have Root:=view_root uv. rewrite (view_root v) in Root. have Same:=Some_inj Root.
   rewrite Value /lane_store -Same. exact (negbTE Enabled). }
 by destruct f.
Qed.
Print Assumptions actual.
End CSRPortFetchGrant.
