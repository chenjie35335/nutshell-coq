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
From NutFixed Require Import CSRPortEventBanks CSRPortEventCapture.
From NutFixed Require Import RFPortObservation RFPortCSRHistory.
Module CSRPortEventOrigin.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Module G := CSRPortEventBanks.CSRPortEventBanks.
Module Lock := CSRPortEventCapture.CSRPortEventCapture.
Module A := LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp R.eval_module.
Lemma initial choices sample states b :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc (G.reg b) (C.current_values st) = zeros (G.width b) /\
 Store.acc (G.reg b) (C.next_registers st) = zeros (G.width b).
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ G.checked (G.listed b).
 exact (RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num)
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (G.declared b) Q Frame Init).
Qed.
Definition value b (origin:option Store.t):=
 if origin is Some issuer then Lock.fresh b issuer else zeros 1.
Theorem history choices init start xs states past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states past ->
 forall phase sample final (u:edge_view choices phase states sample final) b,
 Lock.held b (lane_store u)=value b (RFCSRIssue.issued past).
Proof.
 move=> Init Log.
 induction Log as [|pre prev prior i next st Log IH Eval Root];move=>phase sample final u b.
 - have [st [Root [_ Z]]]:=initial _ _ _ b Init.
   have P:=N.all_list_member _ _ _ _ Lock.paths (G.listed b).
   have Eq:=path_value (PCPortRegisters.PCPortRegisters.snap u) _ _ _ _ P.
   have Carry:=G.carry u b st Root.
   unfold Lock.held,lane_store. unfold lane_store in Carry.
   rewrite Eq Carry Z. by destruct b.
 - have [v _]:=successful_edge_view _ _ _ _ _ Eval.
   rewrite (view_root v) in Root. have Same:=Some_inj Root. subst st.
   rewrite (Lock.step v u b).
   change (Lock.captured b (lane_store v)=value b (RFCSRIssue.issued (lane_store v::prior))).
   rewrite /Lock.captured. cbn [RFCSRIssue.issued].
   case:(is_zero (Store.acc 8924%num (lane_store v)));first exact (IH _ _ _ v b).
   reflexivity.
Qed.
Print Assumptions history.
End CSRPortEventOrigin.
