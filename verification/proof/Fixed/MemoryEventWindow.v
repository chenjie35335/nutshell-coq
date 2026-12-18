From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoRunPrefixSamples.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot TLBExecution
 RFPortObservation RFPortJointThree ActualEdgeSnapshot MemoryExceptionRunScope MemoryLaneReference
 CSRPortModeTime CSRPortData CSRPortTrapPulse CSRPortEventRequests.
Module MemoryEventWindow.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane LoRunPrefixSamples.LoRunPrefixSamples
 CSRPortModeTime.CSRPortModeTime CSRPortData.CSRPortData CSRPortTrapPulse.CSRPortTrapPulse
 MemoryExceptionRunScope.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma issued z:lsb z=true -> is_zero z=false.
Proof. by case:z=>[|[] bs]. Qed.
Section History.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Lemma no_overlap load:
 windows choices inputs CSRPortEventRequests.CSRPortEventRequests.aligned ->
 supported load choices inputs result.
Proof.
 move=> Links start stores state Init Log Root On.
 destruct stores as [|y [|w [|x past]]];try exact I.
 have [st [te Snap]]:=S.observed _ _ _ Run.
 rewrite (S.root Snap) in Root. have E:=Some_inj Root. subst state.
 have [Live Clear]:=MemoryLaneReference.clear Snap load On.
 have [p [prev [i0 [s0 [i1 [s1 [i2 [v [wv [uv H]]]]]]]]]]:=
    RFJointThree.window choices inputs start (samples inputs) _ y w x past [::] ltac:(by rewrite cats0) Log.
 have [X [W [U [Split [Trace [EX [Mid [WB _]]]]]]]]:=H.
 have Link:=Links _ _ _ _ _ _ _ _ _ _ v wv uv Init Split Trace EX Mid WB.
 have Agree:=transfer v wv uv Link.
 have Pulse:=pulse (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v).
 change (active (lane_store v) 77895%num=((sync (lane_store v) || irq (lane_store v)) &&
  active (lane_store v) 75994%num)) in Pulse.
 have Eq:=view_root uv. rewrite (S.root Snap) in Eq.
 have Final:lane_store uv=C.current_values st by rewrite /lane_store (Some_inj Eq).
 change (active (C.current_values st) 19315%num=false) in Clear.
 rewrite Pulse Final Clear andbF in Agree.
 rewrite X. move=> _ _ Accept.
 have Use:active (lane_store v) 75994%num=true:=negbT (issued _ Accept).
 rewrite Use andbT in Agree.
 exact (proj1 (Bool.orb_false_iff _ _) Agree).
Qed.
Theorem both:
 windows choices inputs (CSRPortEventRequests.CSRPortEventRequests.conditions choices) ->
 lo_assert_backend_wbu_checker_checker_assert_3_84 choices (R.observation_phase inputs) (C.final_state result) /\
 lo_assert_backend_wbu_checker_checker_assert_87 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Events. have A:=CSRPortEventRequests.CSRPortEventRequests.derive _ _ Events.
 exact (conj (assertion84 _ _ _ Run (no_overlap false A)) (assertion87 _ _ _ Run (no_overlap true A))).
Qed.
End History.
Print Assumptions both.
End MemoryEventWindow.
