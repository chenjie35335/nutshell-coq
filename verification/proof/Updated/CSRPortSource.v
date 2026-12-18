From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutProof Require Import UpdatedNutCoreModel LoRootInstances.
From NutUpdated Require Import CSRPortALU CSRPortIntent CSRPortLocal CSRPortWriteHistory
 CSRPortPairs CSRPortMatched CSRPortWrites.
Import CSRPortALU.CSRPortALU CSRPortIntent.CSRPortIntent CSRPortLocal.CSRPortLocal
 CSRPortWrites.CSRPortWrites.
Module CSRPortSource.

Definition previous (q:option Store.t) (f:Store.t -> option request) :=
 match q with None => None | Some s => f s end.
(* The two stores here are distinct evaluation results, two edges apart.
   The request slots are instruction forms and pre-ALU source operands. *)
Definition corresponding q p s :=
 control q p s /\
 previous q mscratch_issue = mscratch_reference s /\
 previous q sscratch_issue = sscratch_reference s /\
 previous q pmpcfg0_issue = pmpcfg0_reference s /\
 previous q pmpcfg1_issue = pmpcfg1_reference s.
Definition source_gates older prev current :=
 match LoCircuit.LoCircuit.state_at [::] current with
 | Some now => corresponding (CSRPortWriteHistory.CSRPortWriteHistory.values older) (CSRPortWriteHistory.CSRPortWriteHistory.values prev) (LoCircuit.LoCircuit.current_values now)
 | None => False
 end.
Definition source_protocol choices inputs :=
 CSRPortPairs.CSRPortPairs.protocol source_gates choices (0%num) [::lo_module_0] inputs.

Definition valid q := match q with None => True | Some s => facts s end.
Lemma project q p s :
 valid q -> facts s -> corresponding q p s -> CSRPortWriteHistory.CSRPortWriteHistory.matched q p s.
Proof.
 move=> Old [Operands [M [S [P0 P1]]]] [Reset [L0 [L1 [L2 L3]]]].
 split; first exact Reset.
 have [_ R0] := mscratch_projection s Operands M.
 have [_ R1] := sscratch_projection s Operands S.
 have [_ R2] := pmpcfg0_projection s Operands P0.
 have [_ R3] := pmpcfg1_projection s Operands P1.
 unfold aligns. rewrite -R0 -R1 -R2 -R3 -L0 -L1 -L2 -L3.
 destruct q as [x|]; last by repeat split.
 destruct Old as [O [A [B [D E]]]].
 exact (conj (Logic.eq_sym (proj1 (mscratch_projection x O A)))
    (conj (Logic.eq_sym (proj1 (sscratch_projection x O B)))
    (conj (Logic.eq_sym (proj1 (pmpcfg0_projection x O D)))
          (Logic.eq_sym (proj1 (pmpcfg1_projection x O E)))))).
Qed.

Lemma step older prev current :
 valid (CSRPortWriteHistory.CSRPortWriteHistory.values older) -> good current -> source_gates older prev current ->
 CSRPortWriteHistory.CSRPortWriteHistory.gates older prev current.
Proof.
 unfold good,source_gates,CSRPortWriteHistory.CSRPortWriteHistory.gates. case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
 exact (project _ _ _).
Qed.
Lemma good_values current : good current -> valid (CSRPortWriteHistory.CSRPortWriteHistory.values (Some current)).
Proof.
 unfold good,CSRPortWriteHistory.CSRPortWriteHistory.values. case: (LoCircuit.LoCircuit.state_at [::] current) => [st|] //.
Qed.

Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma samples choices xs : forall index older prev,
 valid (CSRPortWriteHistory.CSRPortWriteHistory.values older) -> good prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples source_gates choices index [::lo_module_0] (0%num) xs older prev ->
 CSRPortPairs.CSRPortPairs.quiet_samples CSRPortWriteHistory.CSRPortWriteHistory.gates choices index [::lo_module_0] (0%num) xs older prev.
Proof.
 elim: xs => [|x tail IH] index older prev Old Before Source; first exact I.
 move=> next Eval. have [Now Rest] := Source next Eval.
 have Good := evaluation choices (LoFormalExpr.LoFormalExpr.Cycle index) prev x false next Eval.
 exact (conj (step _ _ _ Old Good Now) (IH _ _ _ (good_values prev Before) Good Rest)).
Qed.
Theorem source_to_ports choices inputs :
 source_protocol choices inputs -> CSRPortWriteHistory.CSRPortWriteHistory.protocol choices inputs.
Proof.
 move=> Source id ports statements Found trace state Init.
 have [Here Tail] := Source _ _ _ Found _ Init.
 have Good := evaluation choices LoFormalExpr.LoFormalExpr.Initial [::] _ true state Init.
 exact (conj (step None None state I Good Here) (samples choices trace 0 None state I Good Tail)).
Qed.
Print Assumptions source_to_ports.

Theorem lo_assert_backend_wbu_checker_checker_assert_70_17_source : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_70_17 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Source.
 exact (lo_assert_backend_wbu_checker_checker_assert_70_17_matched choices inputs result Run Along (source_to_ports choices inputs Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_70_17_source.

Theorem lo_assert_backend_wbu_checker_checker_assert_69_18_source : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_69_18 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Source.
 exact (lo_assert_backend_wbu_checker_checker_assert_69_18_matched choices inputs result Run Along (source_to_ports choices inputs Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_69_18_source.

Theorem lo_assert_backend_wbu_checker_checker_assert_67_20_source : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_67_20 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Source.
 exact (lo_assert_backend_wbu_checker_checker_assert_67_20_matched choices inputs result Run Along (source_to_ports choices inputs Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_67_20_source.

Theorem lo_assert_backend_wbu_checker_checker_assert_49_38_source : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 source_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_49_38 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Along Source.
 exact (lo_assert_backend_wbu_checker_checker_assert_49_38_matched choices inputs result Run Along (source_to_ports choices inputs Source)).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_49_38_source.
End CSRPortSource.
