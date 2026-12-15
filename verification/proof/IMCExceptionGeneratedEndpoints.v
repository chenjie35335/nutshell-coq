From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require GPRPhaseOriginalBindings IMCMemoryObservationBoundary IMCMemoryConcreteEventSupport.
From NutProof Require OriginalALUAssertion OriginalCSRIdAssertions OriginalIBF101ProtocolConditional OriginalIntrNOFrontendIMCLegalConditional OriginalLSUAssertion OriginalMipCSRFrontendIMCLegalConditional OriginalMisaFrontendIMCLegalConditional OriginalPMPFrontendIMCLegalConditional OriginalSoftwareCSRFrontendIMCLegalConditional OriginalSupervisorCSRFrontendIMCLegalConditional OriginalTLBLevelZeroAssertion OriginalX0Assertion.
From NutProof Require IMCExceptionOwnerConditions IMCExceptionStatusEndpoints
 IMCExceptionSupervisorRun IMCExceptionCauseSuffix IMCExceptionX0Suffix
 IMCExceptionObservationBoundary IMCExceptionTvalRun IMCExceptionTerminalPayload
 IMCExceptionTerminalEvents IMCExceptionTerminalCause IMCExceptionPriorPC IMCExceptionTerminalGuards.
Module IMCExceptionGeneratedEndpoints.
(* Source integration, pending exact-source compilation and recursive checking.
   Every field keeps its own conditions. No blanket exception exclusion is
   introduced. The MTVAL alternatives are a union, not simultaneous premises.
   Current source coverage must never be reported as assertion acceptance. *)
Definition joint_conditions choices samples :=
 IMCExceptionOwnerConditions.IMCExceptionOwnerConditions.owner_conditions choices samples /\
 IMCExceptionObservationBoundary.IMCExceptionObservationBoundary.event_inputs choices samples.
Lemma joint_outcomes choices samples result :
 generated_lo_run choices samples=Some result -> joint_conditions choices samples ->
 IMCExceptionObservedRun.IMCExceptionObservedRun.outcomes choices samples
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
  (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run [Owners Events].
 exact(proj1(IMCExceptionOwnerConditions.IMCExceptionOwnerConditions.owner_groups choices samples result Run Owners Events)).
Qed.

Theorem generated_assert6 choices samples result :
 generated_lo_run choices samples=Some result ->
 IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.supported_run choices samples ->
 IMCExceptionTerminalGuards.IMCExceptionTerminalGuards.source_input choices samples false ->
 lo_assert_backend_wbu_checker_assert_91_6 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
  (LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Domain Last. exact(IMCExceptionTerminalGuards.IMCExceptionTerminalGuards.generated_instruction_from_sources choices samples result Run Domain Last). Qed.

Theorem generated_assert7 choices samples result :
 generated_lo_run choices samples=Some result ->
 IMCExceptionOwnerConditions.IMCExceptionOwnerConditions.earlier_owner_conditions choices samples ->
 IMCExceptionPriorPC.IMCExceptionPriorPC.earlier_events choices samples ->
 IMCExceptionTerminalGuards.IMCExceptionTerminalGuards.source_input choices samples true ->
 lo_assert_backend_wbu_checker_assert_90_7 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
  (LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Domain Earlier Last. exact(IMCExceptionTerminalGuards.IMCExceptionTerminalGuards.generated_pc_from_sources choices samples result Run Domain Earlier Last). Qed.

Theorem generated_assert8 choices samples result :
 generated_lo_run choices samples=Some result ->
 IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.supported_run choices samples ->
 IMCExceptionTerminalCause.IMCExceptionTerminalCause.cause_input choices samples ->
 lo_assert_backend_wbu_checker_assert_89_8 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
  (LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Domain Last. exact(IMCExceptionOwnerConditions.IMCExceptionOwnerConditions.terminal_cause choices samples result Run Domain Last). Qed.

Theorem generated_assert10 choices samples result :
 generated_lo_run choices samples=Some result ->
 IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.supported_run choices samples ->
 IMCExceptionTerminalEvents.IMCExceptionTerminalEvents.terminal_input choices samples ->
 lo_assert_backend_wbu_checker_assert_87_10 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
  (LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Domain Last. exact(IMCExceptionOwnerConditions.IMCExceptionOwnerConditions.terminal_valid choices samples result Run Domain Last). Qed.

Theorem generated_assert23 choices samples result :
 generated_lo_run choices samples=Some result ->
 IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.supported_run choices samples ->
 lo_assert_backend_wbu_checker_assert_74_23 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
  (LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Domain. exact(IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.generated_assert23 choices samples result Run Domain). Qed.

Theorem generated_assert39 choices samples result :
 generated_lo_run choices samples=Some result ->
 IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.supported_run choices samples ->
 lo_assert_backend_wbu_checker_assert_58_39 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
  (LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Domain. exact(IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.generated_assert39 choices samples result Run Domain). Qed.

Theorem generated_assert24 choices samples result :
 generated_lo_run choices samples=Some result ->
 IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.supported_run choices samples ->
 lo_assert_backend_wbu_checker_assert_73_24 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
  (LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Domain. exact(IMCExceptionSupervisorRun.IMCExceptionSupervisorRun.generated_assert24 choices samples result Run Domain). Qed.

Definition tval_conditions choices samples :=
 (IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.supported_run choices samples /\
  IMCExceptionX0Suffix.IMCExceptionX0Suffix.x0_input choices samples) \/
 (IMCExceptionOwnerConditions.IMCExceptionOwnerConditions.earlier_owner_conditions choices samples /\
  IMCExceptionObservationBoundary.IMCExceptionObservationBoundary.event_inputs choices samples /\
  IMCExceptionTvalRun.IMCExceptionTvalRun.memory_access_inputs choices samples /\
  IMCExceptionObservationBoundary.IMCExceptionObservationBoundary.format_inputs choices samples).
(* The suffix class already contains all zero-overwrite cases. *)
Lemma zero_tval_admissible choices samples :
 IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.supported_run choices samples ->
 IMCExceptionCauseSuffix.IMCExceptionCauseSuffix.zero_input choices samples ->
 tval_conditions choices samples.
Proof.
 move=>Domain Zero. left. split;first exact Domain.
 exact(IMCExceptionX0Suffix.IMCExceptionX0Suffix.from_zero choices samples Zero).
Qed.

Theorem generated_assert31 choices samples result :
 generated_lo_run choices samples=Some result ->
 tval_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_66_31 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
  (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run [[Domain X0]|[Owners [Events [Access Format]]]].
 - exact(IMCExceptionOwnerConditions.IMCExceptionOwnerConditions.x0_tval choices samples result Run Domain X0).
 - exact(IMCExceptionOwnerConditions.IMCExceptionOwnerConditions.memory_tval choices samples result Run Owners Events Access Format).
Qed.

Theorem generated_assert32 choices samples result :
 generated_lo_run choices samples=Some result ->
 IMCExceptionStatusEndpoints.IMCExceptionStatusEndpoints.supported_run choices samples ->
 IMCExceptionCauseSuffix.IMCExceptionCauseSuffix.suffix_input choices samples ->
 lo_assert_backend_wbu_checker_assert_65_32 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
  (LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Domain Suffix. exact(IMCExceptionOwnerConditions.IMCExceptionOwnerConditions.saved_cause choices samples result Run Domain Suffix). Qed.

Theorem generated_assert33 choices samples result :
 generated_lo_run choices samples=Some result ->
 joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_64_33 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
  (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run [Owners Events].
 exact(proj1(proj2(IMCExceptionOwnerConditions.IMCExceptionOwnerConditions.owner_groups choices samples result Run Owners Events))).
Qed.

Theorem generated_assert45 choices samples result :
 generated_lo_run choices samples=Some result ->
 IMCExceptionOwnerConditions.IMCExceptionOwnerConditions.earlier_owner_conditions choices samples ->
 IMCExceptionPriorPC.IMCExceptionPriorPC.earlier_events choices samples ->
 lo_assert_backend_wbu_checker_assert_52_45 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
  (LoCircuit.LoCircuit.final_state result).
Proof. move=>Run Owners Events. exact(IMCExceptionOwnerConditions.IMCExceptionOwnerConditions.earlier_pc choices samples result Run Owners Events). Qed.

Theorem generated_gpr_assertions choices samples result :
 generated_lo_run choices samples=Some result -> joint_conditions choices samples ->
 List.Forall (fun row=>GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.original_assert
  (GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number row) choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
  (LoCircuit.LoCircuit.final_state result)) GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows.
Proof.
 move=>Run Conditions. exact(proj1(proj2(joint_outcomes choices samples result Run Conditions))).
Qed.

(* Each GPR assertion exposes its original predicate for individual type and
   premise auditing. These projections add no condition to the family proof. *)
Theorem generated_assert46 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_51_46 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 46 31 8708%num 8709%num 9022%num 8538%num 9023%num 55510 55512 55511) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 0 right;left;reflexivity)).
Qed.

Theorem generated_assert47 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_50_47 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 47 30 8710%num 8711%num 9025%num 8540%num 9026%num 55506 55508 55507) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 1 right;left;reflexivity)).
Qed.

Theorem generated_assert48 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_49_48 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 48 29 8712%num 8713%num 9028%num 8542%num 9029%num 55502 55504 55503) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 2 right;left;reflexivity)).
Qed.

Theorem generated_assert49 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_48_49 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 49 28 8714%num 8715%num 9031%num 8544%num 9032%num 55498 55500 55499) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 3 right;left;reflexivity)).
Qed.

Theorem generated_assert50 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_47_50 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 50 27 8716%num 8717%num 9034%num 8546%num 9035%num 55494 55496 55495) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 4 right;left;reflexivity)).
Qed.

Theorem generated_assert51 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_46_51 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 51 26 8718%num 8719%num 9037%num 8548%num 9038%num 55490 55492 55491) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 5 right;left;reflexivity)).
Qed.

Theorem generated_assert52 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_45_52 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 52 25 8720%num 8721%num 9040%num 8550%num 9041%num 55486 55488 55487) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 6 right;left;reflexivity)).
Qed.

Theorem generated_assert53 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_44_53 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 53 24 8722%num 8723%num 9043%num 8552%num 9044%num 55482 55484 55483) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 7 right;left;reflexivity)).
Qed.

Theorem generated_assert54 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_43_54 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 54 23 8724%num 8725%num 9046%num 8554%num 9047%num 55478 55480 55479) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 8 right;left;reflexivity)).
Qed.

Theorem generated_assert55 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_42_55 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 55 22 8726%num 8727%num 9049%num 8556%num 9050%num 55474 55476 55475) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 9 right;left;reflexivity)).
Qed.

Theorem generated_assert56 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_41_56 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 56 21 8728%num 8729%num 9052%num 8558%num 9053%num 55470 55472 55471) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 10 right;left;reflexivity)).
Qed.

Theorem generated_assert57 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_40_57 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 57 20 8730%num 8731%num 9055%num 8560%num 9056%num 55466 55468 55467) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 11 right;left;reflexivity)).
Qed.

Theorem generated_assert58 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_39_58 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 58 19 8732%num 8733%num 9058%num 8562%num 9059%num 55462 55464 55463) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 12 right;left;reflexivity)).
Qed.

Theorem generated_assert59 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_38_59 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 59 18 8734%num 8735%num 9061%num 8564%num 9062%num 55458 55460 55459) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 13 right;left;reflexivity)).
Qed.

Theorem generated_assert60 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_37_60 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 60 17 8736%num 8737%num 9064%num 8566%num 9065%num 55454 55456 55455) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 14 right;left;reflexivity)).
Qed.

Theorem generated_assert61 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_36_61 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 61 16 8738%num 8739%num 9067%num 8568%num 9068%num 55450 55452 55451) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 15 right;left;reflexivity)).
Qed.

Theorem generated_assert62 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_35_62 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 62 15 8740%num 8741%num 9070%num 8570%num 9071%num 55446 55448 55447) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 16 right;left;reflexivity)).
Qed.

Theorem generated_assert63 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_34_63 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 63 14 8742%num 8743%num 9073%num 8572%num 9074%num 55442 55444 55443) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 17 right;left;reflexivity)).
Qed.

Theorem generated_assert64 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_33_64 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 64 13 8744%num 8745%num 9076%num 8574%num 9077%num 55438 55440 55439) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 18 right;left;reflexivity)).
Qed.

Theorem generated_assert65 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_32_65 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 65 12 8746%num 8747%num 9079%num 8576%num 9080%num 55434 55436 55435) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 19 right;left;reflexivity)).
Qed.

Theorem generated_assert66 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_31_66 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 66 11 8748%num 8749%num 9082%num 8578%num 9083%num 55430 55432 55431) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 20 right;left;reflexivity)).
Qed.

Theorem generated_assert67 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_30_67 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 67 10 8750%num 8751%num 9085%num 8580%num 9086%num 55426 55428 55427) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 21 right;left;reflexivity)).
Qed.

Theorem generated_assert68 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_29_68 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 68 9 8752%num 8753%num 9088%num 8582%num 9089%num 55422 55424 55423) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 22 right;left;reflexivity)).
Qed.

Theorem generated_assert69 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_28_69 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 69 8 8754%num 8755%num 9091%num 8584%num 9092%num 55418 55420 55419) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 23 right;left;reflexivity)).
Qed.

Theorem generated_assert70 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_27_70 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 70 7 8756%num 8757%num 9094%num 8586%num 9095%num 55414 55416 55415) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 24 right;left;reflexivity)).
Qed.

Theorem generated_assert71 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_26_71 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 71 6 8758%num 8759%num 9097%num 8588%num 9098%num 55410 55412 55411) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 25 right;left;reflexivity)).
Qed.

Theorem generated_assert72 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_25_72 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 72 5 8760%num 8761%num 9100%num 8590%num 9101%num 55406 55408 55407) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 26 right;left;reflexivity)).
Qed.

Theorem generated_assert73 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_24_73 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 73 4 8762%num 8763%num 9103%num 8592%num 9104%num 55402 55404 55403) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 27 right;left;reflexivity)).
Qed.

Theorem generated_assert74 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_23_74 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 74 3 8764%num 8765%num 9106%num 8594%num 9107%num 55398 55400 55399) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 28 right;left;reflexivity)).
Qed.

Theorem generated_assert75 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_22_75 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 75 2 8766%num 8767%num 9109%num 8596%num 9110%num 55394 55396 55395) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 29 right;left;reflexivity)).
Qed.

Theorem generated_assert76 choices samples result:
 generated_lo_run choices samples=Some result ->joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_21_76 choices(LoFormalCircuit.LoFormalCircuit.observation_phase samples)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(generated_gpr_assertions choices samples result Run Support)(GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 76 1 8768%num 8769%num 9112%num 8598%num 9113%num 55390 55392 55391) ltac:(unfold GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 30 right;left;reflexivity)).
Qed.

Theorem generated_assert78 choices samples result :
 generated_lo_run choices samples=Some result ->
 joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_19_78 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
  (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Conditions.
 have [PC [RF [Ins [EPC [Valid [Width Rest]]]]]]:=joint_outcomes choices samples result Run Conditions.
 exact(Width).
Qed.

Theorem generated_assert79 choices samples result :
 generated_lo_run choices samples=Some result ->
 joint_conditions choices samples ->
 IMCMemoryObservationBoundary.IMCMemoryObservationBoundary.observation_condition choices samples 79 IMCMemoryConcreteEventSupport.IMCMemoryConcreteEventSupport.store_payload_event ->
 lo_assert_backend_wbu_checker_assert_18_79 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
  (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Conditions Observation.
 have [PC [RF [Ins [EPC [Valid [Width [Data Rest]]]]]]]:=joint_outcomes choices samples result Run Conditions.
 exact(Data Observation).
Qed.

Theorem generated_assert80 choices samples result :
 generated_lo_run choices samples=Some result ->
 joint_conditions choices samples ->
 IMCMemoryObservationBoundary.IMCMemoryObservationBoundary.observation_condition choices samples 80 IMCMemoryConcreteEventSupport.IMCMemoryConcreteEventSupport.store_address_event ->
 lo_assert_backend_wbu_checker_assert_17_80 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
  (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Conditions Observation.
 have [PC [RF [Ins [EPC [Valid [Width [Data [Address Rest]]]]]]]]:=joint_outcomes choices samples result Run Conditions.
 exact(Address Observation).
Qed.

Theorem generated_assert81 choices samples result :
 generated_lo_run choices samples=Some result ->
 joint_conditions choices samples ->
 lo_assert_backend_wbu_checker_assert_16_81 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
  (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Conditions.
 have [PC [RF [Ins [EPC [Valid [Width [Data [Address [LoadWidth Rest]]]]]]]]]:=joint_outcomes choices samples result Run Conditions.
 exact(LoadWidth).
Qed.

Theorem generated_assert82 choices samples result :
 generated_lo_run choices samples=Some result ->
 joint_conditions choices samples ->
 IMCMemoryObservationBoundary.IMCMemoryObservationBoundary.observation_condition choices samples 82 IMCMemoryConcreteEventSupport.IMCMemoryConcreteEventSupport.load_address_event ->
 lo_assert_backend_wbu_checker_assert_15_82 choices
  (LoFormalCircuit.LoFormalCircuit.observation_phase samples)
  (LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Conditions Observation.
 have [PC [RF [Ins [EPC [Valid [Width [Data [Address [LoadWidth LoadAddress]]]]]]]]]:=joint_outcomes choices samples result Run Conditions.
 exact(LoadAddress Observation).
Qed.

Definition all34_reused_certificates :=
 (@NutProof.OriginalIntrNOFrontendIMCLegalConditional.OriginalIntrNOFrontendIMCLegalConditional.generated_assert9,
  @NutProof.OriginalPMPFrontendIMCLegalConditional.OriginalPMPFrontendIMCLegalConditional.generated_assert11,
  @NutProof.OriginalPMPFrontendIMCLegalConditional.OriginalPMPFrontendIMCLegalConditional.generated_assert12,
  @NutProof.OriginalPMPFrontendIMCLegalConditional.OriginalPMPFrontendIMCLegalConditional.generated_assert13,
  @NutProof.OriginalPMPFrontendIMCLegalConditional.OriginalPMPFrontendIMCLegalConditional.generated_assert14,
  @NutProof.OriginalPMPFrontendIMCLegalConditional.OriginalPMPFrontendIMCLegalConditional.generated_assert15,
  @NutProof.OriginalPMPFrontendIMCLegalConditional.OriginalPMPFrontendIMCLegalConditional.generated_assert16,
  @NutProof.OriginalPMPFrontendIMCLegalConditional.OriginalPMPFrontendIMCLegalConditional.generated_assert17,
  @NutProof.OriginalPMPFrontendIMCLegalConditional.OriginalPMPFrontendIMCLegalConditional.generated_assert18,
  @NutProof.OriginalSoftwareCSRFrontendIMCLegalConditional.OriginalSoftwareCSRFrontendIMCLegalConditional.generated_assert19,
  @NutProof.OriginalSoftwareCSRFrontendIMCLegalConditional.OriginalSoftwareCSRFrontendIMCLegalConditional.generated_assert20,
  @NutProof.OriginalMipCSRFrontendIMCLegalConditional.OriginalMipCSRFrontendIMCLegalConditional.generated_assert21,
  @NutProof.OriginalSoftwareCSRFrontendIMCLegalConditional.OriginalSoftwareCSRFrontendIMCLegalConditional.generated_assert22,
  @NutProof.OriginalSupervisorCSRFrontendIMCLegalConditional.OriginalSupervisorCSRFrontendIMCLegalConditional.generated_assert25,
  @NutProof.OriginalSoftwareCSRFrontendIMCLegalConditional.OriginalSoftwareCSRFrontendIMCLegalConditional.generated_assert26,
  @NutProof.OriginalSupervisorCSRFrontendIMCLegalConditional.OriginalSupervisorCSRFrontendIMCLegalConditional.generated_assert27,
  @NutProof.OriginalSoftwareCSRFrontendIMCLegalConditional.OriginalSoftwareCSRFrontendIMCLegalConditional.generated_assert28,
  @NutProof.OriginalSoftwareCSRFrontendIMCLegalConditional.OriginalSoftwareCSRFrontendIMCLegalConditional.generated_assert29,
  @NutProof.OriginalSoftwareCSRFrontendIMCLegalConditional.OriginalSoftwareCSRFrontendIMCLegalConditional.generated_assert30,
  @NutProof.OriginalSoftwareCSRFrontendIMCLegalConditional.OriginalSoftwareCSRFrontendIMCLegalConditional.generated_assert34,
  @NutProof.OriginalMipCSRFrontendIMCLegalConditional.OriginalMipCSRFrontendIMCLegalConditional.generated_assert35,
  @NutProof.OriginalSoftwareCSRFrontendIMCLegalConditional.OriginalSoftwareCSRFrontendIMCLegalConditional.generated_assert36,
  @NutProof.OriginalSoftwareCSRFrontendIMCLegalConditional.OriginalSoftwareCSRFrontendIMCLegalConditional.generated_assert37,
  @NutProof.OriginalSoftwareCSRFrontendIMCLegalConditional.OriginalSoftwareCSRFrontendIMCLegalConditional.generated_assert38,
  @NutProof.OriginalCSRIdAssertions.OriginalCSRIdAssertions.nutcore_assert40,
  @NutProof.OriginalCSRIdAssertions.OriginalCSRIdAssertions.nutcore_assert41,
  @NutProof.OriginalCSRIdAssertions.OriginalCSRIdAssertions.nutcore_assert42,
  @NutProof.OriginalCSRIdAssertions.OriginalCSRIdAssertions.nutcore_assert43,
  @NutProof.OriginalMisaFrontendIMCLegalConditional.OriginalMisaFrontendIMCLegalConditional.generated_assert44,
  @NutProof.OriginalX0Assertion.nutcore_assert77,
  @NutProof.OriginalTLBLevelZeroAssertion.OriginalTLBLevelZeroAssertion.nutcore_assert94,
  @NutProof.OriginalLSUAssertion.nutcore_assert98,
  @NutProof.OriginalALUAssertion.nutcore_assert99,
  @NutProof.OriginalIBF101ProtocolConditional.OriginalIBF101ProtocolConditional.generated_assert101).

Definition all47_exception_certificates :=
 (@generated_assert6,
  @generated_assert7,
  @generated_assert8,
  @generated_assert10,
  @generated_assert23,
  @generated_assert24,
  @generated_assert31,
  @generated_assert32,
  @generated_assert33,
  @generated_assert39,
  @generated_assert45,
  @generated_assert78,
  @generated_assert79,
  @generated_assert80,
  @generated_assert81,
  @generated_assert82,
  @generated_assert46,
  @generated_assert47,
  @generated_assert48,
  @generated_assert49,
  @generated_assert50,
  @generated_assert51,
  @generated_assert52,
  @generated_assert53,
  @generated_assert54,
  @generated_assert55,
  @generated_assert56,
  @generated_assert57,
  @generated_assert58,
  @generated_assert59,
  @generated_assert60,
  @generated_assert61,
  @generated_assert62,
  @generated_assert63,
  @generated_assert64,
  @generated_assert65,
  @generated_assert66,
  @generated_assert67,
  @generated_assert68,
  @generated_assert69,
  @generated_assert70,
  @generated_assert71,
  @generated_assert72,
  @generated_assert73,
  @generated_assert74,
  @generated_assert75,
  @generated_assert76).

Definition all81_certificates :=
 (all34_reused_certificates,all47_exception_certificates).
End IMCExceptionGeneratedEndpoints.
