From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require RFPhaseTraceInduction RFPhaseSupportedRun GPRPhaseOriginalResetAssertions GPRPhaseOriginalInitial LoRunPrefixSamples.
Module OriginalGPRPolicyConditional.




Section Policy.
Variable Allowed:nat->Store.t->Store.t->Prop.
Variable Handler:forall choices,NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.active_step_handler choices Allowed.
Local Opaque lo_module_0_stmts lo_module_0_ports.
Definition supported_run choices inputs:Prop:=forall initial,
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 NutProof.RFPhaseSupportedRun.RFPhaseSupportedRun.run_support choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)Allowed.
Lemma sample_count inputs:size(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)=LoFormalCircuit.LoFormalCircuit.input_count inputs.
Proof. by rewrite /LoRunPrefixSamples.LoRunPrefixSamples.samples size_map size_iota. Qed.
Theorem all_generated_assertions choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 List.Forall(fun r=>NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.original_assert(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.number r)choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result))NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows.
Proof.
 move=>Run Support.
 have[initial[Initialize Execute]]:=LoRunPrefixSamples.LoRunPrefixSamples.successful_run_exact_samples choices 0%num[::lo_module_0]lo_module_0_ports lo_module_0_stmts inputs result x0_top_lookup Run.
 have Policy:=Support initial Initialize.
 destruct(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)as[|sample tail]eqn:Samples.
 - cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Execute. injection Execute as Same.
   have Count:=sample_count inputs. rewrite Samples /= in Count.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Initial by unfold LoFormalCircuit.LoFormalCircuit.observation_phase;rewrite -Count.
   rewrite Phase -Same. exact(GPRPhaseOriginalInitial.GPRPhaseOriginalInitial.initial_all_assertions choices _ initial Initialize).
 - have Whole:(sample::tail)=(sample::tail)++[::]by rewrite cats0.
   have[last[past[last_inputs[tokens[stores[events[view[History[Supported Last]]]]]]]]]:=NutProof.RFPhaseSupportedRun.RFPhaseSupportedRun.execute_nonempty choices _ initial(sample::tail)Allowed sample tail[::](LoCircuit.LoCircuit.final_state result)Whole Initialize Policy Execute.
   have Phase:LoFormalCircuit.LoFormalCircuit.observation_phase inputs=LoFormalExpr.LoFormalExpr.Cycle last.
   { have Count:=sample_count inputs. rewrite Samples /= in Count.
     unfold LoFormalCircuit.LoFormalCircuit.observation_phase. by rewrite -Count Last. }
   rewrite Phase.
   exact(GPRPhaseOriginalResetAssertions.GPRPhaseOriginalResetAssertions.all_from_reset_phase view(NutProof.RFPhaseTraceInduction.RFPhaseTraceInduction.ledger_phase_relation choices Allowed(Handler choices)last _ tokens stores events History Supported past last_inputs view)).
Qed.
Theorem generated_assert46 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_51_46 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 46 31 8708%num 8709%num 9022%num 8538%num 9023%num 55510 55512 55511) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 0 right;left;reflexivity)).
Qed.
Theorem generated_assert47 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_50_47 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 47 30 8710%num 8711%num 9025%num 8540%num 9026%num 55506 55508 55507) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 1 right;left;reflexivity)).
Qed.
Theorem generated_assert48 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_49_48 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 48 29 8712%num 8713%num 9028%num 8542%num 9029%num 55502 55504 55503) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 2 right;left;reflexivity)).
Qed.
Theorem generated_assert49 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_48_49 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 49 28 8714%num 8715%num 9031%num 8544%num 9032%num 55498 55500 55499) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 3 right;left;reflexivity)).
Qed.
Theorem generated_assert50 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_47_50 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 50 27 8716%num 8717%num 9034%num 8546%num 9035%num 55494 55496 55495) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 4 right;left;reflexivity)).
Qed.
Theorem generated_assert51 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_46_51 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 51 26 8718%num 8719%num 9037%num 8548%num 9038%num 55490 55492 55491) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 5 right;left;reflexivity)).
Qed.
Theorem generated_assert52 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_45_52 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 52 25 8720%num 8721%num 9040%num 8550%num 9041%num 55486 55488 55487) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 6 right;left;reflexivity)).
Qed.
Theorem generated_assert53 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_44_53 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 53 24 8722%num 8723%num 9043%num 8552%num 9044%num 55482 55484 55483) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 7 right;left;reflexivity)).
Qed.
Theorem generated_assert54 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_43_54 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 54 23 8724%num 8725%num 9046%num 8554%num 9047%num 55478 55480 55479) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 8 right;left;reflexivity)).
Qed.
Theorem generated_assert55 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_42_55 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 55 22 8726%num 8727%num 9049%num 8556%num 9050%num 55474 55476 55475) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 9 right;left;reflexivity)).
Qed.
Theorem generated_assert56 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_41_56 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 56 21 8728%num 8729%num 9052%num 8558%num 9053%num 55470 55472 55471) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 10 right;left;reflexivity)).
Qed.
Theorem generated_assert57 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_40_57 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 57 20 8730%num 8731%num 9055%num 8560%num 9056%num 55466 55468 55467) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 11 right;left;reflexivity)).
Qed.
Theorem generated_assert58 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_39_58 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 58 19 8732%num 8733%num 9058%num 8562%num 9059%num 55462 55464 55463) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 12 right;left;reflexivity)).
Qed.
Theorem generated_assert59 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_38_59 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 59 18 8734%num 8735%num 9061%num 8564%num 9062%num 55458 55460 55459) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 13 right;left;reflexivity)).
Qed.
Theorem generated_assert60 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_37_60 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 60 17 8736%num 8737%num 9064%num 8566%num 9065%num 55454 55456 55455) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 14 right;left;reflexivity)).
Qed.
Theorem generated_assert61 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_36_61 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 61 16 8738%num 8739%num 9067%num 8568%num 9068%num 55450 55452 55451) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 15 right;left;reflexivity)).
Qed.
Theorem generated_assert62 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_35_62 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 62 15 8740%num 8741%num 9070%num 8570%num 9071%num 55446 55448 55447) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 16 right;left;reflexivity)).
Qed.
Theorem generated_assert63 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_34_63 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 63 14 8742%num 8743%num 9073%num 8572%num 9074%num 55442 55444 55443) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 17 right;left;reflexivity)).
Qed.
Theorem generated_assert64 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_33_64 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 64 13 8744%num 8745%num 9076%num 8574%num 9077%num 55438 55440 55439) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 18 right;left;reflexivity)).
Qed.
Theorem generated_assert65 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_32_65 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 65 12 8746%num 8747%num 9079%num 8576%num 9080%num 55434 55436 55435) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 19 right;left;reflexivity)).
Qed.
Theorem generated_assert66 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_31_66 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 66 11 8748%num 8749%num 9082%num 8578%num 9083%num 55430 55432 55431) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 20 right;left;reflexivity)).
Qed.
Theorem generated_assert67 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_30_67 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 67 10 8750%num 8751%num 9085%num 8580%num 9086%num 55426 55428 55427) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 21 right;left;reflexivity)).
Qed.
Theorem generated_assert68 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_29_68 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 68 9 8752%num 8753%num 9088%num 8582%num 9089%num 55422 55424 55423) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 22 right;left;reflexivity)).
Qed.
Theorem generated_assert69 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_28_69 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 69 8 8754%num 8755%num 9091%num 8584%num 9092%num 55418 55420 55419) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 23 right;left;reflexivity)).
Qed.
Theorem generated_assert70 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_27_70 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 70 7 8756%num 8757%num 9094%num 8586%num 9095%num 55414 55416 55415) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 24 right;left;reflexivity)).
Qed.
Theorem generated_assert71 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_26_71 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 71 6 8758%num 8759%num 9097%num 8588%num 9098%num 55410 55412 55411) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 25 right;left;reflexivity)).
Qed.
Theorem generated_assert72 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_25_72 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 72 5 8760%num 8761%num 9100%num 8590%num 9101%num 55406 55408 55407) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 26 right;left;reflexivity)).
Qed.
Theorem generated_assert73 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_24_73 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 73 4 8762%num 8763%num 9103%num 8592%num 9104%num 55402 55404 55403) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 27 right;left;reflexivity)).
Qed.
Theorem generated_assert74 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_23_74 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 74 3 8764%num 8765%num 9106%num 8594%num 9107%num 55398 55400 55399) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 28 right;left;reflexivity)).
Qed.
Theorem generated_assert75 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_22_75 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 75 2 8766%num 8767%num 9109%num 8596%num 9110%num 55394 55396 55395) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 29 right;left;reflexivity)).
Qed.
Theorem generated_assert76 choices inputs result:
 generated_lo_run choices inputs=Some result ->supported_run choices inputs ->
 lo_assert_backend_wbu_checker_assert_21_76 choices(LoFormalCircuit.LoFormalCircuit.observation_phase inputs)(LoCircuit.LoCircuit.final_state result).
Proof.
 move=>Run Support. exact(proj1(List.Forall_forall _ _)(all_generated_assertions choices inputs result Run Support)(NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.Row 76 1 8768%num 8769%num 9112%num 8598%num 9113%num 55390 55392 55391) ltac:(unfold NutProof.GPRPhaseOriginalBindings.GPRPhaseOriginalBindings.rows;do 30 right;left;reflexivity)).
Qed.
End Policy.
Print Assumptions all_generated_assertions.
End OriginalGPRPolicyConditional.
