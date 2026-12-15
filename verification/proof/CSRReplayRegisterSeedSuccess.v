From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require NutCoreModel KnownStoreWidths CSRReplayRegisterSeed CSRReplayRegisterSeedInputs CSRReplayRegisterWidths CSRReplayPreviousInitialization CSRReplayMemoryControlTypes CSRReplayStaticInitial128 LoRFInitializationFacts LoRFRegisterFacts.
Module CSRReplayRegisterSeedSuccess.
Lemma clock_not_register : all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside 60%num)NutCoreModel.lo_module_0_stmts=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutCoreModel.lo_module_0_stmts NutCoreModel.lo_module_0_ports CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Theorem actual_previous_seed choices phase previous sample :
 CSRReplayRegisterWidths.CSRReplayRegisterWidths.registers_typed(LoCircuit.LoCircuit.next_registers previous) ->
 LoCircuit.LoCircuit.valid_sample NutCoreModel.lo_module_0_ports sample=true ->
 map fst sample=map LoCircuit.LoCircuit.port_id(filter LoCircuit.LoCircuit.is_input NutCoreModel.lo_module_0_ports) ->
 exists seed regs,
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase[::]NutCoreModel.lo_module_0_stmts(Some previous)
 CSRReplayPreviousInitialization.CSRReplayPreviousInitialization.input_types(LoCircuit.LoCircuit.input_store sample)Store.empty=Some(seed,regs) /\
 KnownStoreWidths.KnownStoreWidths.typed_known CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types
 CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known seed /\ Store.acc 60%num seed=[::true].
Proof.
 intros Previous Valid Keys.
 have Inputs:=CSRReplayRegisterSeedInputs.CSRReplayRegisterSeedInputs.actual_input_store_typed sample Valid Keys.
 have[seed[regs[Run Typed]]]:=CSRReplayRegisterSeed.CSRReplayRegisterSeed.actual_previous_seed_typed choices phase previous(map fst sample)(LoCircuit.LoCircuit.input_store sample)Previous Inputs.
 exists seed,regs. split;first exact Run. split.
 - intros id Member. apply Typed. apply List.in_app_iff.
   unfold CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known in Member.
   apply List.in_app_iff in Member. destruct Member as[Input|Register].
   + right. by rewrite Keys.
   + left. exact Register.
 - have[Frame _]:=LoRFInitializationFacts.LoRFInitializationFacts.initialize_regs_frame choices phase[::]NutCoreModel.lo_module_0_stmts(Some previous)
    CSRReplayPreviousInitialization.CSRReplayPreviousInitialization.input_types(LoCircuit.LoCircuit.input_store sample)Store.empty seed regs 60%num Run clock_not_register.
   rewrite Frame. apply(CSRReplayRegisterSeedInputs.CSRReplayRegisterSeedInputs.input_store_lookup sample).
   + unfold LoCircuit.LoCircuit.valid_sample in Valid. by move/andP:Valid=>[/andP[Unique _] _].
   + exact(CSRReplayRegisterSeedInputs.CSRReplayRegisterSeedInputs.clock_input_ok sample Valid).
Qed.
Print Assumptions actual_previous_seed.
End CSRReplayRegisterSeedSuccess.
