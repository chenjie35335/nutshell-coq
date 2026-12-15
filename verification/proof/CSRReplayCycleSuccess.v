From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalExpr.
From NutProof Require NutCoreModel NutCoreStatic NutCoreStaticGuards FastLoEvaluation CSRReplayMemoryControlTypes CSRReplayStaticAction CSRReplayStaticInitial128 CSRReplayPreviousInitialization CSRReplayRegisterWidths CSRReplayRegisterSeedSuccess CSRReplaySettledRegisterActions CSRReplayCombinationalActionsSuccess CSRReplayOutputCoverage.
Module CSRReplayCycleSuccess.
Local Opaque NutCoreModel.lo_module_0_stmts NutCoreModel.lo_module_0_ports LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Lemma type_env_same : LoCircuit.LoCircuit.type_env NutCoreModel.lo_module_0_ports NutCoreModel.lo_module_0_stmts = CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Proof. unfold CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types. reflexivity. Qed.
Lemma input_types_same : CSRReplayPreviousInitialization.CSRReplayPreviousInitialization.input_types = LoFirrtl.upd_typenv_fports (filter LoCircuit.LoCircuit.is_input NutCoreModel.lo_module_0_ports) (TE.empty _).
Proof. unfold CSRReplayPreviousInitialization.CSRReplayPreviousInitialization.input_types. reflexivity. Qed.
Lemma known_keys_same (sample : LoCircuit.LoCircuit.sample) : map fst sample = map LoCircuit.LoCircuit.port_id (filter LoCircuit.LoCircuit.is_input NutCoreModel.lo_module_0_ports) -> map fst sample ++ LoCircuit.LoCircuit.reg_ids NutCoreModel.lo_module_0_stmts = NutCoreStatic.nut_initial_known.
Proof. intro Keys. rewrite Keys. unfold NutCoreStatic.nut_initial_known. reflexivity. Qed.
Local Opaque NutCoreModel.lo_module_0_stmts NutCoreModel.lo_module_0_ports NutCoreStatic.nut_initial_known CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Theorem actual_cycle_success choices phase previous prior sample :
 LoFormalExpr.LoFormalExpr.well_formed_choices choices ->
 LoCircuit.LoCircuit.state_at [::] previous = Some prior ->
 CSRReplayRegisterWidths.CSRReplayRegisterWidths.registers_typed (LoCircuit.LoCircuit.next_registers prior) ->
 CSRReplayStaticAction.CSRReplayStaticAction.memories_typed (LoCircuit.LoCircuit.next_memories prior) ->
 LoCircuit.LoCircuit.valid_sample NutCoreModel.lo_module_0_ports sample = true ->
 map fst sample = map LoCircuit.LoCircuit.port_id (filter LoCircuit.LoCircuit.is_input NutCoreModel.lo_module_0_ports) ->
 exists states current known,
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::NutCoreModel.lo_module_0] 0%num [::] previous sample false = Some states /\
 LoCircuit.LoCircuit.state_at [::] states = Some current /\
 CSRReplayRegisterWidths.CSRReplayRegisterWidths.registers_typed (LoCircuit.LoCircuit.next_registers current) /\
 LoCircuit.LoCircuit.edge_memories NutCoreModel.lo_module_0_stmts known (LoCircuit.LoCircuit.current_values current) (LoCircuit.LoCircuit.next_memories prior) (LoCircuit.LoCircuit.next_reads prior) = Some (LoCircuit.LoCircuit.next_memories current,LoCircuit.LoCircuit.next_reads current).
Proof.
 intros Well Prior RegisterTypes Memories Valid Keys.
 have [seed [regs [Initialize [Typed Input]]]]:=CSRReplayRegisterSeedSuccess.CSRReplayRegisterSeedSuccess.actual_previous_seed choices phase prior sample RegisterTypes Valid Keys.
 rewrite CSRReplaySettledRegisterActions.CSRReplaySettledRegisterActions.initial_known_same in Typed.
 have [settled [types [known [raw [fitted [next_memories [next_reads [Run [Drives [Fits [Edges Outputs]]]]]]]]]]]:=CSRReplayCombinationalActionsSuccess.CSRReplayCombinationalActionsSuccess.actual_actions_success choices phase [::] [::NutCoreModel.lo_module_0] (LoCircuit.LoCircuit.next_memories prior) (LoCircuit.LoCircuit.next_reads prior) (fun _ _ _ => None) seed regs Well Typed Memories Input.
 have FittedTypes:=CSRReplayRegisterWidths.CSRReplayRegisterWidths.actual_reset_fit_registers_typed choices phase [::] known settled types raw fitted Fits.
 exists [::([::],LoCircuit.LoCircuit.ModuleState settled (LoCircuit.LoCircuit.next_memories prior) fitted next_memories next_reads)],(LoCircuit.LoCircuit.ModuleState settled (LoCircuit.LoCircuit.next_memories prior) fitted next_memories next_reads),known.
 split.
 - cbn [LoFormalCircuit.LoFormalCircuit.eval_module LoCircuit.LoCircuit.find_module LoCircuit.LoCircuit.module_id NutCoreModel.lo_module_0]. rewrite eqxx. cbn [NutCoreModel.lo_module_0].
   rewrite NutCoreStaticGuards.nut_guard_ports_explicit NutCoreStaticGuards.nut_guard_supported.
   rewrite <- FastLoEvaluation.fast_uniq_correct. rewrite NutCoreStaticGuards.nut_guard_declared_unique.
   rewrite <- FastLoEvaluation.fast_uniq_correct. rewrite NutCoreStaticGuards.nut_guard_drivers_unique Valid.
   cbn [andb]. rewrite Prior. rewrite input_types_same in Initialize. rewrite Initialize.
   rewrite (known_keys_same sample Keys) type_env_same.
   change ((match LoFormalCircuit.LoFormalCircuit.settle choices phase [::] [::NutCoreModel.lo_module_0] (LoCircuit.LoCircuit.next_memories prior) (LoCircuit.LoCircuit.next_reads prior) (fun _ _ _ => None)
    (size (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts)) (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) NutCoreStatic.nut_initial_known seed CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types [::] with
    | Some (s,t,k,c) => if LoCircuit.LoCircuit.all_known (map LoCircuit.LoCircuit.port_id CSRReplayOutputCoverage.CSRReplayOutputCoverage.outputs) k then
      match LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] NutCoreModel.lo_module_0_stmts (LoCircuit.LoCircuit.reg_ids NutCoreModel.lo_module_0_stmts) k s t regs, LoCircuit.LoCircuit.edge_memories NutCoreModel.lo_module_0_stmts k s (LoCircuit.LoCircuit.next_memories prior) (LoCircuit.LoCircuit.next_reads prior) with
      | Some rr, Some (mm,rd) => match LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] NutCoreModel.lo_module_0_stmts k s t rr with
        | Some r => Some (([::],LoCircuit.LoCircuit.ModuleState s (LoCircuit.LoCircuit.next_memories prior) r mm rd)::c)
        | None => None end
      | _,_ => None end else None
    | None => None end) = Some [::([::],LoCircuit.LoCircuit.ModuleState settled (LoCircuit.LoCircuit.next_memories prior) fitted next_memories next_reads)]).
   rewrite Run Outputs Drives Edges Fits. reflexivity.
 - split; first reflexivity. split; [exact FittedTypes|exact Edges].
Qed.
Print Assumptions actual_cycle_success.
End CSRReplayCycleSuccess.
