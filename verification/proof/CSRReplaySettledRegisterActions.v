From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalExpr.
From NutProof Require NutCoreModel NutCoreStatic TypeFlowCertificates CSRReplayStaticInitial128 CSRReplayMemoryControlTypes CSRReplayInitialTypeInvariant CSRReplayCompleteTypeWitness CSRReplaySettledRegisterDrives CSRReplayResetReadiness CSRReplayResetFitSuccess CSRReplaySettledClocks.
Module CSRReplaySettledRegisterActions.
Lemma initial_known_same : CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known = NutCoreStatic.nut_initial_known.
Proof. unfold CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known, NutCoreStatic.nut_initial_known. reflexivity. Qed.
Local Opaque NutCoreModel.lo_module_0_stmts NutCoreStatic.nut_initial_known CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types.
Lemma pending_actual : List.incl (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) NutCoreModel.lo_module_0_stmts.
Proof. intros st Member. unfold LoCircuit.LoCircuit.pending in Member. apply List.filter_In in Member. exact (proj1 Member). Qed.
Local Opaque LoCircuit.LoCircuit.pending.
Theorem actual_register_actions choices phase path modules memories reads child fuel store children final_store final_types final_known final_children initial_regs :
 LoFormalExpr.LoFormalExpr.well_formed_choices choices ->
 LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) NutCoreStatic.nut_initial_known store CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types children = Some (final_store,final_types,final_known,final_children) ->
 Store.acc 60%num store = [::true] ->
 exists raw final,
 LoFormalCircuit.LoFormalCircuit.register_drives choices phase path NutCoreModel.lo_module_0_stmts (LoCircuit.LoCircuit.reg_ids NutCoreModel.lo_module_0_stmts) final_known final_store final_types initial_regs = Some raw /\
 LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase path NutCoreModel.lo_module_0_stmts final_known final_store final_types raw = Some final.
Proof.
 intros Well Run Input.
 have Types:=CSRReplayCompleteTypeWitness.CSRReplayCompleteTypeWitness.settle_keeps_initial_types choices phase path modules memories reads child fuel _ NutCoreStatic.nut_initial_known store _ children final_store final_types final_known final_children pending_actual CSRReplayInitialTypeInvariant.CSRReplayInitialTypeInvariant.initial_types_reflexive Run.
 have Seed : List.incl CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known NutCoreStatic.nut_initial_known.
 { rewrite initial_known_same. exact (List.incl_refl _). }
 have [raw Drives]:=CSRReplaySettledRegisterDrives.CSRReplaySettledRegisterDrives.actual_register_drives choices phase path modules memories reads child fuel _ store _ children final_store final_types final_known final_children (LoCircuit.LoCircuit.reg_ids NutCoreModel.lo_module_0_stmts) initial_regs Seed Well Types Run.
 have Clocks:=CSRReplaySettledClocks.CSRReplaySettledClocks.actual_settled_clocks choices phase path modules memories reads child fuel store _ children final_store final_types final_known final_children Types Run Input.
 have Ready:=CSRReplayResetReadiness.CSRReplayResetReadiness.actual_resets_ready choices phase path modules memories reads child fuel _ store _ children final_store final_types final_known final_children Seed Run.
 have [final Fits]:=CSRReplayResetFitSuccess.CSRReplayResetFitSuccess.actual_reset_fit choices phase path final_known final_store final_types Well Clocks Ready _ raw (List.incl_refl _).
 exists raw,final. exact (conj Drives Fits).
Qed.
Print Assumptions actual_register_actions.
End CSRReplaySettledRegisterActions.
