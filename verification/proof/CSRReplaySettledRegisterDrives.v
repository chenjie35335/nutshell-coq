From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalExpr.
From NutProof Require NutCoreModel TypeFlowCertificates CSRReplayMemoryControlTypes CSRReplayStaticInitial128 CSRReplayConnectionReadiness CSRReplayRegisterDriveSuccess.
Module CSRReplaySettledRegisterDrives.
Theorem actual_register_drives choices phase path modules memories reads child fuel known store types children final_store final_types final_known final_children regs initial :
 List.incl CSRReplayStaticInitial128.CSRReplayStaticInitial128.initial_known known ->
 LoFormalExpr.LoFormalExpr.well_formed_choices choices ->
 TypeFlowCertificates.type_table_agrees CSRReplayMemoryControlTypes.CSRReplayMemoryControlTypes.initial_types final_types ->
 LoFormalCircuit.LoFormalCircuit.settle choices phase path modules memories reads child fuel (LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts) known store types children = Some (final_store,final_types,final_known,final_children) ->
 exists final, LoFormalCircuit.LoFormalCircuit.register_drives choices phase path NutCoreModel.lo_module_0_stmts regs final_known final_store final_types initial = Some final.
Proof.
 intros Seed Well Initial Run.
 exact (CSRReplayRegisterDriveSuccess.CSRReplayRegisterDriveSuccess.drives_total choices phase path regs final_known final_store final_types Well Initial
  (CSRReplayConnectionReadiness.CSRReplayConnectionReadiness.actual_connections_ready choices phase path modules memories reads child fuel known store types children final_store final_types final_known final_children Seed Run)
  _ initial (List.incl_refl _)).
Qed.
Print Assumptions actual_register_drives.
End CSRReplaySettledRegisterDrives.
