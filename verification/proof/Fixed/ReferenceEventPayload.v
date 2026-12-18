From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutFixed Require Import FixedNutCoreModel.

From NutFixed Require Import CheckerSnapshot ReferenceEventValid ReferenceEventPC ReferenceEventInstruction ReferenceEventCause CSRPortCauseTypes.
Module ReferenceEventPayload.
Module S := CheckerSnapshot.CheckerSnapshot.
Export SharedCircuitAliases.ExportCircuit.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation store := (C.current_values state).
Lemma commit_when_valid : is_zero (Store.acc 13846%num store)=false ->
 is_zero (Store.acc 13534%num store)=false.
Proof.
 move=> Active. have Value := ReferenceEventValid.ReferenceEventValid.valid_from_commit snap.
 case E:(is_zero (Store.acc 13534%num store)); last reflexivity.
 rewrite Value E in Active. discriminate.
Qed.
Theorem pc_when_valid : is_zero (Store.acc 13846%num store)=false ->
 Store.acc 13843%num store=C.fit (Fuint 64) (Store.acc 11602%num store).
Proof. move=> Active. exact (ReferenceEventPC.ReferenceEventPC.pc_when_exception snap (commit_when_valid Active)). Qed.
Theorem instruction_when_valid : is_zero (Store.acc 13846%num store)=false ->
 Store.acc 13842%num store=C.fit (Fuint 64) (zext 32 (Store.acc 19145%num store)).
Proof. move=> Active. exact (ReferenceEventInstruction.ReferenceEventInstruction.instruction_when_exception snap (commit_when_valid Active)). Qed.
Theorem cause_when_valid :
 is_zero (Store.acc 13846%num store)=false ->
 Store.acc 13844%num store=C.fit (Fuint 64)
   (if is_zero (Store.acc 19152%num store) then Store.acc 13754%num store else Store.acc 13540%num store).
Proof.
 move=> Active.
 have [Supervisor [Machine _]] := CSRPortCauseTypes.CSRPortCauseTypes.widths _ _ _ _ _ snap.
 exact (ReferenceEventCause.ReferenceEventCause.cause_when_exception snap Supervisor Machine (commit_when_valid Active)).
Qed.
End Current.
Theorem generated_payload choices inputs result :
 generated_lo_run choices inputs = Some result ->
 exists state te, S.snapshot choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   (C.final_state result) state te /\
 (is_zero (Store.acc 13846%num (C.current_values state))=false ->
  Store.acc 13843%num (C.current_values state)=C.fit (Fuint 64) (Store.acc 11602%num (C.current_values state)) /\
  Store.acc 13842%num (C.current_values state)=C.fit (Fuint 64) (zext 32 (Store.acc 19145%num (C.current_values state))) /\
  Store.acc 13844%num (C.current_values state)=C.fit (Fuint 64)
   (if is_zero (Store.acc 19152%num (C.current_values state)) then Store.acc 13754%num (C.current_values state) else Store.acc 13540%num (C.current_values state))).
Proof.
 move=> Run. have [state [te Snap]] := S.observed choices inputs result Run.
 exists state,te. split; first exact Snap.
 move=> Active. split; first exact (pc_when_valid Snap Active).
 split; [exact (instruction_when_valid Snap Active)|exact (cause_when_valid Snap Active)].
Qed.
Print Assumptions generated_payload.
Print Assumptions cause_when_valid.
Print Assumptions pc_when_valid.
Print Assumptions instruction_when_valid.
End ReferenceEventPayload.
