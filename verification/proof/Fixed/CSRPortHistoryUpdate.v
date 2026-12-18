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
 ActualEdgeSnapshot CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRPortEntryRegister CSRPortResetWarm CSRPortResetFacts.
From NutFixed Require Import CSRPortResetRun CSRPortResetLift CSRPortRequestsTrap CSRPortRequestsState
 CSRPortActiveTrap CSRPortActiveState CSRPortTrap CSRPortGuard CSRPortIRQ CSRPortValue CSRPortStatus
 CSRPortTrapEdges CSRPortGuardEdges CSRPortIRQTrace CSRPortValueTrace CSRPortStatusTrace CSRPortStatusShape
 CSRPortTrapSources CSRPortGuardSources CSRPortIRQMasks CSRPortValueMasks CSRPortStatusMasks.
Module CSRPortHistoryUpdate.
Import CheckerRows.CheckerRows CSRPortResetRun.CSRPortResetRun CSRPortResetLift.CSRPortResetLift.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp LoFormalCircuit.LoFormalCircuit.eval_module.
Definition invIRQ older current :=
 CSRPortIRQTrace.CSRPortIRQTrace.invariant F.Initial older current /\
 CSRPortIRQLocal.good current /\
 match older with None=>True | Some p=>CSRPortIRQLocal.good p end.
Lemma nextIRQ choices phase previous sample (flag:bool) states older :
 (if flag then older=None else invIRQ older previous) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample flag=Some states ->
 gate older (if flag then None else Some previous) states ->
 monitored RequestsIRQ.issue older (if flag then None else Some previous) states ->
 invIRQ (if flag then None else Some previous) states.
Proof.
 case:flag.
 - move=> Eq Eval Ready Req. subst older.
   have Good:=CSRPortIRQLocal.evaluation _ _ _ _ _ _ Eval.
   have Source:=RequestsIRQ.restore_gate _ _ _ Ready Req.
   have G:=CSRPortIRQRelaxed.bridge None None states Logic.I Good Source.
   exact (conj (CSRPortIRQTrace.CSRPortIRQTrace.evaluation choices phase previous sample true states None erefl Eval G) (conj Good Logic.I)).
 - move=> [Prior [Before Past]] Eval Ready Req.
   have Good:=CSRPortIRQLocal.evaluation _ _ _ _ _ _ Eval.
   have Source:=RequestsIRQ.restore_gate _ _ _ Ready Req.
   have G:CSRPortIRQTrace.CSRPortIRQTrace.gates older (Some previous) states.
   { apply (CSRPortIRQRelaxed.bridge _ _ _);[|exact Good|exact Source].
     destruct older as [p|];last exact Logic.I. exact (CSRPortIRQRelaxed.good_values p Past). }
   exact (conj (CSRPortIRQTrace.CSRPortIRQTrace.evaluation choices phase previous sample false states older Prior Eval G) (conj Good Before)).
Qed.
Print Assumptions nextIRQ.
Definition invTrap older current :=
 CSRPortTrapSilentHistory.invariant F.Initial older current /\
 CSRPortTrapLocal.good current /\
 match older with None=>True | Some p=>CSRPortTrapLocal.good p end.
Lemma nextTrap choices phase previous sample (flag:bool) states older :
 (if flag then older=None else invTrap older previous) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample flag=Some states ->
 gate older (if flag then None else Some previous) states ->
 monitored RequestsTrap.issue older (if flag then None else Some previous) states ->
 invTrap (if flag then None else Some previous) states.
Proof.
 case:flag.
 - move=> Eq Eval Ready Req. subst older.
   have Good:=CSRPortTrapLocal.evaluation _ _ _ _ _ _ Eval.
   have Source:=RequestsTrap.restore_gate _ _ _ Ready Req.
   have G:=CSRPortTrapRelaxed.bridge None None states Logic.I Good Source.
   exact (conj (CSRPortTrapSilentHistory.evaluation choices phase previous sample true states None erefl Eval G) (conj Good Logic.I)).
 - move=> [Prior [Before Past]] Eval Ready Req.
   have Good:=CSRPortTrapLocal.evaluation _ _ _ _ _ _ Eval.
   have Source:=RequestsTrap.restore_gate _ _ _ Ready Req.
   have G:CSRPortTrapSilentHistory.gates older (Some previous) states.
   { apply (CSRPortTrapRelaxed.bridge _ _ _);[|exact Good|exact Source].
     destruct older as [p|];last exact Logic.I. exact (CSRPortTrapRelaxed.good_values p Past). }
   exact (conj (CSRPortTrapSilentHistory.evaluation choices phase previous sample false states older Prior Eval G) (conj Good Before)).
Qed.
Print Assumptions nextTrap.
Definition invGuard older current :=
 CSRPortGuardSilentHistory.invariant F.Initial older current /\
 CSRPortGuardLocal.good current /\
 match older with None=>True | Some p=>CSRPortGuardLocal.good p end.
Lemma nextGuard choices phase previous sample (flag:bool) states older :
 (if flag then older=None else invGuard older previous) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample flag=Some states ->
 gate older (if flag then None else Some previous) states ->
 monitored RequestsGuard.issue older (if flag then None else Some previous) states ->
 invGuard (if flag then None else Some previous) states.
Proof.
 case:flag.
 - move=> Eq Eval Ready Req. subst older.
   have Good:=CSRPortGuardLocal.evaluation _ _ _ _ _ _ Eval.
   have Source:=RequestsGuard.restore_gate _ _ _ Ready Req.
   have G:=CSRPortGuardRelaxed.bridge None None states Logic.I Good Source.
   exact (conj (CSRPortGuardSilentHistory.evaluation choices phase previous sample true states None erefl Eval G) (conj Good Logic.I)).
 - move=> [Prior [Before Past]] Eval Ready Req.
   have Good:=CSRPortGuardLocal.evaluation _ _ _ _ _ _ Eval.
   have Source:=RequestsGuard.restore_gate _ _ _ Ready Req.
   have G:CSRPortGuardSilentHistory.gates older (Some previous) states.
   { apply (CSRPortGuardRelaxed.bridge _ _ _);[|exact Good|exact Source].
     destruct older as [p|];last exact Logic.I. exact (CSRPortGuardRelaxed.good_values p Past). }
   exact (conj (CSRPortGuardSilentHistory.evaluation choices phase previous sample false states older Prior Eval G) (conj Good Before)).
Qed.
Print Assumptions nextGuard.
Definition invStatus older current :=
 CSRPortStatusTrace.CSRPortStatusTrace.invariant F.Initial older current /\
 CSRPortStatusRelaxed.checked current /\
 match older with None=>True | Some p=>CSRPortStatusRelaxed.checked p end.
Lemma nextStatus choices phase previous sample (flag:bool) states older :
 (if flag then older=None else invStatus older previous) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample flag=Some states ->
 gate older (if flag then None else Some previous) states ->
 monitored RequestsStatus.issue older (if flag then None else Some previous) states ->
 invStatus (if flag then None else Some previous) states.
Proof.
 case:flag.
 - move=> Eq Eval Ready Req. subst older.
   have Good:=CSRPortStatusLocal.evaluation _ _ _ _ _ _ Eval.
   have Full:=conj Good (CSRPortStatusShape.evaluation _ _ _ _ true _ Eval Logic.I).
   have Source:=RequestsStatus.restore_gate _ _ _ Ready Req.
   have G:=CSRPortStatusRelaxed.bridge None None states Logic.I Full Source.
   exact (conj (CSRPortStatusTrace.CSRPortStatusTrace.evaluation choices phase previous sample true states None erefl Eval G) (conj Full Logic.I)).
 - move=> [Prior [Before Past]] Eval Ready Req.
   have Good:=CSRPortStatusLocal.evaluation _ _ _ _ _ _ Eval.
   have Full:=conj Good (CSRPortStatusShape.evaluation _ _ _ _ false _ Eval (proj2 Before)).
   have Source:=RequestsStatus.restore_gate _ _ _ Ready Req.
   have G:CSRPortStatusTrace.CSRPortStatusTrace.gates older (Some previous) states.
   { apply (CSRPortStatusRelaxed.bridge _ _ _);[|exact Full|exact Source].
     destruct older as [p|];last exact Logic.I. exact (CSRPortStatusRelaxed.good_values p Past). }
   exact (conj (CSRPortStatusTrace.CSRPortStatusTrace.evaluation choices phase previous sample false states older Prior Eval G) (conj Full Before)).
Qed.
Print Assumptions nextStatus.
Definition invValue older current :=
 CSRPortValueTrace.CSRPortValueTrace.invariant F.Initial older current /\
 CSRPortValueLocal.good current /\
 match older with None=>True | Some p=>CSRPortValueLocal.good p end.
Lemma nextValue choices phase previous sample (flag:bool) states older :
 (if flag then older=None else invValue older previous) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample flag=Some states ->
 gate older (if flag then None else Some previous) states ->
 monitored RequestsValue.issue older (if flag then None else Some previous) states ->
 invValue (if flag then None else Some previous) states.
Proof.
 case:flag.
 - move=> Eq Eval Ready Req. subst older.
   have Good:=CSRPortValueLocal.evaluation _ _ _ _ _ _ Eval.
   have Source:=RequestsValue.restore_gate _ _ _ Ready Req.
   have G:=CSRPortValueRelaxed.bridge None None states Logic.I Good Source.
   exact (conj (CSRPortValueTrace.CSRPortValueTrace.evaluation choices phase previous sample true states None erefl Eval G) (conj Good Logic.I)).
 - move=> [Prior [Before Past]] Eval Ready Req.
   have Good:=CSRPortValueLocal.evaluation _ _ _ _ _ _ Eval.
   have Source:=RequestsValue.restore_gate _ _ _ Ready Req.
   have G:CSRPortValueTrace.CSRPortValueTrace.gates older (Some previous) states.
   { apply (CSRPortValueRelaxed.bridge _ _ _);[|exact Good|exact Source].
     destruct older as [p|];last exact Logic.I. exact (CSRPortValueRelaxed.good_values p Past). }
   exact (conj (CSRPortValueTrace.CSRPortValueTrace.evaluation choices phase previous sample false states older Prior Eval G) (conj Good Before)).
Qed.
Print Assumptions nextValue.
End CSRPortHistoryUpdate.
