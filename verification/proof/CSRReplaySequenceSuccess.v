From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalExpr.
From NutProof Require NutCoreModel NutCoreExecutionWitness NutCoreSegmentSetup CSRReplayStaticAction CSRReplayRegisterWidths CSRReplayRegisterWidthEvaluation CSRReplayInitialMemoryState CSRReplayActualInitialSuccess.
Module CSRReplaySequenceSuccess.
Definition state_typed states : Prop := exists state,
 LoCircuit.LoCircuit.state_at[::]states=Some state /\
 CSRReplayRegisterWidths.CSRReplayRegisterWidths.registers_typed(LoCircuit.LoCircuit.next_registers state) /\
 CSRReplayStaticAction.CSRReplayStaticAction.memories_typed(LoCircuit.LoCircuit.next_memories state).
Definition sample_ok sample := LoCircuit.LoCircuit.valid_sample NutCoreModel.lo_module_0_ports sample &&
 (map fst sample == map LoCircuit.LoCircuit.port_id(filter LoCircuit.LoCircuit.is_input NutCoreModel.lo_module_0_ports)).
Definition cycle_handler choices : Prop := forall phase previous sample,
 state_typed previous ->sample_ok sample=true ->exists states,
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1[::NutCoreModel.lo_module_0]0%num[::]previous sample false=Some states /\ state_typed states.
Theorem execute_samples_success choices : cycle_handler choices ->forall samples,
 all sample_ok samples=true ->forall index initial,state_typed initial ->exists final,
 LoFormalCircuit.LoFormalCircuit.execute_samples choices index[::NutCoreModel.lo_module_0]0%num samples initial=Some final /\ state_typed final.
Proof.
 intros Step samples. induction samples as[|sample tail IH];intros Good index initial Typed.
 - exists initial. split;[reflexivity|exact Typed].
 - move/andP:Good=>[Head Tail].
   have[next[Run Next]]:=Step(LoFormalExpr.LoFormalExpr.Cycle index)initial sample Typed Head.
   have[final[Execute Final]]:=IH Tail index.+1 next Next.
   exists final. split;last exact Final.
   cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Run. exact Execute.
Qed.
Theorem initial_run_typed choices phase previous sample states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1[::NutCoreModel.lo_module_0]0%num[::]previous sample true=Some states ->state_typed states.
Proof.
 intros Run.
 have[state[Root Registers]]:=CSRReplayRegisterWidthEvaluation.CSRReplayRegisterWidthEvaluation.actual_evaluation_register_widths choices phase previous sample true states Run.
 have[other[Other Memories]]:=CSRReplayInitialMemoryState.CSRReplayInitialMemoryState.actual_initial_memories_typed choices phase previous sample states Run.
 rewrite Root in Other. injection Other as Same. subst other.
 exists state. exact(conj Root(conj Registers Memories)).
Qed.
Theorem actual_initial_success_typed : exists initial,
 LoFormalCircuit.LoFormalCircuit.eval_module NutCoreExecutionWitness.nut_witness_choices LoFormalExpr.LoFormalExpr.Initial 1[::NutCoreModel.lo_module_0]0%num[::][::]NutCoreSegmentSetup.nut_seg_inputs true=Some initial /\state_typed initial.
Proof.
 have[initial Run]:=CSRReplayActualInitialSuccess.CSRReplayActualInitialSuccess.actual_initial_success.
 exists initial. split;first exact Run. exact(initial_run_typed _ _ _ _ _ Run).
Qed.
Print Assumptions execute_samples_success.
Print Assumptions actual_initial_success_typed.
End CSRReplaySequenceSuccess.
