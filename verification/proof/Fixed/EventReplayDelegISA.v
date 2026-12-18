From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CSRZero CSRPortData CSRPortWindow CSRPortCursorBase CSRPortResetWarm
 RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow.
From NutFixed Require LatestVisibleWrite LatestBoolSources.
From NutFixed Require Import RFPortStorage CSRPortDecode CSRPortCauseInput EventPortVector EventPortReferenceVector.
From NutFixed Require Import CSRPortTrapEdges CSRPortTrapSources CSRPortTrap CSRPortTrapLogic
 CSRPortTrapMux CSRPortALU RegisterEdge CSRPortPCResolved77 CSRPortResetFacts.
From NutProof Require Import LoExpressionFacts.

From NutFixed Require Import CSRPortGuardEdges CSRPortGuardSources CSRPortGuardIntent CSRPortGuardPolicy
 CSRPortReserved CSRPortArithmetic EventReplayCauseISA EventReplayDelegPaths EventReplaySavedPC CSRPortUniform CSRPortWritePolicy
 CSRPortOpcode CSRPortPlainAccess FixedCSRGuards FixedCSRXLen EventPortCommit CSRPortEventTrace CSRPortModeTime
 CSRPortMisaHistory CSRPortMisaStep CSRPortIRQPorts CSRPortIRQRoute.
Module EventReplayDelegHistory.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData CSRPortTrapLogic.CSRPortTrapLogic
 CSRPortGuardPolicy.CSRPortGuardPolicy CSRPortGuardIntent.Instructions CSRPortTrapIntent.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Inductive cell:=IntDeleg | ExcDeleg | Counter.
Definition dut b:=match b with
 |IntDeleg=>76589%num
 |ExcDeleg=>76591%num
 |Counter=>76593%num end.
Definition delay b:=match b with
 |IntDeleg=>76590%num
 |ExcDeleg=>76592%num
 |Counter=>76594%num end.
Definition physical b:=match b with
 |IntDeleg=>11517%num
 |ExcDeleg=>11519%num
 |Counter=>11511%num end.
Definition left_wire b:=match b with
 |IntDeleg=>9896%num
 |ExcDeleg=>9897%num
 |Counter=>9893%num end.
Definition right_wire b:=match b with
 |IntDeleg=>10517%num
 |ExcDeleg=>10520%num
 |Counter=>10536%num end.
Definition issued b x old:=match b with
 |IntDeleg=>option_map (candidate IRQ old) (mideleg_issue x)
 |ExcDeleg=>option_map (candidate EXC old) (medeleg_issue x)
 |Counter=>option_map result_of (mcounteren_issue x) end.
Definition reported b x old:=match b with
 |IntDeleg=>option_map (reference IRQ old) (mideleg_reference x)
 |ExcDeleg=>option_map (reference EXC old) (medeleg_reference x)
 |Counter=>option_map result_of (mcounteren_reference x) end.
Section Replay.
Variable b:cell.
Definition run_op (op:option bits) prior:=norm (resolve op prior).
Definition execute x prior:=if reset x then zeros 64 else run_op (issued b x prior) prior.
Definition report x prior:=run_op (reported b x prior) prior.
Definition retire x prior :=
 if active x 10444%num then zeros 64 else report x prior.
Fixpoint core (xs:seq Store.t):bits:=
 if xs is x::tail then execute x (core tail) else zeros 64.
Fixpoint spec (xs:seq Store.t):bits:=
 if xs is x::tail then retire x (spec tail) else zeros 64.
Definition visible (xs:seq Store.t) :=
 if xs is x::tail then report x (spec tail) else zeros 64.
Lemma core_size xs: size (core xs)=64.
Proof.
 case:xs=>[|x past];first reflexivity.
 cbn [core]. unfold execute. case:(reset x);first reflexivity.
 by rewrite /run_op /norm fit_uint_low size_low.
Qed.
Lemma spec_size xs: size (spec xs)=64.
Proof.
 case:xs=>[|x past];first reflexivity.
 cbn [spec]. unfold retire. case:(active x 10444%num);first reflexivity.
 by rewrite /report /run_op /norm fit_uint_low size_low.
Qed.
Lemma visible_size xs:size (visible xs)=64.
Proof.
 case:xs=>[|x past];first reflexivity.
 by rewrite /visible /report /run_op /norm fit_uint_low size_low.
Qed.
Lemma canon word:size word=64 -> word=norm word.
Proof. by move=> W;rewrite /norm fit_at_width. Qed.
Definition held (xs:seq Store.t) (a:C.module_state):=
 Store.acc (dut b) (C.next_registers a)=core xs /\
 Store.acc (delay b) (C.next_registers a)=core (behead xs) /\
 Store.acc (physical b) (C.next_registers a)=spec xs.
Definition ports (xs:seq Store.t) (s:Store.t):=
 Store.acc (left_wire b) s=core (behead (behead xs)) /\
 Store.acc (right_wire b) s=visible xs.
End Replay.
Module GuardEdges.
Import CSRPortGuardBindings CSRPortGuardEdges.GroupWrites CSRPortGuardEdges.CSRPortGuardSilentHistory.
Lemma view_Guard {choices phase prev sample state}
 (v:edge_view choices phase prev sample state) :
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state ->
 CSRPortGuardWriteEvaluation.view choices phase (view_types v) (view_initial_store v) (lane_store v).
Proof.
 move=> Run.
 have Valid:=successful_eval_valid_sample choices phase 1 [::lo_module_0] 0%num [::]
   prev sample false state lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Run.
 exact (CSRPortGuardWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid (view_settle v)).
Qed.
Section Edge.
Context {choices phase prev sample state}
 (v:edge_view choices phase prev sample state)
 (Eval:R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state).
Local Notation x:=(lane_store v).
Local Notation te:=(view_types v).
Lemma mideleg_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76589%num x=Store.acc 76589%num (C.next_registers old) /\
 Store.acc 76590%num x=Store.acc 76590%num (C.next_registers old) /\
 Store.acc 11517%num x=Store.acc 11517%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (view_Guard v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76589%num ltac:(do 4 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mideleg_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76590%num ltac:(do 5 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mideleg_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11517%num ltac:(do 10 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mideleg_spec_binding Curr)).
Qed.
Lemma mideleg_step old past :
 C.state_at [::] prev=Some old -> held IntDeleg past old ->
 held IntDeleg (x::past) (view_state v) /\ ports IntDeleg (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=mideleg_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76589%num x=norm (Store.acc 76589%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76590%num x=norm (Store.acc 76590%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11517%num x=norm (Store.acc 11517%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 [E2 E3]]]]]:=view_Guard v Eval.
 have [Types Ws]:=widths_cat te CSRPortGuardWriteCertificate.reg_widths _ W.
 have [W0 Next]:=widths_cat te CSRPortGuardWriteCones.mepc_widths _ Ws.
 have [W1 Tail]:=widths_cat te CSRPortGuardWriteCones.mtvec_widths _ Next.
 have [W2 W3]:=widths_cat te CSRPortGuardWriteCones.mideleg_widths _ Tail.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Before [Boot [RefPort DutPort]]]]]:=
   EventReplayDelegGuardPaths.mideleg_output choices phase _ _ E2 W2
    (proj1 (proj2 (proj2 (proj2 (proj2 Types))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types))))))))))) DW LW RW No.
 have Good:=CSRPortGuardSources.CSRPortGuardLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortGuardSources.CSRPortGuardLocal.good (view_root v) in Good.
 have [Ops [A0 [A1 [A2 A3]]]]:=Good.
 have [IX [IY _]]:=mideleg_projection x Ops A2.
 rewrite Before R1 in IY. rewrite D0 in IX.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mideleg_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mideleg_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mideleg_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (CSRPortWindow.CSRPortWindow.zero_mux te x 76680%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 12067%num 12066%num _ _ Boot RefPort).
 change (Store.acc 76590%num (C.next_registers (view_state v))=norm (Store.acc 76589%num x)) in NextL.
 have Read:Store.acc 10517%num x=report IntDeleg x (spec IntDeleg past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76589%num (C.next_registers (view_state v))=execute IntDeleg x (core IntDeleg past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /issue.
   rewrite /reset /CSRPortWindow.CSRPortWindow.reset /priority /choose.
   by case:(active x 76042%num);case:(active x 77895%num);case:(active x 79070%num).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11517%num (C.next_registers (view_state v))=retire IntDeleg x (spec IntDeleg past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
Lemma medeleg_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76591%num x=Store.acc 76591%num (C.next_registers old) /\
 Store.acc 76592%num x=Store.acc 76592%num (C.next_registers old) /\
 Store.acc 11519%num x=Store.acc 11519%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (view_Guard v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76591%num ltac:(do 6 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ medeleg_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76592%num ltac:(do 7 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ medeleg_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11519%num ltac:(do 11 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ medeleg_spec_binding Curr)).
Qed.
Lemma medeleg_step old past :
 C.state_at [::] prev=Some old -> held ExcDeleg past old ->
 held ExcDeleg (x::past) (view_state v) /\ ports ExcDeleg (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=medeleg_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76591%num x=norm (Store.acc 76591%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76592%num x=norm (Store.acc 76592%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11519%num x=norm (Store.acc 11519%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 [E2 E3]]]]]:=view_Guard v Eval.
 have [Types Ws]:=widths_cat te CSRPortGuardWriteCertificate.reg_widths _ W.
 have [W0 Next]:=widths_cat te CSRPortGuardWriteCones.mepc_widths _ Ws.
 have [W1 Tail]:=widths_cat te CSRPortGuardWriteCones.mtvec_widths _ Next.
 have [W2 W3]:=widths_cat te CSRPortGuardWriteCones.mideleg_widths _ Tail.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Before [Boot [RefPort DutPort]]]]]:=
   EventReplayDelegGuardPaths.medeleg_output choices phase _ _ E3 W3
    (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types))))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))))))))) DW LW RW No.
 have Good:=CSRPortGuardSources.CSRPortGuardLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortGuardSources.CSRPortGuardLocal.good (view_root v) in Good.
 have [Ops [A0 [A1 [A2 A3]]]]:=Good.
 have [IX [IY _]]:=medeleg_projection x Ops A3.
 rewrite Before R1 in IY. rewrite D0 in IX.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    medeleg_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    medeleg_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    medeleg_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (CSRPortWindow.CSRPortWindow.zero_mux te x 76681%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 12069%num 12068%num _ _ Boot RefPort).
 change (Store.acc 76592%num (C.next_registers (view_state v))=norm (Store.acc 76591%num x)) in NextL.
 have Read:Store.acc 10520%num x=report ExcDeleg x (spec ExcDeleg past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76591%num (C.next_registers (view_state v))=execute ExcDeleg x (core ExcDeleg past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /issue.
   rewrite /reset /CSRPortWindow.CSRPortWindow.reset /priority /choose.
   by case:(active x 76042%num);case:(active x 77895%num);case:(active x 79208%num).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11519%num (C.next_registers (view_state v))=retire ExcDeleg x (spec ExcDeleg past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
End Edge.
End GuardEdges.
Module TrapEdges.
Import CSRPortTrapBindings CSRPortTrapEdges.GroupWrites CSRPortTrapEdges.CSRPortTrapSilentHistory.
Lemma view_Trap {choices phase prev sample state}
 (v:edge_view choices phase prev sample state) :
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state ->
 CSRPortTrapWriteEvaluation.view choices phase (view_types v) (view_initial_store v) (lane_store v).
Proof.
 move=> Run.
 have Valid:=successful_eval_valid_sample choices phase 1 [::lo_module_0] 0%num [::]
   prev sample false state lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Run.
 exact (CSRPortTrapWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid (view_settle v)).
Qed.
Section Edge.
Context {choices phase prev sample state}
 (v:edge_view choices phase prev sample state)
 (Eval:R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state).
Local Notation x:=(lane_store v).
Local Notation te:=(view_types v).
Lemma mcounteren_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76593%num x=Store.acc 76593%num (C.next_registers old) /\
 Store.acc 76594%num x=Store.acc 76594%num (C.next_registers old) /\
 Store.acc 11511%num x=Store.acc 11511%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (view_Trap v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76593%num ltac:(do 6 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mcounteren_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76594%num ltac:(do 7 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mcounteren_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11511%num ltac:(do 11 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mcounteren_spec_binding Curr)).
Qed.
Lemma mcounteren_step old past :
 C.state_at [::] prev=Some old -> held Counter past old ->
 held Counter (x::past) (view_state v) /\ ports Counter (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=mcounteren_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76593%num x=norm (Store.acc 76593%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76594%num x=norm (Store.acc 76594%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11511%num x=norm (Store.acc 11511%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 [E2 E3]]]]]:=view_Trap v Eval.
 have [Types Ws]:=widths_cat te CSRPortTrapWriteCertificate.reg_widths _ W.
 have [W0 Next]:=widths_cat te CSRPortTrapWriteCones.sepc_widths _ Ws.
 have [W1 Tail]:=widths_cat te CSRPortTrapWriteCones.scause_widths _ Next.
 have [W2 W3]:=widths_cat te CSRPortTrapWriteCones.mcause_widths _ Tail.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Boot [RefPort DutPort]]]]:=
   EventReplayDelegTrapPaths.mcounteren_output choices phase _ _ E3 W3
    (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types))))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))))))))) DW LW RW No.
 have Good:=CSRPortTrapSources.CSRPortTrapLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortTrapSources.CSRPortTrapLocal.good (view_root v) in Good.
 have [Ops [A0 [A1 [A2 A3]]]]:=Good.
 have [IX IY]:=mcounteren_projection x Ops A3.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mcounteren_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mcounteren_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    mcounteren_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76691%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 12061%num 12060%num _ _ Boot RefPort).
 change (Store.acc 76594%num (C.next_registers (view_state v))=norm (Store.acc 76593%num x)) in NextL.
 have Read:Store.acc 10536%num x=report Counter x (spec Counter past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76593%num (C.next_registers (view_state v))=execute Counter x (core Counter past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /issue.
   rewrite /reset /CSRPortWindow.CSRPortWindow.reset /priority /choose.
   by case:(active x 76042%num);case:(active x 77895%num);case:(active x 79180%num).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11511%num (C.next_registers (view_state v))=retire Counter x (spec Counter past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
End Edge.
End TrapEdges.
Theorem history b choices init initial xs final stores:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some initial ->
 RFObservation.logged choices initial xs final stores ->
 exists state, C.state_at [::] final=Some state /\ held b stores state /\
  (stores<>[::] -> ports b stores (C.current_values state)).
Proof.
 move=> Init Log. induction Log as [|p prev prior sample states st Log IH Eval Root].
 - have [next [Here [s [i [env [Open [_ [_ Fin]]]]]]]]:=
     RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Init.
   exists next. split;first exact Here. split;last exact (fun N => False_rect _ (N Logic.eq_refl)).
   change (C.next_registers next = i) in Fin. unfold held. rewrite Fin.
   case:b.
   - exact (proj2 (CSRPortGuardStep.mideleg_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
   - exact (proj2 (CSRPortGuardStep.medeleg_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
   - exact (proj2 (CSRPortTrapStep.mcounteren_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
 move:IH=>[old [Before [Hold _]]].
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 exists (view_state v). split;first exact (view_root v).
 have Step:held b (lane_store v::prior) (view_state v) /\ ports b (lane_store v::prior) (lane_store v).
 { case:b Hold.
   - exact (GuardEdges.mideleg_step v Eval old prior Before).
   - exact (GuardEdges.medeleg_step v Eval old prior Before).
   - exact (TrapEdges.mcounteren_step v Eval old prior Before).
 }
 exact (conj (proj1 Step) (fun _ => proj2 Step)).
Qed.
Definition line b:=match b with
 |IntDeleg=>CSR_mideleg
 |ExcDeleg=>CSR_medeleg
 |Counter=>CSR_mcounteren end.
Lemma observed b: List.In (line b) rows.
Proof. case:b;[do 23 right|do 24 right|do 30 right];by left. Qed.
Lemma selectors b:enable (line b)=CSRPortResetFacts.CSRPortResetFacts.common_enable (match b with
 |IntDeleg=>9995%num
 |ExcDeleg=>9997%num
 |Counter=>10009%num end) /\
 lhs (line b)=left_wire b /\ rhs (line b)=right_wire b /\ CheckerRows.CheckerRows.width (line b)=64.
Proof. case:b;by repeat split. Qed.
Definition preserved b stores:=core b (behead (behead stores))=visible b stores.
Lemma whole b stores:preserved b stores <->core b (behead (behead stores))=visible b stores.
Proof. reflexivity. Qed.
Section Terminal.
Context {choices:F.invalid_choices} {inputs:seq (VarOrder.T*seq bits)} {result:C.execution}.
Variable initial:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Variable state:C.module_state.
Variable te:TE.env.
Hypothesis Snap:S.snapshot choices (R.observation_phase inputs) (C.final_state result) state te.
Variable b:cell.
Lemma ready past:
 RFObservation.logged choices initial (samples inputs) (C.final_state result) past ->
 CheckerRows.CheckerRows.enabled (line b) choices (R.observation_phase inputs) state ->
 ports b past (C.current_values state).
Proof.
 move=> Log On.
 have Gate:=proj1 (selectors b).
 have Commit:=CSRPortResetFacts.CSRPortResetFacts.selected_commit _ _
   choices (R.observation_phase inputs) state Gate On.
 have Active:is_zero (Store.acc 8990%num (C.current_values state))=false.
 { case D:(is_zero (Store.acc 8990%num (C.current_values state)));last reflexivity.
   by rewrite (CSRPortResetFacts.CSRPortResetFacts.rooted Snap D) in Commit. }
 have [q [older Shape]]:=CSRPortPCResolved77.CSRPortPCResolved77.live _ _ _ _ _ _ _
    Init Log (S.root Snap) Active.
 have [st [Root [_ Raw]]]:=history b _ _ _ _ _ _ Init Log.
 rewrite (S.root Snap) in Root. have Eq:=Some_inj Root. subst st.
 exact (Raw ltac:(by rewrite Shape)).
Qed.
Lemma local_iff stores :
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 (CheckerRows.CheckerRows.property (line b) choices (R.observation_phase inputs) (C.final_state result) <->
  (CheckerRows.CheckerRows.enabled (line b) choices (R.observation_phase inputs) state -> preserved b stores)).
Proof.
 move=> Log. split.
 - move=> Check On. have [D R0]:=ready stores Log On.
   have [I [J K]]:=proj2 (selectors b).
   have L:size (Store.acc (lhs (line b)) (C.current_values state))=CheckerRows.CheckerRows.width (line b).
   { by rewrite I K D core_size. }
   have W:size (Store.acc (rhs (line b)) (C.current_values state))=CheckerRows.CheckerRows.width (line b).
   { by rewrite J K R0 visible_size. }
   have Eq:=CheckerRowsExact.CheckerRowsExact.operands_necessary Snap (line b) (observed b) L W Check On.
   have Raw:Store.acc (left_wire b) (C.current_values state)=Store.acc (right_wire b) (C.current_values state).
   { by rewrite I J in Eq. }
   exact (proj2 (whole b stores) (Logic.eq_trans (Logic.eq_sym D) (Logic.eq_trans Raw R0))).
 move=> Consistent. apply (CheckerRows.CheckerRows.from_operands Snap (line b) (observed b)).
 move=> On. have [D R0]:=ready stores Log On.
 have Eq:=Logic.eq_trans D (Logic.eq_trans (proj1 (whole b stores) (Consistent On)) (Logic.eq_sym R0)).
 have [I [J _]]:=proj2 (selectors b). by rewrite I J.
Qed.
End Terminal.
Definition scope b choices inputs result:=
 forall initial stores state,ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 CheckerRows.CheckerRows.enabled (line b) choices (R.observation_phase inputs) state ->
 preserved b stores.
Theorem run_iff b choices inputs result :
 generated_lo_run choices inputs=Some result ->
 (CheckerRows.CheckerRows.property (line b) choices (R.observation_phase inputs) (C.final_state result) <->
  scope b choices inputs result).
Proof.
 move=> Run. have [st [te Snap]]:=S.observed _ _ _ Run.
 split.
 - move=> Check initial stores state Init Log Root.
   rewrite (S.root Snap) in Root. have E:=Some_inj Root. subst state.
   exact (proj1 (local_iff initial Init st te Snap b stores Log) Check).
 move=> Policy.
 have [state [stores [Here [[start [Init Log]] _]]]]:=RFObservation.generated_observation _ _ _ Run.
 exact (proj2 (local_iff start Init st te Snap b stores Log) (Policy start stores st Init Log (S.root Snap))).
Qed.


End EventReplayDelegHistory.
Module EventReplayDelegUpdate.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode CSRPortOpcode.CSRPortOpcode
 CSRPortGuardPolicy.CSRPortGuardPolicy CSRPortGuardIntent.Instructions CSRPortReserved.CSRPortReserved
 EventReplayDelegHistory.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation rv64:=FixedCSRXLen.FixedCSRXLen.rv64.
Local Notation strobe:=CSRPortIRQRoute.CSRPortIRQRoute.strobe.
Local Notation reset:=CSRPortTrapLogic.CSRPortTrapLogic.reset.
Local Notation value:=EventReplayUniformRoute.value.
Definition which b:=match b with IntDeleg=>CSRPortUniform.CSRPortUniform.UMideleg
 |ExcDeleg=>CSRPortUniform.CSRPortUniform.UMedeleg |Counter=>CSRPortUniform.CSRPortUniform.UMcounteren end.
Definition core_write b old source:=match b with
 |IntDeleg=>direct irq_mask irq_keep old source
 |ExcDeleg=>direct exc_mask exc_keep old source
 |Counter=>source end.
Definition ref_write b old source:=match b with
 |IntDeleg=>merge irq_mask old source
 |ExcDeleg=>merge exc_mask old source
 |Counter=>source end.
Definition hit_d b x:=strobe x 10 (CSRPortUniform.CSRPortUniform.number (which b)).
Definition issue b x old:=if reset x then Some (zeros 64) else
 if hit_d b x then Some (core_write b old (CSRPortALU.CSRPortALU.data (EventReplayUniformWrite.rmw (which b) x))) else None.
Lemma source b x old:issued b x old=if reset x then None else if hit_d b x then
 Some (core_write b old (CSRPortALU.CSRPortALU.data (CSRPortALU.CSRPortALU.ex_request x))) else None.
Proof.
 have Equal:issued b x old=if reset x then None else if hit_d b x then
 Some (core_write b old (CSRPortALU.CSRPortALU.data (CSRPortALU.CSRPortALU.ex_request x))) else None.
 { destruct b;unfold issued,mideleg_issue,medeleg_issue,CSRPortTrapIntent.mcounteren_issue,hit_d,strobe,which,CSRPortUniform.CSRPortUniform.number;
   case:(reset x);try reflexivity;by case:ifP. }
 exact Equal.
Qed.
Lemma actual {choices phase states state te} (snap:S.snapshot choices phase states state te) b prior:
 let x:=C.current_values state in norm (resolve (issue b x prior) prior)=execute b x prior.
Proof.
 move=> x. rewrite /execute /run_op /issue source.
 case:(reset x);first reflexivity.
 case G:(hit_d b x);last reflexivity.
 have Code:CSRPortWritePolicy.CSRPortWritePolicy.code 10 (CSRPortUniform.CSRPortUniform.number (which b))
 by destruct b;repeat split;reflexivity.
 rewrite (EventReplayUniformWrite.operand snap (which b) 10 Code G). reflexivity.
Qed.
Local Notation pick:=EventReplayUniformRoute.pick.
Local Notation addr:=CSRPortUniform.CSRPortUniform.number.
Local Notation group_on:=EventReplayUniformRoute.group_on.
Local Notation hit:=CSRPortWritePolicy.CSRPortWritePolicy.hit.
Local Notation select_value:=EventReplayUniformRoute.choose_value.

Definition route sup y f prev:=
 let d:=branch (hit y (addr sup)) (Some (Software (drive f y))) prev in
 let accepted:=match f with
 | RW=>(branch (active y 30666%num) (branch (active y 30706%num) d prev) prev)
 | RS=>(branch (active y 28500%num) (branch (active y 28538%num) (branch (active y 28545%num) d prev) prev) prev)
 | RC=>(branch (active y 26329%num) (branch (active y 26368%num) (branch (active y 26375%num) d prev) prev) prev)
 | RWI=>(branch (active y 24129%num) (branch (active y 24168%num) d prev) prev)
 | RSI=>(branch (active y 21965%num) (branch (active y 22003%num) (branch (active y 22008%num) d prev) prev) prev)
 | RCI=>(branch (active y 19631%num) (branch (active y 19670%num) (branch (active y 19676%num) d prev) prev) prev)
 end in branch (group_on f y) accepted prev.
Lemma two (g a b h:bool) (d p:option command):
 branch g (branch a (branch b (branch h d p) p) p) p=
 if g && (a && b) && h then d else p.
Proof. by destruct g,a,b,h. Qed.
Lemma three (g a b c h:bool) (d p:option command):
 branch g (branch a (branch b (branch c (branch h d p) p) p) p) p=
 if g && (a && b && c) && h then d else p.
Proof. by destruct g,a,b,c,h. Qed.
Lemma chooses sup y f prev:route sup y f prev=
 if pick sup y f then Some (Software (drive f y)) else prev.
Proof.
 unfold route,EventReplayUniformRoute.pick. destruct f;cbn [CSRPortWritePolicy.CSRPortWritePolicy.permit];
 [apply two|apply three|apply three|apply two|apply three|apply three].
Qed.
Definition raw sup y:= 
 let qRW:=route sup y RW None in
 let qRS:=route sup y RS qRW in
 let qRC:=route sup y RC qRS in
 let qRWI:=route sup y RWI qRC in
 let qRSI:=route sup y RSI qRWI in
 let qRCI:=route sup y RCI qRSI in
qRCI.
Definition region_of (d:bool):=if d then IRQ else EXC.
Definition row (d:bool):=if d then IntDeleg else ExcDeleg.
Definition effect d old:=CSRPortGuardPolicy.CSRPortGuardPolicy.reference (region_of d) old.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation y:=(C.current_values state).
Lemma step d old f prev v:rv64 y->
 option_map (effect d old) prev=option_map (ref_write (row d) old) v ->
 option_map (effect d old) (route (which (row d)) y f prev)=
 option_map (ref_write (row d) old) (select_value (which (row d)) y f v).
Proof.
 move=> Mode IH. rewrite chooses /EventReplayUniformRoute.choose_value.
 case G:(pick (which (row d)) y f);last exact IH.
 have /andP[_ H]:=G.
 have A:=CSRPortPlainAccess.CSRPortPlainAccess.selected_address y (addr (which (row d)))
   (proj2 (FixedCSRGuards.FixedCSRGuards.address snap)) H.
 rewrite -(EventReplayUniformWrite.compute_r snap (which (row d)) f Mode A). by destruct d.
Qed.
Lemma usual d old:rv64 y->option_map (effect d old) (raw (which (row d)) y)=
 option_map (ref_write (row d) old) (value (which (row d)) y).
Proof.
 move=> Mode. unfold raw,EventReplayUniformRoute.value.
 do 6 (apply step;first exact Mode). reflexivity.
Qed.
End Current.
Definition write b y old:=if active y 11610%num then option_map (ref_write b old) (value (which b) y) else None.
Lemma decoded (d:bool) y:(if d then mideleg_reference y else medeleg_reference y)=
 branch (active y 11610%num) (raw (which (row d)) y) None.
Proof. destruct d;reflexivity. Qed.
Lemma counter y:CSRPortTrapIntent.mcounteren_reference y=
 if active y 11610%num then EventReplayUniformRoute.raw (which Counter) y else None.
Proof. reflexivity. Qed.
Lemma report_value {choices phase states state te} (snap:S.snapshot choices phase states state te) b old:
 let y:=C.current_values state in (active y 11610%num=true->rv64 y) ->
 reported b y old=write b y old.
Proof.
 move=> y Warm. rewrite /write. destruct b.
 - have P:mideleg_reference y=branch (active y 11610%num) (raw (which (row true)) y) None:=decoded true y.
   rewrite /reported P /branch. case G:(active y 11610%num);last reflexivity. exact (usual snap true old (Warm G)).
 - have P:medeleg_reference y=branch (active y 11610%num) (raw (which (row false)) y) None:=decoded false y.
   rewrite /reported P /branch. case G:(active y 11610%num);last reflexivity. exact (usual snap false old (Warm G)).
 rewrite /reported counter. case G:(active y 11610%num);last reflexivity.
 rewrite (EventReplayUniformRoute.ordinary snap (which Counter) (Warm G)).
 by case:(value (which Counter) y).
Qed.
End EventReplayDelegUpdate.
Module EventReplayDelegISA.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData EventReplayDelegHistory.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Fixpoint processor b (stores:seq Store.t):bits:=
 if stores is x::past then norm (resolve (EventReplayDelegUpdate.issue b x (processor b past)) (processor b past)) else zeros 64.
Fixpoint reference b (clock:bool) (stores:seq Store.t):bits:=
 if stores is y::past then
 if clock && active y 10444%num then zeros 64 else
 norm (resolve (EventReplayDelegUpdate.write b y (reference b true past)) (reference b true past))
 else zeros 64.
Definition boundary b stores:=processor b (behead (behead stores))=reference b false stores.
Lemma delivery b (clock:bool) y past:
 (if clock then spec b (y::past) else visible b (y::past))=
 (if clock && active y 10444%num then zeros 64 else
 norm (resolve (reported b y (spec b past)) (spec b past))).
Proof. destruct clock;reflexivity. Qed.
Lemma left b choices initial stores:forall xs states,RFObservation.logged choices initial xs states stores ->
 processor b stores=core b stores.
Proof.
 induction stores as [|x past IH];first by intros;reflexivity.
 move=> xs states Log.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst x. have Snap:=RFStorage.snapshot v.
 cbn [processor core]. rewrite (IH _ _ Old).
 exact (EventReplayDelegUpdate.actual Snap b _).
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Variable initial:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Lemma right b stores:forall xs states rest (clock:bool),RFObservation.logged choices initial xs states stores ->
 samples inputs=cat xs rest ->
 reference b clock stores=(if clock then spec b stores else visible b stores).
Proof.
 induction stores as [|y past IH].
 - move=> xs states rest clock _ _. destruct clock;reflexivity.
 move=> xs states rest clock Log Whole.
 have [p [prev [i [v [Old [Y [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst y. have Snap:=RFStorage.snapshot v.
 have Cut:samples inputs=cat p (i::rest) by rewrite Whole Full cat_rcons.
 have [_ [_ High]]:=CSRPortModeTime.CSRPortModeTime.timing _ _ _ _ _ _ Run Cut.
 have Trace:=CSRPortEventTrace.CSRPortEventTrace.execution _ _ _ _ _ Old.
 have Warm:active (lane_store v) 11610%num=true ->FixedCSRXLen.FixedCSRXLen.rv64 (lane_store v).
 { move=> Live. destruct p as [|first tail].
   - have Nil:prev=initial.
     { unfold ProtocolRun.execute in Trace. cbn [R.execute_samples] in Trace. by injection Trace. }
     rewrite Nil in EX.
     have Off:=proj1 (proj2 (CSRPortResetWarm.CSRPortResetWarm.startup _ _ _ Init) i _ EX).
     have Fire:=EventPortCommit.EventPortCommit.from_reference Snap (negbTE Live).
     by rewrite (Off _ (S.root Snap)) in Fire.
   have Prev:=CSRPortMisaHistory.CSRPortMisaHistory.prefix _ _ _ first tail _ Init High Trace.
   have Hist:=proj2 (CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ Prev EX) _ (S.root Snap).
   by rewrite /FixedCSRXLen.FixedCSRXLen.rv64 /lane_store Hist. }
 cbn [reference]. rewrite delivery. rewrite (IH _ _ _ true Old Cut) (EventReplayDelegUpdate.report_value Snap b (spec b past) Warm).
 reflexivity.
Qed.
Lemma equivalence b stores:RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 (preserved b stores <->boundary b stores).
Proof.
 move=> Log. have [xs [s L]]:=EventReplayCauseISA.smaller _ _ _ _ _ Log. have [ys [t P]]:=EventReplayCauseISA.smaller _ _ _ _ _ L.
 have End:samples inputs=cat (samples inputs) [::] by rewrite cats0.
 rewrite /boundary (left b _ _ _ _ _ P) (right b _ _ _ _ false Log End).
 exact (whole _ _).
Qed.
End Run.
Definition rule b choices inputs result:=forall initial stores state,
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 CheckerRows.CheckerRows.enabled (line b) choices (R.observation_phase inputs) state ->
 boundary b stores.
Theorem full b choices inputs result:generated_lo_run choices inputs=Some result ->
 (CheckerRows.CheckerRows.property (line b) choices (R.observation_phase inputs) (C.final_state result)
  <->rule b choices inputs result).
Proof.
 move=> Run. refine (iff_trans (run_iff _ _ _ _ Run) _).
 split;move=> H initial stores state Init Log Root On.
 - exact (proj1 (equivalence _ _ _ Run _ Init b _ Log) (H _ _ _ Init Log Root On)).
 exact (proj2 (equivalence _ _ _ Run _ Init b _ Log) (H _ _ _ Init Log Root On)).
Qed.

Theorem iff29 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_58_29 choices (R.observation_phase inputs) (C.final_state result)
  <->rule IntDeleg choices inputs result).
Proof. exact (full IntDeleg choices inputs result). Qed.
Theorem iff30 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_57_30 choices (R.observation_phase inputs) (C.final_state result)
  <->rule ExcDeleg choices inputs result).
Proof. exact (full ExcDeleg choices inputs result). Qed.
Theorem iff36 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_51_36 choices (R.observation_phase inputs) (C.final_state result)
  <->rule Counter choices inputs result).
Proof. exact (full Counter choices inputs result). Qed.
Definition audit:=(@iff29,@iff30,@iff36).
Print Assumptions audit.
End EventReplayDelegISA.
