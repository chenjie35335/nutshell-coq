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

From NutFixed Require Import CSRPortPlainRead CSRPortIntent CSRPortLocal CSRPortBindings CSRPortWrites
 CSRPortWriteCones CSRPortWriteCertificate CSRPortWriteEvaluation CSRPortSilentHistory CSRPortStep
 CSRPortAddr CSRPortAddrEdges CSRPortConfig CSRPortConfigEdges EventReplayPlainPaths.
From NutFixed Require Import EventReplayCauseISA EventReplayCauseSoftware CSRPortReadSources CSRPortAnchors
 CSRPortOpcode CSRPortPlainAccess CSRPortPlainOmit CSRPortWritePolicy CSRPortIRQRoute
 CSRPortIssueEnable CSRPortPlainMatch CSRPortThreeView CSRPortEventTrace CSRPortModeTime
 CSRPortMisaHistory CSRPortMisaStep CSRPortIRQPorts EventPortCommit FixedCSRXLen FixedCSRReadPorts FixedCSRGuards.
Module EventReplayPlainHistory.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData CSRPortPlainRead.CSRPortPlainRead.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation cell:=CSRPortPlainRead.CSRPortPlainRead.port.
Definition dut b:=match b with
 |MScratch=>76597%num
 |SScratch=>76567%num
 |Config0=>76563%num
 |Config1=>76561%num
 |Addr3=>76549%num
 |Addr2=>76551%num
 |Addr1=>76553%num
 |Addr0=>76555%num
 |Config3=>76557%num
 |Config2=>76559%num
 |STVec=>76573%num
 |SCounterEn=>76577%num end.
Definition delay b:=match b with
 |MScratch=>76598%num
 |SScratch=>76568%num
 |Config0=>76564%num
 |Config1=>76562%num
 |Addr3=>76550%num
 |Addr2=>76552%num
 |Addr1=>76554%num
 |Addr0=>76556%num
 |Config3=>76558%num
 |Config2=>76560%num
 |STVec=>76574%num
 |SCounterEn=>76578%num end.
Definition physical b:=match b with
 |MScratch=>11505%num
 |SScratch=>11077%num
 |Config0=>11487%num
 |Config1=>11485%num
 |Addr3=>11449%num
 |Addr2=>11451%num
 |Addr1=>11453%num
 |Addr0=>11455%num
 |Config3=>11481%num
 |Config2=>11483%num
 |STVec=>11085%num
 |SCounterEn=>11083%num end.
Definition left_wire b:=match b with
 |MScratch=>9890%num
 |SScratch=>9676%num
 |Config0=>9881%num
 |Config1=>9880%num
 |Addr3=>9862%num
 |Addr2=>9863%num
 |Addr1=>9864%num
 |Addr0=>9865%num
 |Config3=>9878%num
 |Config2=>9879%num
 |STVec=>9680%num
 |SCounterEn=>9679%num end.
Definition right_wire b:=match b with
 |MScratch=>10542%num
 |SScratch=>10490%num
 |Config0=>10484%num
 |Config1=>10481%num
 |Addr3=>10463%num
 |Addr2=>10466%num
 |Addr1=>10469%num
 |Addr0=>10472%num
 |Config3=>10475%num
 |Config2=>10478%num
 |STVec=>10508%num
 |SCounterEn=>10514%num end.
Definition issued b:=match b with
 |MScratch=>CSRPortIntent.CSRPortIntent.mscratch_issue
 |SScratch=>CSRPortIntent.CSRPortIntent.sscratch_issue
 |Config0=>CSRPortIntent.CSRPortIntent.pmpcfg0_issue
 |Config1=>CSRPortIntent.CSRPortIntent.pmpcfg1_issue
 |Addr3=>CSRPortAddrIntent.pmpaddr3_issue
 |Addr2=>CSRPortAddrIntent.pmpaddr2_issue
 |Addr1=>CSRPortAddrIntent.pmpaddr1_issue
 |Addr0=>CSRPortAddrIntent.pmpaddr0_issue
 |Config3=>CSRPortConfigIntent.pmpcfg3_issue
 |Config2=>CSRPortConfigIntent.pmpcfg2_issue
 |STVec=>CSRPortConfigIntent.stvec_issue
 |SCounterEn=>CSRPortConfigIntent.scounteren_issue end.
Definition reported b:=match b with
 |MScratch=>CSRPortIntent.CSRPortIntent.mscratch_reference
 |SScratch=>CSRPortIntent.CSRPortIntent.sscratch_reference
 |Config0=>CSRPortIntent.CSRPortIntent.pmpcfg0_reference
 |Config1=>CSRPortIntent.CSRPortIntent.pmpcfg1_reference
 |Addr3=>CSRPortAddrIntent.pmpaddr3_reference
 |Addr2=>CSRPortAddrIntent.pmpaddr2_reference
 |Addr1=>CSRPortAddrIntent.pmpaddr1_reference
 |Addr0=>CSRPortAddrIntent.pmpaddr0_reference
 |Config3=>CSRPortConfigIntent.pmpcfg3_reference
 |Config2=>CSRPortConfigIntent.pmpcfg2_reference
 |STVec=>CSRPortConfigIntent.stvec_reference
 |SCounterEn=>CSRPortConfigIntent.scounteren_reference end.
Section Replay.
Variable b:cell.
Definition run_op op prior :=
 norm (resolve (option_map CSRPortALU.CSRPortALU.data op) prior).
Definition execute x prior :=
 if reset x then zeros 64 else run_op (issued b x) prior.
Definition report x prior := run_op (reported b x) prior.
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
Lemma view_Basic {choices phase prev sample state}
 (v:edge_view choices phase prev sample state) :
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state ->
 CSRPortWriteEvaluation.CSRPortWriteEvaluation.view choices phase (view_types v) (view_initial_store v) (lane_store v).
Proof.
 move=> Run.
 have Valid:=successful_eval_valid_sample choices phase 1 [::lo_module_0] 0%num [::]
   prev sample false state lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Run.
 exact (CSRPortWriteEvaluation.CSRPortWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid (view_settle v)).
Qed.
Section Edge.
Context {choices phase prev sample state}
 (v:edge_view choices phase prev sample state)
 (Eval:R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state).
Local Notation x:=(lane_store v).
Local Notation te:=(view_types v).
Lemma mscratch_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76597%num x=Store.acc 76597%num (C.next_registers old) /\
 Store.acc 76598%num x=Store.acc 76598%num (C.next_registers old) /\
 Store.acc 11505%num x=Store.acc 11505%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (view_Basic v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76597%num ltac:(do 0 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.mscratch_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76598%num ltac:(do 1 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.mscratch_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11505%num ltac:(do 8 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.mscratch_spec_binding Curr)).
Qed.
Lemma mscratch_step old past :
 C.state_at [::] prev=Some old -> held MScratch past old ->
 held MScratch (x::past) (view_state v) /\ ports MScratch (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=mscratch_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76597%num x=norm (Store.acc 76597%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76598%num x=norm (Store.acc 76598%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11505%num x=norm (Store.acc 11505%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 [E2 E3]]]]]:=view_Basic v Eval.
 have [Types Ws]:=CSRPortSilentHistory.CSRPortSilentHistory.widths_cat te CSRPortWriteCertificate.CSRPortWriteCertificate.reg_widths _ W.
 have [W0 Next]:=CSRPortSilentHistory.CSRPortSilentHistory.widths_cat te CSRPortWriteCones.CSRPortWriteCones.mscratch_widths _ Ws.
 have [W1 Tail]:=CSRPortSilentHistory.CSRPortSilentHistory.widths_cat te CSRPortWriteCones.CSRPortWriteCones.sscratch_widths _ Next.
 have [W2 W3]:=CSRPortSilentHistory.CSRPortSilentHistory.widths_cat te CSRPortWriteCones.CSRPortWriteCones.pmpcfg0_widths _ Tail.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Boot [RefPort DutPort]]]]:=
   EventReplayPlainBasicPaths.mscratch_output choices phase _ _ E0 W0
    (proj1 Types) (proj1 (proj2 Types)) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types))))))))) DW LW RW No.
 have Good:=CSRPortLocal.CSRPortLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortLocal.CSRPortLocal.good (view_root v) in Good.
 have [Ops [A0 [A1 [A2 A3]]]]:=Good.
 have [IX IY]:=CSRPortIntent.CSRPortIntent.mscratch_projection x Ops A0.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortBindings.CSRPortBindings.mscratch_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortBindings.CSRPortBindings.mscratch_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortBindings.CSRPortBindings.mscratch_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76679%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 12055%num 12054%num _ _ Boot RefPort).
 change (Store.acc 76598%num (C.next_registers (view_state v))=norm (Store.acc 76597%num x)) in NextL.
 have Read:Store.acc 10542%num x=report MScratch x (spec MScratch past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76597%num (C.next_registers (view_state v))=execute MScratch x (core MScratch past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /CSRPortWrites.CSRPortWrites.issue.
   rewrite /CSRPortWrites.CSRPortWrites.reset /CSRPortWindow.CSRPortWindow.reset. rewrite /choose. by case:(active x 76042%num);case:(active x 79049%num).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11505%num (C.next_registers (view_state v))=retire MScratch x (spec MScratch past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
Lemma sscratch_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76567%num x=Store.acc 76567%num (C.next_registers old) /\
 Store.acc 76568%num x=Store.acc 76568%num (C.next_registers old) /\
 Store.acc 11077%num x=Store.acc 11077%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (view_Basic v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76567%num ltac:(do 2 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.sscratch_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76568%num ltac:(do 3 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.sscratch_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11077%num ltac:(do 9 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.sscratch_spec_binding Curr)).
Qed.
Lemma sscratch_step old past :
 C.state_at [::] prev=Some old -> held SScratch past old ->
 held SScratch (x::past) (view_state v) /\ ports SScratch (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=sscratch_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76567%num x=norm (Store.acc 76567%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76568%num x=norm (Store.acc 76568%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11077%num x=norm (Store.acc 11077%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 [E2 E3]]]]]:=view_Basic v Eval.
 have [Types Ws]:=CSRPortSilentHistory.CSRPortSilentHistory.widths_cat te CSRPortWriteCertificate.CSRPortWriteCertificate.reg_widths _ W.
 have [W0 Next]:=CSRPortSilentHistory.CSRPortSilentHistory.widths_cat te CSRPortWriteCones.CSRPortWriteCones.mscratch_widths _ Ws.
 have [W1 Tail]:=CSRPortSilentHistory.CSRPortSilentHistory.widths_cat te CSRPortWriteCones.CSRPortWriteCones.sscratch_widths _ Next.
 have [W2 W3]:=CSRPortSilentHistory.CSRPortSilentHistory.widths_cat te CSRPortWriteCones.CSRPortWriteCones.pmpcfg0_widths _ Tail.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Boot [RefPort DutPort]]]]:=
   EventReplayPlainBasicPaths.sscratch_output choices phase _ _ E1 W1
    (proj1 (proj2 (proj2 Types))) (proj1 (proj2 (proj2 (proj2 Types)))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))))))) DW LW RW No.
 have Good:=CSRPortLocal.CSRPortLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortLocal.CSRPortLocal.good (view_root v) in Good.
 have [Ops [A0 [A1 [A2 A3]]]]:=Good.
 have [IX IY]:=CSRPortIntent.CSRPortIntent.sscratch_projection x Ops A1.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortBindings.CSRPortBindings.sscratch_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortBindings.CSRPortBindings.sscratch_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortBindings.CSRPortBindings.sscratch_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76665%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 11627%num 11626%num _ _ Boot RefPort).
 change (Store.acc 76568%num (C.next_registers (view_state v))=norm (Store.acc 76567%num x)) in NextL.
 have Read:Store.acc 10490%num x=report SScratch x (spec SScratch past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76567%num (C.next_registers (view_state v))=execute SScratch x (core SScratch past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /CSRPortWrites.CSRPortWrites.issue.
   rewrite /CSRPortWrites.CSRPortWrites.reset /CSRPortWindow.CSRPortWindow.reset. rewrite /choose. by case:(active x 76042%num);case:(active x 79214%num).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11077%num (C.next_registers (view_state v))=retire SScratch x (spec SScratch past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
Lemma pmpcfg0_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76563%num x=Store.acc 76563%num (C.next_registers old) /\
 Store.acc 76564%num x=Store.acc 76564%num (C.next_registers old) /\
 Store.acc 11487%num x=Store.acc 11487%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (view_Basic v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76563%num ltac:(do 4 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.pmpcfg0_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76564%num ltac:(do 5 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.pmpcfg0_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11487%num ltac:(do 10 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.pmpcfg0_spec_binding Curr)).
Qed.
Lemma pmpcfg0_step old past :
 C.state_at [::] prev=Some old -> held Config0 past old ->
 held Config0 (x::past) (view_state v) /\ ports Config0 (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=pmpcfg0_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76563%num x=norm (Store.acc 76563%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76564%num x=norm (Store.acc 76564%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11487%num x=norm (Store.acc 11487%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 [E2 E3]]]]]:=view_Basic v Eval.
 have [Types Ws]:=CSRPortSilentHistory.CSRPortSilentHistory.widths_cat te CSRPortWriteCertificate.CSRPortWriteCertificate.reg_widths _ W.
 have [W0 Next]:=CSRPortSilentHistory.CSRPortSilentHistory.widths_cat te CSRPortWriteCones.CSRPortWriteCones.mscratch_widths _ Ws.
 have [W1 Tail]:=CSRPortSilentHistory.CSRPortSilentHistory.widths_cat te CSRPortWriteCones.CSRPortWriteCones.sscratch_widths _ Next.
 have [W2 W3]:=CSRPortSilentHistory.CSRPortSilentHistory.widths_cat te CSRPortWriteCones.CSRPortWriteCones.pmpcfg0_widths _ Tail.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Boot [RefPort DutPort]]]]:=
   EventReplayPlainBasicPaths.pmpcfg0_output choices phase _ _ E2 W2
    (proj1 (proj2 (proj2 (proj2 (proj2 Types))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types))))))))))) DW LW RW No.
 have Good:=CSRPortLocal.CSRPortLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortLocal.CSRPortLocal.good (view_root v) in Good.
 have [Ops [A0 [A1 [A2 A3]]]]:=Good.
 have [IX IY]:=CSRPortIntent.CSRPortIntent.pmpcfg0_projection x Ops A2.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortBindings.CSRPortBindings.pmpcfg0_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortBindings.CSRPortBindings.pmpcfg0_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortBindings.CSRPortBindings.pmpcfg0_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76678%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 12037%num 12036%num _ _ Boot RefPort).
 change (Store.acc 76564%num (C.next_registers (view_state v))=norm (Store.acc 76563%num x)) in NextL.
 have Read:Store.acc 10484%num x=report Config0 x (spec Config0 past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76563%num (C.next_registers (view_state v))=execute Config0 x (core Config0 past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /CSRPortWrites.CSRPortWrites.issue.
   rewrite /CSRPortWrites.CSRPortWrites.reset /CSRPortWindow.CSRPortWindow.reset. rewrite /choose. by case:(active x 76042%num);case:(active x 79021%num).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11487%num (C.next_registers (view_state v))=retire Config0 x (spec Config0 past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
Lemma pmpcfg1_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76561%num x=Store.acc 76561%num (C.next_registers old) /\
 Store.acc 76562%num x=Store.acc 76562%num (C.next_registers old) /\
 Store.acc 11485%num x=Store.acc 11485%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (view_Basic v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76561%num ltac:(do 6 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.pmpcfg1_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76562%num ltac:(do 7 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.pmpcfg1_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11485%num ltac:(do 11 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortBindings.CSRPortBindings.pmpcfg1_spec_binding Curr)).
Qed.
Lemma pmpcfg1_step old past :
 C.state_at [::] prev=Some old -> held Config1 past old ->
 held Config1 (x::past) (view_state v) /\ ports Config1 (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=pmpcfg1_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76561%num x=norm (Store.acc 76561%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76562%num x=norm (Store.acc 76562%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11485%num x=norm (Store.acc 11485%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 [E2 E3]]]]]:=view_Basic v Eval.
 have [Types Ws]:=CSRPortSilentHistory.CSRPortSilentHistory.widths_cat te CSRPortWriteCertificate.CSRPortWriteCertificate.reg_widths _ W.
 have [W0 Next]:=CSRPortSilentHistory.CSRPortSilentHistory.widths_cat te CSRPortWriteCones.CSRPortWriteCones.mscratch_widths _ Ws.
 have [W1 Tail]:=CSRPortSilentHistory.CSRPortSilentHistory.widths_cat te CSRPortWriteCones.CSRPortWriteCones.sscratch_widths _ Next.
 have [W2 W3]:=CSRPortSilentHistory.CSRPortSilentHistory.widths_cat te CSRPortWriteCones.CSRPortWriteCones.pmpcfg0_widths _ Tail.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Boot [RefPort DutPort]]]]:=
   EventReplayPlainBasicPaths.pmpcfg1_output choices phase _ _ E3 W3
    (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types))))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))))))))) DW LW RW No.
 have Good:=CSRPortLocal.CSRPortLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortLocal.CSRPortLocal.good (view_root v) in Good.
 have [Ops [A0 [A1 [A2 A3]]]]:=Good.
 have [IX IY]:=CSRPortIntent.CSRPortIntent.pmpcfg1_projection x Ops A3.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortBindings.CSRPortBindings.pmpcfg1_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortBindings.CSRPortBindings.pmpcfg1_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortBindings.CSRPortBindings.pmpcfg1_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76677%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 12035%num 12034%num _ _ Boot RefPort).
 change (Store.acc 76562%num (C.next_registers (view_state v))=norm (Store.acc 76561%num x)) in NextL.
 have Read:Store.acc 10481%num x=report Config1 x (spec Config1 past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76561%num (C.next_registers (view_state v))=execute Config1 x (core Config1 past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /CSRPortWrites.CSRPortWrites.issue.
   rewrite /CSRPortWrites.CSRPortWrites.reset /CSRPortWindow.CSRPortWindow.reset. rewrite /choose. by case:(active x 76042%num);case:(active x 79056%num).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11485%num (C.next_registers (view_state v))=retire Config1 x (spec Config1 past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
End Edge.
Lemma view_Address {choices phase prev sample state}
 (v:edge_view choices phase prev sample state) :
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state ->
 CSRPortAddrWriteEvaluation.view choices phase (view_types v) (view_initial_store v) (lane_store v).
Proof.
 move=> Run.
 have Valid:=successful_eval_valid_sample choices phase 1 [::lo_module_0] 0%num [::]
   prev sample false state lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Run.
 exact (CSRPortAddrWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid (view_settle v)).
Qed.
Section Edge.
Context {choices phase prev sample state}
 (v:edge_view choices phase prev sample state)
 (Eval:R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state).
Local Notation x:=(lane_store v).
Local Notation te:=(view_types v).
Lemma pmpaddr3_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76549%num x=Store.acc 76549%num (C.next_registers old) /\
 Store.acc 76550%num x=Store.acc 76550%num (C.next_registers old) /\
 Store.acc 11449%num x=Store.acc 11449%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (view_Address v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76549%num ltac:(do 0 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr3_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76550%num ltac:(do 1 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr3_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11449%num ltac:(do 8 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr3_spec_binding Curr)).
Qed.
Lemma pmpaddr3_step old past :
 C.state_at [::] prev=Some old -> held Addr3 past old ->
 held Addr3 (x::past) (view_state v) /\ ports Addr3 (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=pmpaddr3_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76549%num x=norm (Store.acc 76549%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76550%num x=norm (Store.acc 76550%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11449%num x=norm (Store.acc 11449%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 [E2 E3]]]]]:=view_Address v Eval.
 have [Types Ws]:=CSRPortAddrSilentHistory.widths_cat te CSRPortAddrWriteCertificate.reg_widths _ W.
 have [W0 Next]:=CSRPortAddrSilentHistory.widths_cat te CSRPortAddrWriteCones.pmpaddr3_widths _ Ws.
 have [W1 Tail]:=CSRPortAddrSilentHistory.widths_cat te CSRPortAddrWriteCones.pmpaddr2_widths _ Next.
 have [W2 W3]:=CSRPortAddrSilentHistory.widths_cat te CSRPortAddrWriteCones.pmpaddr1_widths _ Tail.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Boot [RefPort DutPort]]]]:=
   EventReplayPlainAddressPaths.pmpaddr3_output choices phase _ _ E0 W0
    (proj1 Types) (proj1 (proj2 Types)) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types))))))))) DW LW RW No.
 have Good:=CSRPortAddrLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortAddrLocal.good (view_root v) in Good.
 have [Ops [A0 [A1 [A2 A3]]]]:=Good.
 have [IX IY]:=CSRPortAddrIntent.pmpaddr3_projection x Ops A0.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortAddrBindings.pmpaddr3_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortAddrBindings.pmpaddr3_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortAddrBindings.pmpaddr3_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76671%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 11999%num 11998%num _ _ Boot RefPort).
 change (Store.acc 76550%num (C.next_registers (view_state v))=norm (Store.acc 76549%num x)) in NextL.
 have Read:Store.acc 10463%num x=report Addr3 x (spec Addr3 past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76549%num (C.next_registers (view_state v))=execute Addr3 x (core Addr3 past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /CSRPortWrites.CSRPortWrites.issue.
   rewrite /CSRPortWrites.CSRPortWrites.reset /CSRPortWindow.CSRPortWindow.reset. rewrite /choose. by case:(active x 76042%num);case:(active x 79132%num).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11449%num (C.next_registers (view_state v))=retire Addr3 x (spec Addr3 past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
Lemma pmpaddr2_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76551%num x=Store.acc 76551%num (C.next_registers old) /\
 Store.acc 76552%num x=Store.acc 76552%num (C.next_registers old) /\
 Store.acc 11451%num x=Store.acc 11451%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (view_Address v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76551%num ltac:(do 2 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr2_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76552%num ltac:(do 3 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr2_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11451%num ltac:(do 9 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr2_spec_binding Curr)).
Qed.
Lemma pmpaddr2_step old past :
 C.state_at [::] prev=Some old -> held Addr2 past old ->
 held Addr2 (x::past) (view_state v) /\ ports Addr2 (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=pmpaddr2_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76551%num x=norm (Store.acc 76551%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76552%num x=norm (Store.acc 76552%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11451%num x=norm (Store.acc 11451%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 [E2 E3]]]]]:=view_Address v Eval.
 have [Types Ws]:=CSRPortAddrSilentHistory.widths_cat te CSRPortAddrWriteCertificate.reg_widths _ W.
 have [W0 Next]:=CSRPortAddrSilentHistory.widths_cat te CSRPortAddrWriteCones.pmpaddr3_widths _ Ws.
 have [W1 Tail]:=CSRPortAddrSilentHistory.widths_cat te CSRPortAddrWriteCones.pmpaddr2_widths _ Next.
 have [W2 W3]:=CSRPortAddrSilentHistory.widths_cat te CSRPortAddrWriteCones.pmpaddr1_widths _ Tail.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Boot [RefPort DutPort]]]]:=
   EventReplayPlainAddressPaths.pmpaddr2_output choices phase _ _ E1 W1
    (proj1 (proj2 (proj2 Types))) (proj1 (proj2 (proj2 (proj2 Types)))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))))))) DW LW RW No.
 have Good:=CSRPortAddrLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortAddrLocal.good (view_root v) in Good.
 have [Ops [A0 [A1 [A2 A3]]]]:=Good.
 have [IX IY]:=CSRPortAddrIntent.pmpaddr2_projection x Ops A1.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortAddrBindings.pmpaddr2_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortAddrBindings.pmpaddr2_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortAddrBindings.pmpaddr2_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76672%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 12001%num 12000%num _ _ Boot RefPort).
 change (Store.acc 76552%num (C.next_registers (view_state v))=norm (Store.acc 76551%num x)) in NextL.
 have Read:Store.acc 10466%num x=report Addr2 x (spec Addr2 past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76551%num (C.next_registers (view_state v))=execute Addr2 x (core Addr2 past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /CSRPortWrites.CSRPortWrites.issue.
   rewrite /CSRPortWrites.CSRPortWrites.reset /CSRPortWindow.CSRPortWindow.reset. rewrite /choose. by case:(active x 76042%num);case:(active x 79063%num).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11451%num (C.next_registers (view_state v))=retire Addr2 x (spec Addr2 past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
Lemma pmpaddr1_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76553%num x=Store.acc 76553%num (C.next_registers old) /\
 Store.acc 76554%num x=Store.acc 76554%num (C.next_registers old) /\
 Store.acc 11453%num x=Store.acc 11453%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (view_Address v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76553%num ltac:(do 4 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr1_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76554%num ltac:(do 5 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr1_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11453%num ltac:(do 10 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr1_spec_binding Curr)).
Qed.
Lemma pmpaddr1_step old past :
 C.state_at [::] prev=Some old -> held Addr1 past old ->
 held Addr1 (x::past) (view_state v) /\ ports Addr1 (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=pmpaddr1_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76553%num x=norm (Store.acc 76553%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76554%num x=norm (Store.acc 76554%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11453%num x=norm (Store.acc 11453%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 [E2 E3]]]]]:=view_Address v Eval.
 have [Types Ws]:=CSRPortAddrSilentHistory.widths_cat te CSRPortAddrWriteCertificate.reg_widths _ W.
 have [W0 Next]:=CSRPortAddrSilentHistory.widths_cat te CSRPortAddrWriteCones.pmpaddr3_widths _ Ws.
 have [W1 Tail]:=CSRPortAddrSilentHistory.widths_cat te CSRPortAddrWriteCones.pmpaddr2_widths _ Next.
 have [W2 W3]:=CSRPortAddrSilentHistory.widths_cat te CSRPortAddrWriteCones.pmpaddr1_widths _ Tail.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Boot [RefPort DutPort]]]]:=
   EventReplayPlainAddressPaths.pmpaddr1_output choices phase _ _ E2 W2
    (proj1 (proj2 (proj2 (proj2 (proj2 Types))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types))))))))))) DW LW RW No.
 have Good:=CSRPortAddrLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortAddrLocal.good (view_root v) in Good.
 have [Ops [A0 [A1 [A2 A3]]]]:=Good.
 have [IX IY]:=CSRPortAddrIntent.pmpaddr1_projection x Ops A2.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortAddrBindings.pmpaddr1_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortAddrBindings.pmpaddr1_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortAddrBindings.pmpaddr1_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76673%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 12003%num 12002%num _ _ Boot RefPort).
 change (Store.acc 76554%num (C.next_registers (view_state v))=norm (Store.acc 76553%num x)) in NextL.
 have Read:Store.acc 10469%num x=report Addr1 x (spec Addr1 past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76553%num (C.next_registers (view_state v))=execute Addr1 x (core Addr1 past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /CSRPortWrites.CSRPortWrites.issue.
   rewrite /CSRPortWrites.CSRPortWrites.reset /CSRPortWindow.CSRPortWindow.reset. rewrite /choose. by case:(active x 76042%num);case:(active x 79228%num).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11453%num (C.next_registers (view_state v))=retire Addr1 x (spec Addr1 past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
Lemma pmpaddr0_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76555%num x=Store.acc 76555%num (C.next_registers old) /\
 Store.acc 76556%num x=Store.acc 76556%num (C.next_registers old) /\
 Store.acc 11455%num x=Store.acc 11455%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (view_Address v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76555%num ltac:(do 6 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr0_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76556%num ltac:(do 7 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr0_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11455%num ltac:(do 11 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortAddrBindings.pmpaddr0_spec_binding Curr)).
Qed.
Lemma pmpaddr0_step old past :
 C.state_at [::] prev=Some old -> held Addr0 past old ->
 held Addr0 (x::past) (view_state v) /\ ports Addr0 (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=pmpaddr0_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76555%num x=norm (Store.acc 76555%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76556%num x=norm (Store.acc 76556%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11455%num x=norm (Store.acc 11455%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 [E2 E3]]]]]:=view_Address v Eval.
 have [Types Ws]:=CSRPortAddrSilentHistory.widths_cat te CSRPortAddrWriteCertificate.reg_widths _ W.
 have [W0 Next]:=CSRPortAddrSilentHistory.widths_cat te CSRPortAddrWriteCones.pmpaddr3_widths _ Ws.
 have [W1 Tail]:=CSRPortAddrSilentHistory.widths_cat te CSRPortAddrWriteCones.pmpaddr2_widths _ Next.
 have [W2 W3]:=CSRPortAddrSilentHistory.widths_cat te CSRPortAddrWriteCones.pmpaddr1_widths _ Tail.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Boot [RefPort DutPort]]]]:=
   EventReplayPlainAddressPaths.pmpaddr0_output choices phase _ _ E3 W3
    (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types))))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))))))))) DW LW RW No.
 have Good:=CSRPortAddrLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortAddrLocal.good (view_root v) in Good.
 have [Ops [A0 [A1 [A2 A3]]]]:=Good.
 have [IX IY]:=CSRPortAddrIntent.pmpaddr0_projection x Ops A3.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortAddrBindings.pmpaddr0_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortAddrBindings.pmpaddr0_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortAddrBindings.pmpaddr0_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76674%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 12005%num 12004%num _ _ Boot RefPort).
 change (Store.acc 76556%num (C.next_registers (view_state v))=norm (Store.acc 76555%num x)) in NextL.
 have Read:Store.acc 10472%num x=report Addr0 x (spec Addr0 past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76555%num (C.next_registers (view_state v))=execute Addr0 x (core Addr0 past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /CSRPortWrites.CSRPortWrites.issue.
   rewrite /CSRPortWrites.CSRPortWrites.reset /CSRPortWindow.CSRPortWindow.reset. rewrite /choose. by case:(active x 76042%num);case:(active x 79090%num).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11455%num (C.next_registers (view_state v))=retire Addr0 x (spec Addr0 past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
End Edge.
Lemma view_Config {choices phase prev sample state}
 (v:edge_view choices phase prev sample state) :
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state ->
 CSRPortConfigWriteEvaluation.view choices phase (view_types v) (view_initial_store v) (lane_store v).
Proof.
 move=> Run.
 have Valid:=successful_eval_valid_sample choices phase 1 [::lo_module_0] 0%num [::]
   prev sample false state lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Run.
 exact (CSRPortConfigWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid (view_settle v)).
Qed.
Section Edge.
Context {choices phase prev sample state}
 (v:edge_view choices phase prev sample state)
 (Eval:R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false=Some state).
Local Notation x:=(lane_store v).
Local Notation te:=(view_types v).
Lemma pmpcfg3_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76557%num x=Store.acc 76557%num (C.next_registers old) /\
 Store.acc 76558%num x=Store.acc 76558%num (C.next_registers old) /\
 Store.acc 11481%num x=Store.acc 11481%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (view_Config v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76557%num ltac:(do 0 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortConfigBindings.pmpcfg3_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76558%num ltac:(do 1 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortConfigBindings.pmpcfg3_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11481%num ltac:(do 8 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortConfigBindings.pmpcfg3_spec_binding Curr)).
Qed.
Lemma pmpcfg3_step old past :
 C.state_at [::] prev=Some old -> held Config3 past old ->
 held Config3 (x::past) (view_state v) /\ ports Config3 (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=pmpcfg3_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76557%num x=norm (Store.acc 76557%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76558%num x=norm (Store.acc 76558%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11481%num x=norm (Store.acc 11481%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 [E2 E3]]]]]:=view_Config v Eval.
 have [Types Ws]:=CSRPortConfigSilentHistory.widths_cat te CSRPortConfigWriteCertificate.reg_widths _ W.
 have [W0 Next]:=CSRPortConfigSilentHistory.widths_cat te CSRPortConfigWriteCones.pmpcfg3_widths _ Ws.
 have [W1 Tail]:=CSRPortConfigSilentHistory.widths_cat te CSRPortConfigWriteCones.pmpcfg2_widths _ Next.
 have [W2 W3]:=CSRPortConfigSilentHistory.widths_cat te CSRPortConfigWriteCones.stvec_widths _ Tail.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Boot [RefPort DutPort]]]]:=
   EventReplayPlainConfigPaths.pmpcfg3_output choices phase _ _ E0 W0
    (proj1 Types) (proj1 (proj2 Types)) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types))))))))) DW LW RW No.
 have Good:=CSRPortConfigLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortConfigLocal.good (view_root v) in Good.
 have [Ops [A0 [A1 [A2 A3]]]]:=Good.
 have [IX IY]:=CSRPortConfigIntent.pmpcfg3_projection x Ops A0.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortConfigBindings.pmpcfg3_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortConfigBindings.pmpcfg3_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortConfigBindings.pmpcfg3_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76675%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 12031%num 12030%num _ _ Boot RefPort).
 change (Store.acc 76558%num (C.next_registers (view_state v))=norm (Store.acc 76557%num x)) in NextL.
 have Read:Store.acc 10475%num x=report Config3 x (spec Config3 past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76557%num (C.next_registers (view_state v))=execute Config3 x (core Config3 past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /CSRPortWrites.CSRPortWrites.issue.
   rewrite /CSRPortWrites.CSRPortWrites.reset /CSRPortWindow.CSRPortWindow.reset. rewrite /choose. by case:(active x 76042%num);case:(active x 79076%num).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11481%num (C.next_registers (view_state v))=retire Config3 x (spec Config3 past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
Lemma pmpcfg2_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76559%num x=Store.acc 76559%num (C.next_registers old) /\
 Store.acc 76560%num x=Store.acc 76560%num (C.next_registers old) /\
 Store.acc 11483%num x=Store.acc 11483%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (view_Config v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76559%num ltac:(do 2 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortConfigBindings.pmpcfg2_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76560%num ltac:(do 3 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortConfigBindings.pmpcfg2_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11483%num ltac:(do 9 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortConfigBindings.pmpcfg2_spec_binding Curr)).
Qed.
Lemma pmpcfg2_step old past :
 C.state_at [::] prev=Some old -> held Config2 past old ->
 held Config2 (x::past) (view_state v) /\ ports Config2 (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=pmpcfg2_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76559%num x=norm (Store.acc 76559%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76560%num x=norm (Store.acc 76560%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11483%num x=norm (Store.acc 11483%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 [E2 E3]]]]]:=view_Config v Eval.
 have [Types Ws]:=CSRPortConfigSilentHistory.widths_cat te CSRPortConfigWriteCertificate.reg_widths _ W.
 have [W0 Next]:=CSRPortConfigSilentHistory.widths_cat te CSRPortConfigWriteCones.pmpcfg3_widths _ Ws.
 have [W1 Tail]:=CSRPortConfigSilentHistory.widths_cat te CSRPortConfigWriteCones.pmpcfg2_widths _ Next.
 have [W2 W3]:=CSRPortConfigSilentHistory.widths_cat te CSRPortConfigWriteCones.stvec_widths _ Tail.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Boot [RefPort DutPort]]]]:=
   EventReplayPlainConfigPaths.pmpcfg2_output choices phase _ _ E1 W1
    (proj1 (proj2 (proj2 Types))) (proj1 (proj2 (proj2 (proj2 Types)))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))))))) DW LW RW No.
 have Good:=CSRPortConfigLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortConfigLocal.good (view_root v) in Good.
 have [Ops [A0 [A1 [A2 A3]]]]:=Good.
 have [IX IY]:=CSRPortConfigIntent.pmpcfg2_projection x Ops A1.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortConfigBindings.pmpcfg2_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortConfigBindings.pmpcfg2_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortConfigBindings.pmpcfg2_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76676%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 12033%num 12032%num _ _ Boot RefPort).
 change (Store.acc 76560%num (C.next_registers (view_state v))=norm (Store.acc 76559%num x)) in NextL.
 have Read:Store.acc 10478%num x=report Config2 x (spec Config2 past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76559%num (C.next_registers (view_state v))=execute Config2 x (core Config2 past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /CSRPortWrites.CSRPortWrites.issue.
   rewrite /CSRPortWrites.CSRPortWrites.reset /CSRPortWindow.CSRPortWindow.reset. rewrite /choose. by case:(active x 76042%num);case:(active x 79221%num).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11483%num (C.next_registers (view_state v))=retire Config2 x (spec Config2 past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
Lemma stvec_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76573%num x=Store.acc 76573%num (C.next_registers old) /\
 Store.acc 76574%num x=Store.acc 76574%num (C.next_registers old) /\
 Store.acc 11085%num x=Store.acc 11085%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (view_Config v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76573%num ltac:(do 4 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortConfigBindings.stvec_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76574%num ltac:(do 5 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortConfigBindings.stvec_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11085%num ltac:(do 10 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortConfigBindings.stvec_spec_binding Curr)).
Qed.
Lemma stvec_step old past :
 C.state_at [::] prev=Some old -> held STVec past old ->
 held STVec (x::past) (view_state v) /\ ports STVec (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=stvec_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76573%num x=norm (Store.acc 76573%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76574%num x=norm (Store.acc 76574%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11085%num x=norm (Store.acc 11085%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 [E2 E3]]]]]:=view_Config v Eval.
 have [Types Ws]:=CSRPortConfigSilentHistory.widths_cat te CSRPortConfigWriteCertificate.reg_widths _ W.
 have [W0 Next]:=CSRPortConfigSilentHistory.widths_cat te CSRPortConfigWriteCones.pmpcfg3_widths _ Ws.
 have [W1 Tail]:=CSRPortConfigSilentHistory.widths_cat te CSRPortConfigWriteCones.pmpcfg2_widths _ Next.
 have [W2 W3]:=CSRPortConfigSilentHistory.widths_cat te CSRPortConfigWriteCones.stvec_widths _ Tail.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Boot [RefPort DutPort]]]]:=
   EventReplayPlainConfigPaths.stvec_output choices phase _ _ E2 W2
    (proj1 (proj2 (proj2 (proj2 (proj2 Types))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types))))))))))) DW LW RW No.
 have Good:=CSRPortConfigLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortConfigLocal.good (view_root v) in Good.
 have [Ops [A0 [A1 [A2 A3]]]]:=Good.
 have [IX IY]:=CSRPortConfigIntent.stvec_projection x Ops A2.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortConfigBindings.stvec_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortConfigBindings.stvec_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortConfigBindings.stvec_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76670%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 11635%num 11634%num _ _ Boot RefPort).
 change (Store.acc 76574%num (C.next_registers (view_state v))=norm (Store.acc 76573%num x)) in NextL.
 have Read:Store.acc 10508%num x=report STVec x (spec STVec past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76573%num (C.next_registers (view_state v))=execute STVec x (core STVec past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /CSRPortWrites.CSRPortWrites.issue.
   rewrite /CSRPortWrites.CSRPortWrites.reset /CSRPortWindow.CSRPortWindow.reset. rewrite /choose. by case:(active x 76042%num);case:(active x 79201%num).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11085%num (C.next_registers (view_state v))=retire STVec x (spec STVec past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
Lemma scounteren_carry old:
 C.state_at [::] prev=Some old ->
 Store.acc 76577%num x=Store.acc 76577%num (C.next_registers old) /\
 Store.acc 76578%num x=Store.acc 76578%num (C.next_registers old) /\
 Store.acc 11083%num x=Store.acc 11083%num (C.next_registers old).
Proof.
 move=> Root. have Frame:=proj1 (view_Config v Eval).
 have Curr:=view_initialize v. rewrite Root in Curr.
 split.
 - exact (Logic.eq_trans (Frame 76577%num ltac:(do 6 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortConfigBindings.scounteren_dut_binding Curr)).
 split.
 - exact (Logic.eq_trans (Frame 76578%num ltac:(do 7 right;by left))
     (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortConfigBindings.scounteren_delay_binding Curr)).
 exact (Logic.eq_trans (Frame 11083%num ltac:(do 11 right;by left))
    (initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CSRPortConfigBindings.scounteren_spec_binding Curr)).
Qed.
Lemma scounteren_step old past :
 C.state_at [::] prev=Some old -> held SCounterEn past old ->
 held SCounterEn (x::past) (view_state v) /\ ports SCounterEn (x::past) x.
Proof.
 move=> Root [A [B H]].
 have [D [L R0]]:=scounteren_carry old Root.
 have D0:=Logic.eq_trans D A. have L0:=Logic.eq_trans L B. have R1:=Logic.eq_trans R0 H.
 have DW:Store.acc 76577%num x=norm (Store.acc 76577%num x) by rewrite D0; apply canon;apply core_size.
 have LW:Store.acc 76578%num x=norm (Store.acc 76578%num x) by rewrite L0; apply canon;apply core_size.
 have RW:Store.acc 11083%num x=norm (Store.acc 11083%num x) by rewrite R1; apply canon;apply spec_size.
 have [_ [W [E0 [E1 [E2 E3]]]]]:=view_Config v Eval.
 have [Types Ws]:=CSRPortConfigSilentHistory.widths_cat te CSRPortConfigWriteCertificate.reg_widths _ W.
 have [W0 Next]:=CSRPortConfigSilentHistory.widths_cat te CSRPortConfigWriteCones.pmpcfg3_widths _ Ws.
 have [W1 Tail]:=CSRPortConfigSilentHistory.widths_cat te CSRPortConfigWriteCones.pmpcfg2_widths _ Next.
 have [W2 W3]:=CSRPortConfigSilentHistory.widths_cat te CSRPortConfigWriteCones.stvec_widths _ Tail.
 have No:active x 10430%num=false by rewrite /active /lane_store (CSRPortCursorBase.CSRPortCursorBase.no_sync (RFPortStorage.RFStorage.snapshot v)).
 have [Left [Right [Boot [RefPort DutPort]]]]:=
   EventReplayPlainConfigPaths.scounteren_output choices phase _ _ E3 W3
    (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types))))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Types)))))))))))) DW LW RW No.
 have Good:=CSRPortConfigLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortConfigLocal.good (view_root v) in Good.
 have [Ops [A0 [A1 [A2 A3]]]]:=Good.
 have [IX IY]:=CSRPortConfigIntent.scounteren_projection x Ops A3.
 have NextD:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortConfigBindings.scounteren_dut_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextR:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortConfigBindings.scounteren_spec_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have NextL:=CSRPortData.CSRPortData.drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _
    CSRPortConfigBindings.scounteren_delay_binding (view_drives v) (view_fits v) Logic.eq_refl.
 have Dut:=Logic.eq_trans NextD (zero_mux te x 76664%num _ DutPort).
 have Ref:=Logic.eq_trans NextR (CSRPortWindow.CSRPortWindow.mux te x 10444%num 11633%num 11632%num _ _ Boot RefPort).
 change (Store.acc 76578%num (C.next_registers (view_state v))=norm (Store.acc 76577%num x)) in NextL.
 have Read:Store.acc 10514%num x=report SCounterEn x (spec SCounterEn past).
 { rewrite Right R1 /report /run_op /reported. cbn beta iota. rewrite IY. reflexivity. }
 split;last exact (conj (Logic.eq_trans Left L0) Read).
 split.
 - change (Store.acc 76577%num (C.next_registers (view_state v))=execute SCounterEn x (core SCounterEn past)).
   rewrite Dut D0 /execute /run_op /issued. cbn beta iota. rewrite IX /CSRPortWrites.CSRPortWrites.issue.
   rewrite /CSRPortWrites.CSRPortWrites.reset /CSRPortWindow.CSRPortWindow.reset. rewrite /choose. by case:(active x 76042%num);case:(active x 79028%num).
 split.
 - exact (Logic.eq_trans NextL (Logic.eq_trans (Logic.eq_sym DW) D0)).
 change (Store.acc 11083%num (C.next_registers (view_state v))=retire SCounterEn x (spec SCounterEn past)).
 rewrite Ref R1 /retire /report /run_op /reported. cbn beta iota. rewrite IY.
 by case:(active x 10444%num).
Qed.
End Edge.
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
   - exact (proj2 (CSRPortStep.CSRPortStep.mscratch_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
   - exact (proj2 (CSRPortStep.CSRPortStep.sscratch_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
   - exact (proj2 (CSRPortStep.CSRPortStep.pmpcfg0_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
   - exact (proj2 (CSRPortStep.CSRPortStep.pmpcfg1_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
   - exact (proj2 (CSRPortAddrStep.pmpaddr3_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
   - exact (proj2 (CSRPortAddrStep.pmpaddr2_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
   - exact (proj2 (CSRPortAddrStep.pmpaddr1_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
   - exact (proj2 (CSRPortAddrStep.pmpaddr0_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
   - exact (proj2 (CSRPortConfigStep.pmpcfg3_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
   - exact (proj2 (CSRPortConfigStep.pmpcfg2_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
   - exact (proj2 (CSRPortConfigStep.stvec_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
   - exact (proj2 (CSRPortConfigStep.scounteren_initialize choices F.Initial None _ _ _ _ _ Logic.I Open)).
 move:IH=>[old [Before [Hold _]]].
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 exists (view_state v). split;first exact (view_root v).
 have Step:held b (lane_store v::prior) (view_state v) /\ ports b (lane_store v::prior) (lane_store v).
 { case:b Hold.
   - exact (mscratch_step v Eval old prior Before).
   - exact (sscratch_step v Eval old prior Before).
   - exact (pmpcfg0_step v Eval old prior Before).
   - exact (pmpcfg1_step v Eval old prior Before).
   - exact (pmpaddr3_step v Eval old prior Before).
   - exact (pmpaddr2_step v Eval old prior Before).
   - exact (pmpaddr1_step v Eval old prior Before).
   - exact (pmpaddr0_step v Eval old prior Before).
   - exact (pmpcfg3_step v Eval old prior Before).
   - exact (pmpcfg2_step v Eval old prior Before).
   - exact (stvec_step v Eval old prior Before).
   - exact (scounteren_step v Eval old prior Before).
 }
 exact (conj (proj1 Step) (fun _ => proj2 Step)).
Qed.
Definition line b:=match b with
 |MScratch=>CSR_mscratch
 |SScratch=>CSR_sscratch
 |Config0=>CSR_pmpcfg0
 |Config1=>CSR_pmpcfg1
 |Addr3=>CSR_pmpaddr3
 |Addr2=>CSR_pmpaddr2
 |Addr1=>CSR_pmpaddr1
 |Addr0=>CSR_pmpaddr0
 |Config3=>CSR_pmpcfg3
 |Config2=>CSR_pmpcfg2
 |STVec=>CSR_stvec
 |SCounterEn=>CSR_scounteren end.
Lemma observed b: List.In (line b) rows.
Proof. case:b;[do 32 right|do 14 right|do 12 right|do 11 right|do 5 right|do 6 right|do 7 right|do 8 right|do 9 right|do 10 right|do 20 right|do 22 right];by left. Qed.
Lemma selectors b:enable (line b)=CSRPortResetFacts.CSRPortResetFacts.common_enable (match b with
 |MScratch=>10013%num
 |SScratch=>9977%num
 |Config0=>9973%num
 |Config1=>9971%num
 |Addr3=>9958%num
 |Addr2=>9961%num
 |Addr1=>9963%num
 |Addr0=>9965%num
 |Config3=>9967%num
 |Config2=>9969%num
 |STVec=>9989%num
 |SCounterEn=>9993%num end) /\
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


End EventReplayPlainHistory.
Module EventReplayPlainISA.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortWindow.CSRPortWindow CSRPortData.CSRPortData CSRPortPlainRead.CSRPortPlainRead
 CSRPortDecode.CSRPortDecode CSRPortALU.CSRPortALU CSRPortOpcode.CSRPortOpcode EventReplayPlainHistory.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation old_d:=CSRPortPlainRead.CSRPortPlainRead.register.
Local Notation old_r:=CSRPortAnchors.CSRPortAnchors.spec.
Local Notation strobe:=CSRPortIRQRoute.CSRPortIRQRoute.strobe.
Local Notation valid_code:=CSRPortWritePolicy.CSRPortWritePolicy.code.
Local Notation update:=EventReplayCauseSoftware.update.
Local Notation rv64:=FixedCSRXLen.FixedCSRXLen.rv64.
Local Notation hit:=CSRPortWritePolicy.CSRPortWritePolicy.hit.
Local Notation permit:=CSRPortWritePolicy.CSRPortWritePolicy.permit.
Definition address b:=from_nat 12 (number b).
Definition span b:=match b with SScratch|STVec|SCounterEn=>9|_=>10 end.
Lemma checked b:valid_code (span b) (number b).
Proof. destruct b;repeat split;reflexivity. Qed.
Lemma address_from {choices phase states st te} (snap:S.snapshot choices phase states st te) u width:
 let x:=C.current_values st in
 valid_code width (number u) ->strobe x width (number u)=true ->Store.acc 78898%num x=address u.
Proof.
 move=> x Code.
 have [Port _]:=CSRPortThreeView.CSRPortThreeView.ports snap.
 have Len:size (Store.acc 78898%num x)= 12 by rewrite /x Port /CSRPortThreeView.CSRPortThreeView.adr fit_uint_low size_low.
 have En:=proj1 (CSRPortIssueEnable.CSRPortIssueEnable.strobes snap).
 have DW (s:Store.t) (w:bits):size (CSRPortIssueEnable.CSRPortIssueEnable.decoded_write s w)= 1.
 { unfold CSRPortIssueEnable.CSRPortIssueEnable.decoded_write. apply CSRPortPlainMatch.CSRPortPlainMatch.band_width. }
 have Width:size (Store.acc 79019%num x)= 1 by rewrite /x En DW.
 rewrite /CSRPortIRQRoute.CSRPortIRQRoute.strobe (CSRPortWritePolicy.CSRPortWritePolicy.address _ _ _ Code Len).
 have L:size (run_binop (Bcomp Beq) 12 12 (Store.acc 78898%num x) (literal 12 (from_nat 12 (number u))))= 1.
 { by rewrite /run_binop fit_uint_low size_low. }
 rewrite (CSRPortWritePolicy.CSRPortWritePolicy.band _ _ Width L).
 move=> /andP[_ Hit]. have Eq:=EventReplayCauseDUT.decoded _ (number u) Len Hit.
 exact Eq.
Qed.
Definition rmw sup (s : Store.t) :=
 let func := Store.acc (76037%num) s in
 let src := Store.acc (76039%num) s in
 let old := read s (old_d sup) in
 let imm := expand (immediate (Store.acc (76035%num) s)) in
 Slots
  (enabled (testL 7 1 (from_nat 1 1) func) (Replace src))
  (enabled (testL 7 2 (from_nat 2 2) func) (SetBits old src))
  (enabled (testL 7 2 (from_nat 2 3) func) (ClearBits old src))
  (enabled (testL 7 3 (from_nat 3 5) func) (Replace imm))
  (enabled (testL 7 3 (from_nat 3 6) func) (SetBits old imm))
  (enabled (testL 7 3 (from_nat 3 7) func) (ClearBits old imm)).

Definition writing b x:=strobe x (span b) (number b).
Definition next_d b x:=if reset x then Some (zeros 64) else
 if writing b x then Some (data (rmw b x)) else None.
Lemma classify b x:issued b x=if reset x then None else if writing b x then Some (ex_request x) else None.
Proof. destruct b;reflexivity. Qed.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma operand b:writing b s=true ->ex_request s=rmw b s.
Proof.
 move=> On. have A:=address_from snap b _ (checked b) On.
 by rewrite /ex_request /rmw (CSRPortPlainRead.CSRPortPlainRead.old snap b A).
Qed.
Lemma core_step b prior:norm (resolve (next_d b s) prior)=execute b s prior.
Proof.
 rewrite /next_d /execute /run_op classify. case:(reset s);first reflexivity.
 case G:(writing b s);last reflexivity.
 rewrite (operand b G). reflexivity.
Qed.
Lemma decoded_op b f:writing b s=true ->Store.acc 76037%num s=from_nat 7 (f3 f)->
 data (rmw b s)=update f (read s (old_d b)) (Store.acc 76039%num s)
 (expand (immediate (Store.acc 76035%num s))).
Proof.
 move=> _ F0. rewrite -EventReplayCauseSoftware.arithmetic /rmw F0.
 destruct f;reflexivity.
Qed.
Definition selected_r b y f:=update f (read y (old_r b)) (Store.acc 30773%num y) (expand (Store.acc 26367%num y)).
Theorem compute_r sup f:FixedCSRXLen.FixedCSRXLen.rv64 s ->Store.acc 19671%num s=address sup ->
 data (drive f s) = selected_r sup s f.
Proof.
 move=> Mode A. rewrite /selected_r -EventReplayCauseSoftware.arithmetic.
 have Use k:=CSRPortReadSources.CSRPortReadSources.ref_value snap k sup Mode A.
 destruct f;try reflexivity.
 - have O:=Use FixedCSRReadPorts.FixedCSRReadPorts.SourceRS. cbn [FixedCSRReadPorts.FixedCSRReadPorts.result] in O. rewrite -O. reflexivity.
 - have O:=Use FixedCSRReadPorts.FixedCSRReadPorts.SourceRC. cbn [FixedCSRReadPorts.FixedCSRReadPorts.result] in O. rewrite -O. reflexivity.
 - have O:=Use FixedCSRReadPorts.FixedCSRReadPorts.SourceRSI. cbn [FixedCSRReadPorts.FixedCSRReadPorts.result] in O. rewrite -O. reflexivity.
 have O:=Use FixedCSRReadPorts.FixedCSRReadPorts.SourceRCI. cbn [FixedCSRReadPorts.FixedCSRReadPorts.result] in O. rewrite -O. reflexivity.
Qed.
End Current.
Local Notation branch:=CSRPortIntent.CSRPortIntent.branch.
Definition branch_for b:=match b with
 |MScratch=>CSRPortIntent.CSRPortIntent.branch
 |SScratch=>CSRPortIntent.CSRPortIntent.branch
 |Config0=>CSRPortIntent.CSRPortIntent.branch
 |Config1=>CSRPortIntent.CSRPortIntent.branch
 |Addr3=>CSRPortAddrIntent.branch
 |Addr2=>CSRPortAddrIntent.branch
 |Addr1=>CSRPortAddrIntent.branch
 |Addr0=>CSRPortAddrIntent.branch
 |Config3=>CSRPortConfigIntent.branch
 |Config2=>CSRPortConfigIntent.branch
 |STVec=>CSRPortConfigIntent.branch
 |SCounterEn=>CSRPortConfigIntent.branch end.
Lemma common b:branch_for b=branch.
Proof. destruct b;reflexivity. Qed.
Lemma as_template b y:reported b y=CSRPortPlainOmit.CSRPortPlainOmit.template (branch_for b) y (number b).
Proof. destruct b;reflexivity. Qed.
Definition group_on f y:=group f (opcode (Store.acc 19145%num y)).
Definition pick sup y f:=group_on f y && permit f y && hit y sup.
Definition route sup y f prev:=
 let d:=branch (hit y sup) (Some (drive f y)) prev in
 let accepted:=match f with
 | RW=>(branch (active y 30666%num) (branch (active y 30706%num) d prev) prev)
 | RS=>(branch (active y 28500%num) (branch (active y 28538%num) (branch (active y 28545%num) d prev) prev) prev)
 | RC=>(branch (active y 26329%num) (branch (active y 26368%num) (branch (active y 26375%num) d prev) prev) prev)
 | RWI=>(branch (active y 24129%num) (branch (active y 24168%num) d prev) prev)
 | RSI=>(branch (active y 21965%num) (branch (active y 22003%num) (branch (active y 22008%num) d prev) prev) prev)
 | RCI=>(branch (active y 19631%num) (branch (active y 19670%num) (branch (active y 19676%num) d prev) prev) prev)
 end in branch (group_on f y) accepted prev.
Definition raw sup y:= 
 let qRW:=route sup y RW None in
 let qRS:=route sup y RS qRW in
 let qRC:=route sup y RC qRS in
 let qRWI:=route sup y RWI qRC in
 let qRSI:=route sup y RSI qRWI in
 let qRCI:=route sup y RCI qRSI in
qRCI.
Lemma shape b y:reported b y=if active y 11610%num then raw (number b) y else None.
Proof.
 rewrite as_template common. generalize (number b). move=> n.
 reflexivity.
Qed.
Lemma two (g a b h:bool) (d p:option CSRPortALU.CSRPortALU.request):
 branch g (branch a (branch b (branch h d p) p) p) p=
 if g && (a && b) && h then d else p.
Proof. by destruct g,a,b,h. Qed.
Lemma three (g a b c h:bool) (d p:option CSRPortALU.CSRPortALU.request):
 branch g (branch a (branch b (branch c (branch h d p) p) p) p) p=
 if g && (a && b && c) && h then d else p.
Proof. by destruct g,a,b,c,h. Qed.
Lemma chooses sup y f prev:route sup y f prev=
 if pick sup y f then Some (drive f y) else prev.
Proof.
 unfold route,pick. destruct f;cbn [CSRPortWritePolicy.CSRPortWritePolicy.permit];
 [apply two|apply three|apply three|apply two|apply three|apply three].
Qed.
Definition choose_value sup y f (old:option bits):=
 if pick (number sup) y f then Some (selected_r sup y f) else old.
Definition value sup y:=
 let qRW:=choose_value sup y RW None in
 let qRS:=choose_value sup y RS qRW in
 let qRC:=choose_value sup y RC qRS in
 let qRWI:=choose_value sup y RWI qRC in
 let qRSI:=choose_value sup y RSI qRWI in
 let qRCI:=choose_value sup y RCI qRSI in
qRCI.
Section Current.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation y:=(C.current_values state).
Lemma step sup f old:rv64 y ->
 option_map data (route (number sup) y f old)=choose_value sup y f (option_map data old).
Proof.
 move=> Mode. rewrite chooses /choose_value.
 case G:(pick (number sup) y f);last reflexivity.
 have /andP[_ H]:=G.
 have A:=CSRPortPlainAccess.CSRPortPlainAccess.selected_address y (number sup)
   (proj2 (FixedCSRGuards.FixedCSRGuards.address snap)) H.
 have Eq:Store.acc 19671%num y=address sup:=A.
 exact (f_equal (@Some bits) (compute_r snap sup f Mode Eq)).
Qed.
Theorem ordinary sup:rv64 y->option_map data (raw (number sup) y)=value sup y.
Proof.
 move=> Mode. rewrite /raw /value.
 rewrite (step sup RCI _ Mode).
 rewrite (step sup RSI _ Mode).
 rewrite (step sup RWI _ Mode).
 rewrite (step sup RC _ Mode).
 rewrite (step sup RS _ Mode).
 rewrite (step sup RW _ Mode).
 reflexivity.
Qed.
End Current.
Definition next_r b y:=if active y 11610%num then value b y else None.
Lemma selected {choices phase states state te} (snap:S.snapshot choices phase states state te) b:
 let y:=C.current_values state in (active y 11610%num=true->rv64 y)->
 option_map data (reported b y)=next_r b y.
Proof.
 move=> y Warm. rewrite shape /next_r.
 case L:(active y 11610%num);last reflexivity.
 exact (ordinary snap b (Warm L)).
Qed.
Fixpoint processor b (stores:seq Store.t):bits:=
 if stores is x::past then norm (resolve (next_d b x) (processor b past)) else zeros 64.
Fixpoint reference b (clock:bool) (stores:seq Store.t):bits:=
 if stores is y::past then
 if clock && active y 10444%num then zeros 64 else
 norm (resolve (next_r b y) (reference b true past))
 else zeros 64.
Definition boundary b stores:=processor b (behead (behead stores))=reference b false stores.
Lemma delivery b (clock:bool) y past:
 (if clock then spec b (y::past) else visible b (y::past))=
 (if clock && active y 10444%num then zeros 64 else
 norm (resolve (option_map data (reported b y)) (spec b past))).
Proof. destruct clock;reflexivity. Qed.
Lemma left b choices initial stores:forall xs states,RFObservation.logged choices initial xs states stores ->
 processor b stores=core b stores.
Proof.
 induction stores as [|x past IH];first by intros;reflexivity.
 move=> xs states Log.
 have [p [prev [i [v [Old [X [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst x. have Snap:=RFStorage.snapshot v.
 cbn [processor core]. rewrite (IH _ _ Old).
 exact (core_step Snap b _).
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
 cbn [reference]. rewrite delivery. rewrite -(selected Snap b Warm) (IH _ _ _ true Old Cut).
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

Theorem iff38 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_49_38 choices (R.observation_phase inputs) (C.final_state result)
  <->rule MScratch choices inputs result).
Proof. exact (full MScratch choices inputs result). Qed.
Theorem iff20 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_67_20 choices (R.observation_phase inputs) (C.final_state result)
  <->rule SScratch choices inputs result).
Proof. exact (full SScratch choices inputs result). Qed.
Theorem iff18 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_69_18 choices (R.observation_phase inputs) (C.final_state result)
  <->rule Config0 choices inputs result).
Proof. exact (full Config0 choices inputs result). Qed.
Theorem iff17 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_70_17 choices (R.observation_phase inputs) (C.final_state result)
  <->rule Config1 choices inputs result).
Proof. exact (full Config1 choices inputs result). Qed.
Theorem iff11 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_76_11 choices (R.observation_phase inputs) (C.final_state result)
  <->rule Addr3 choices inputs result).
Proof. exact (full Addr3 choices inputs result). Qed.
Theorem iff12 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_75_12 choices (R.observation_phase inputs) (C.final_state result)
  <->rule Addr2 choices inputs result).
Proof. exact (full Addr2 choices inputs result). Qed.
Theorem iff13 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_74_13 choices (R.observation_phase inputs) (C.final_state result)
  <->rule Addr1 choices inputs result).
Proof. exact (full Addr1 choices inputs result). Qed.
Theorem iff14 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_73_14 choices (R.observation_phase inputs) (C.final_state result)
  <->rule Addr0 choices inputs result).
Proof. exact (full Addr0 choices inputs result). Qed.
Theorem iff15 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_72_15 choices (R.observation_phase inputs) (C.final_state result)
  <->rule Config3 choices inputs result).
Proof. exact (full Config3 choices inputs result). Qed.
Theorem iff16 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_71_16 choices (R.observation_phase inputs) (C.final_state result)
  <->rule Config2 choices inputs result).
Proof. exact (full Config2 choices inputs result). Qed.
Theorem iff26 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_61_26 choices (R.observation_phase inputs) (C.final_state result)
  <->rule STVec choices inputs result).
Proof. exact (full STVec choices inputs result). Qed.
Theorem iff28 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_59_28 choices (R.observation_phase inputs) (C.final_state result)
  <->rule SCounterEn choices inputs result).
Proof. exact (full SCounterEn choices inputs result). Qed.
Definition audit:=(@iff38,@iff20,@iff18,@iff17,@iff11,@iff12,@iff13,@iff14,@iff15,@iff16,@iff26,@iff28).
Print Assumptions audit.
End EventReplayPlainISA.
