From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CSRRegister MemoryReportFlagCone MemoryReportFlagStep.
Module MemoryReportFlagBoolean.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module S := MemoryReportFlagStep.MemoryReportFlagStep.
Import ActualFlatEdgeView ActualRegisterLane.
Lemma fit_bit word : exists b, C.fit (Fuint 1) word = [::b].
Proof.
 destruct word as [|b tail].
 - exists false. reflexivity.
 - exists b. unfold C.fit, zext. simpl. rewrite ?take0. reflexivity.
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Theorem next_boolean {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) read :
 exists b, Store.acc (S.reg read) (C.next_registers (view_state view)) = [::b].
Proof.
 have [_ [_ [_ [_ [Member [Before [After Tail]]]]]]] := S.binding read.
 have [word [Value Saved]] := lane_driver_value view (S.reg read) 1 (S.clock read)
  (take (S.declaration read) lo_module_0_stmts) (drop (S.declaration read).+1 lo_module_0_stmts)
  (take (S.drive read) lo_module_0_stmts) (drop (S.drive read).+1 lo_module_0_stmts)
  (S.body read) (S.declaration_split read) (S.drive_split read) Member Before After Tail.
 rewrite Saved. exact (fit_bit word).
Qed.
Print Assumptions next_boolean.
Lemma initialized read choices sample states :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] sample true = Some states ->
 exists st, C.state_at [::] states = Some st /\
 Store.acc (MemoryReportFlagStep.MemoryReportFlagStep.reg read) (C.current_values st) = [::false] /\
 Store.acc (MemoryReportFlagStep.MemoryReportFlagStep.reg read) (C.next_registers st) = [::false].
Proof.
 move=> Init. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := MemoryReportFlagStep.MemoryReportFlagStep.binding read.
 exact (TLBExecution.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1
 [::lo_module_0] 0%num [::] [::] sample states lo_module_0_ports lo_module_0_stmts
 (MemoryReportFlagStep.MemoryReportFlagStep.reg read) 1 (MemoryReportFlagStep.MemoryReportFlagStep.clock read) (take (MemoryReportFlagStep.MemoryReportFlagStep.declaration read) lo_module_0_stmts)
 (drop (MemoryReportFlagStep.MemoryReportFlagStep.declaration read).+1 lo_module_0_stmts) nutcore_top_lookup
 (MemoryReportFlagStep.MemoryReportFlagStep.declaration_split read) After (MemoryReportFlagStep.MemoryReportFlagStep.pending_frame read) Init).
Qed.
Theorem prefix_bit choices read init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall previous, ProtocolRun.execute choices start xs previous ->
 exists state b, C.state_at [::] previous = Some state /\
 Store.acc (S.reg read) (C.next_registers state) = [::b].
Proof.
 move=> Init. case: xs /lastP => [|prefix sample] previous Trace.
 - have [state [Root [_ Zero]]] := initialized read choices _ _ Init.
   change (Some start = Some previous) in Trace. injection Trace as Same. subst previous.
   exists state,false. exact (conj Root Zero).
 - have [before [_ Eval]] := ProtocolRun.split_last choices start prefix sample previous Trace.
   have [view _] := successful_edge_view _ _ _ _ _ Eval.
   have [b Word] := next_boolean view read.
   exists (view_state view),b. exact (conj (view_root view) Word).
Qed.
Theorem current_bit choices read init start xs :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 forall phase previous sample states (view:edge_view choices phase previous sample states),
 ProtocolRun.execute choices start xs previous ->
 exists b, Store.acc (S.reg read) (lane_store view) = [::b].
Proof.
 move=> Init phase previous sample states view Trace.
 have [old [b [Root Word]]] := prefix_bit choices read init start xs Init previous Trace.
 exists b. by rewrite (S.current_carry view read old Root) Word.
Qed.
Print Assumptions current_bit.
End MemoryReportFlagBoolean.
