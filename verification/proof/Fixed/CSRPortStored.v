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
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.

From NutFixed Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutFixed Require Import RegisterEdge CSRRegister CSRPortData CSRPortPhysical CSRPortTrapEdges CSRPortGuardEdges
 CSRPortIRQTrace CSRPortValueTrace CSRPortStatusTrace CSRPortIRQCones CSRPortValueCones CSRPortStatusCones.
Module CSRPortStored.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortPhysical.CSRPortPhysical.
Definition prior p := match p with | RSatp=>CSRPortIRQTrace.CSRPortIRQTrace.invariant | RMisa=>CSRPortIRQTrace.CSRPortIRQTrace.invariant | RSie=>CSRPortIRQTrace.CSRPortIRQTrace.invariant | RSip=>CSRPortIRQTrace.CSRPortIRQTrace.invariant | RSepc=>CSRPortTrapSilentHistory.invariant | RScause=>CSRPortTrapSilentHistory.invariant | RMcause=>CSRPortTrapSilentHistory.invariant | RMcounteren=>CSRPortTrapSilentHistory.invariant | RMepc=>CSRPortGuardSilentHistory.invariant | RMtvec=>CSRPortGuardSilentHistory.invariant | RMideleg=>CSRPortGuardSilentHistory.invariant | RMedeleg=>CSRPortGuardSilentHistory.invariant | RMstatus=>CSRPortStatusTrace.CSRPortStatusTrace.invariant | RStval=>CSRPortValueTrace.CSRPortValueTrace.invariant | RMtval=>CSRPortValueTrace.CSRPortValueTrace.invariant end.
Lemma declared p : exists d w e,
 CSRRegister.CSRRegister.binding lo_module_0_stmts (spec p) 64 10445%num d w e.
Proof.
 destruct p.
 - do 3 eexists. exact CSRPortIRQBindings.satp_spec_binding.
 - do 3 eexists. exact CSRPortIRQBindings.misa_spec_binding.
 - do 3 eexists. exact CSRPortIRQBindings.sie_spec_binding.
 - do 3 eexists. exact CSRPortIRQBindings.sip_spec_binding.
 - do 3 eexists. exact CSRPortTrapBindings.sepc_spec_binding.
 - do 3 eexists. exact CSRPortTrapBindings.scause_spec_binding.
 - do 3 eexists. exact CSRPortTrapBindings.mcause_spec_binding.
 - do 3 eexists. exact CSRPortTrapBindings.mcounteren_spec_binding.
 - do 3 eexists. exact CSRPortGuardBindings.mepc_spec_binding.
 - do 3 eexists. exact CSRPortGuardBindings.mtvec_spec_binding.
 - do 3 eexists. exact CSRPortGuardBindings.mideleg_spec_binding.
 - do 3 eexists. exact CSRPortGuardBindings.medeleg_spec_binding.
 - do 3 eexists. exact CSRPortStatusBindings.mstatus_spec_binding.
 - do 3 eexists. exact CSRPortValueBindings.stval_spec_binding.
 - do 3 eexists. exact CSRPortValueBindings.mtval_spec_binding.
Qed.
Lemma held p : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (spec p)) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. destruct p; vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma stored phase execution middle ex st p :
 C.state_at [::] execution=Some ex -> C.state_at [::] middle=Some st ->
 prior p phase (Some execution) middle ->
 CSRPortData.CSRPortData.active (C.current_values ex) 76042%num=false ->
 Store.acc (spec p) (C.next_registers st) =
 CSRPortData.CSRPortData.read (C.current_values ex) (register p).
Proof.
 move=> X M. destruct p.
 - move=> [a [Ra [A _]]] Warm. rewrite M in Ra. injection Ra as E. subst a.
   unfold CSRPortIRQTrace.CSRPortIRQTrace.relation,CSRPortIRQTrace.CSRPortIRQTrace.values in A. rewrite X in A.
   exact ((proj2 (proj2 (proj2 (proj2 (proj2 (proj1 A)))))) (C.current_values ex) Logic.eq_refl Warm).
 - move=> [a [Ra [A _]]] Warm. rewrite M in Ra. injection Ra as E. subst a.
   unfold CSRPortIRQTrace.CSRPortIRQTrace.relation,CSRPortIRQTrace.CSRPortIRQTrace.values in A. rewrite X in A.
   exact ((proj2 (proj2 (proj2 (proj2 (proj2 (proj1 (proj2 A))))))) (C.current_values ex) Logic.eq_refl Warm).
 - move=> [a [Ra [A _]]] Warm. rewrite M in Ra. injection Ra as E. subst a.
   unfold CSRPortIRQTrace.CSRPortIRQTrace.relation,CSRPortIRQTrace.CSRPortIRQTrace.values in A. rewrite X in A.
   exact ((proj2 (proj2 (proj2 (proj2 (proj2 (proj1 (proj2 (proj2 A)))))))) (C.current_values ex) Logic.eq_refl Warm).
 - move=> [a [Ra [A _]]] Warm. rewrite M in Ra. injection Ra as E. subst a.
   unfold CSRPortIRQTrace.CSRPortIRQTrace.relation,CSRPortIRQTrace.CSRPortIRQTrace.values in A. rewrite X in A.
   exact ((proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 A)))))))) (C.current_values ex) Logic.eq_refl Warm).
 - move=> [a [Ra [A _]]] Warm. rewrite M in Ra. injection Ra as E. subst a.
   unfold CSRPortTrapSilentHistory.relation,CSRPortTrapSilentHistory.values in A. rewrite X in A.
   exact ((proj2 (proj2 (proj1 A))) (C.current_values ex) Logic.eq_refl).
 - move=> [a [Ra [A _]]] Warm. rewrite M in Ra. injection Ra as E. subst a.
   unfold CSRPortTrapSilentHistory.relation,CSRPortTrapSilentHistory.values in A. rewrite X in A.
   exact ((proj2 (proj2 (proj1 (proj2 A)))) (C.current_values ex) Logic.eq_refl).
 - move=> [a [Ra [A _]]] Warm. rewrite M in Ra. injection Ra as E. subst a.
   unfold CSRPortTrapSilentHistory.relation,CSRPortTrapSilentHistory.values in A. rewrite X in A.
   exact ((proj2 (proj2 (proj1 (proj2 (proj2 A))))) (C.current_values ex) Logic.eq_refl).
 - move=> [a [Ra [A _]]] Warm. rewrite M in Ra. injection Ra as E. subst a.
   unfold CSRPortTrapSilentHistory.relation,CSRPortTrapSilentHistory.values in A. rewrite X in A.
   exact ((proj2 (proj2 (proj2 (proj2 (proj2 A))))) (C.current_values ex) Logic.eq_refl).
 - move=> [a [Ra [A _]]] Warm. rewrite M in Ra. injection Ra as E. subst a.
   unfold CSRPortGuardSilentHistory.relation,CSRPortGuardSilentHistory.values in A. rewrite X in A.
   exact ((proj2 (proj2 (proj1 A))) (C.current_values ex) Logic.eq_refl).
 - move=> [a [Ra [A _]]] Warm. rewrite M in Ra. injection Ra as E. subst a.
   unfold CSRPortGuardSilentHistory.relation,CSRPortGuardSilentHistory.values in A. rewrite X in A.
   exact ((proj2 (proj2 (proj1 (proj2 A)))) (C.current_values ex) Logic.eq_refl).
 - move=> [a [Ra [A _]]] Warm. rewrite M in Ra. injection Ra as E. subst a.
   unfold CSRPortGuardSilentHistory.relation,CSRPortGuardSilentHistory.values in A. rewrite X in A.
   exact ((proj2 (proj2 (proj1 (proj2 (proj2 A))))) (C.current_values ex) Logic.eq_refl).
 - move=> [a [Ra [A _]]] Warm. rewrite M in Ra. injection Ra as E. subst a.
   unfold CSRPortGuardSilentHistory.relation,CSRPortGuardSilentHistory.values in A. rewrite X in A.
   exact ((proj2 (proj2 (proj2 (proj2 (proj2 A))))) (C.current_values ex) Logic.eq_refl).
 - move=> [a [Ra [A _]]] Warm. rewrite M in Ra. injection Ra as E. subst a.
   unfold CSRPortStatusTrace.CSRPortStatusTrace.relation,CSRPortStatusTrace.CSRPortStatusTrace.values in A. rewrite X in A.
   exact ((proj2 (proj2 (proj2 (proj2 (proj2 (proj1 A)))))) (C.current_values ex) Logic.eq_refl Warm).
 - move=> [a [Ra [A _]]] Warm. rewrite M in Ra. injection Ra as E. subst a.
   unfold CSRPortValueTrace.CSRPortValueTrace.relation,CSRPortValueTrace.CSRPortValueTrace.values in A. rewrite X in A.
   exact ((proj2 (proj2 (proj2 (proj2 (proj2 (proj1 A)))))) (C.current_values ex) Logic.eq_refl Warm).
 - move=> [a [Ra [A _]]] Warm. rewrite M in Ra. injection Ra as E. subst a.
   unfold CSRPortValueTrace.CSRPortValueTrace.relation,CSRPortValueTrace.CSRPortValueTrace.values in A. rewrite X in A.
   exact ((proj2 (proj2 (proj2 (proj2 (proj2 (proj2 A)))))) (C.current_values ex) Logic.eq_refl Warm).
Qed.
Theorem linked {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) :
 forall r, prior r p1 (Some s0) s1 ->
 CSRPortData.CSRPortData.active (lane_store v) 76042%num=false ->
 R.eval_module choices p2 1 [::lo_module_0] (0%num) [::] s1 i2 false = Some s2 ->
 CSRPortData.CSRPortData.read (lane_store u) (spec r) =
 CSRPortData.CSRPortData.read (lane_store v) (register r).
Proof.
 move=> r Prior Warm Eval.
 have [actual [Root [start [initial [env [Init [Frame _]]]]]]] :=
   RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Eval.
 rewrite (view_root u) in Root. have Eq:=Some_inj Root. subst actual.
 change (R.initialize_regs choices p2 [::] lo_module_0_stmts (C.state_at [::] s1)
 (L.upd_typenv_fports (filter C.is_input lo_module_0_ports) (TE.empty _))
 (C.input_store i2) Store.empty = Some (start,initial)) in Init.
 rewrite (view_root w) in Init.
 have [d [k [e Bind]]]:=declared r.
 have Value:=CSRPortData.CSRPortData.initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Init.
 have Prev:=stored _ _ _ _ _ r (view_root v) (view_root w) Prior Warm.
 unfold CSRPortData.CSRPortData.read,lane_store.
 rewrite (Frame _ (held r)) Value Prev. exact (CSRPortData.CSRPortData.twice _).
Qed.
Print Assumptions linked.
End CSRPortStored.
