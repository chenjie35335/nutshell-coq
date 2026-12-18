From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import RegisterEdge CSRRegister CSRPortData CSRPortPlainRead
 CSRPortSilentHistory CSRPortBindings CSRPortAddrEdges CSRPortConfigEdges.
Module CSRPortAnchors.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortPlainRead.CSRPortPlainRead
 CSRPortBindings.CSRPortBindings CSRPortAddrBindings CSRPortConfigBindings.
Definition spec p := match p with | MScratch=>(11505%num) | SScratch=>(11077%num) | Config0=>(11487%num) | Config1=>(11485%num) | Addr3=>(11449%num) | Addr2=>(11451%num) | Addr1=>(11453%num) | Addr0=>(11455%num) | Config3=>(11481%num) | Config2=>(11483%num) | STVec=>(11085%num) | SCounterEn=>(11083%num) end.
Definition prior phase execution middle :=
 CSRPortSilentHistory.CSRPortSilentHistory.invariant phase (Some execution) middle /\
 CSRPortAddrSilentHistory.invariant phase (Some execution) middle /\
 CSRPortConfigSilentHistory.invariant phase (Some execution) middle.
Lemma declared p : exists d w e,
 CSRRegister.CSRRegister.binding lo_module_0_stmts (spec p) 64 10445%num d w e.
Proof.
 destruct p.
 - do 3 eexists. exact mscratch_spec_binding.
 - do 3 eexists. exact sscratch_spec_binding.
 - do 3 eexists. exact pmpcfg0_spec_binding.
 - do 3 eexists. exact pmpcfg1_spec_binding.
 - do 3 eexists. exact pmpaddr3_spec_binding.
 - do 3 eexists. exact pmpaddr2_spec_binding.
 - do 3 eexists. exact pmpaddr1_spec_binding.
 - do 3 eexists. exact pmpaddr0_spec_binding.
 - do 3 eexists. exact pmpcfg3_spec_binding.
 - do 3 eexists. exact pmpcfg2_spec_binding.
 - do 3 eexists. exact stvec_spec_binding.
 - do 3 eexists. exact scounteren_spec_binding.
Qed.
Lemma held p : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (spec p)) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. destruct p; vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma stored phase execution middle ex st :
 C.state_at [::] execution = Some ex -> C.state_at [::] middle = Some st ->
 prior phase execution middle -> forall p,
 Store.acc (spec p) (C.next_registers st) =
 CSRPortData.CSRPortData.read (C.current_values ex) (register p).
Proof.
 move=> X M [[a [Ra [A _]]] [[b [Rb [B _]]] [c [Rc [C0 _]]]]] p.
 rewrite M in Ra,Rb,Rc. injection Ra as Ea. injection Rb as Eb. injection Rc as Ec.
 subst a. subst b. subst c.
 unfold CSRPortSilentHistory.CSRPortSilentHistory.relation,CSRPortSilentHistory.CSRPortSilentHistory.values in A.
 unfold CSRPortAddrSilentHistory.relation,CSRPortAddrSilentHistory.values in B.
 unfold CSRPortConfigSilentHistory.relation,CSRPortConfigSilentHistory.values in C0.
 rewrite X in A,B,C0.
 destruct A as [H0 [H1 [H2 H3]]]. destruct B as [H4 [H5 [H6 H7]]]. destruct C0 as [H8 [H9 [H10 H11]]].
 destruct p.
 - exact ((proj2 (proj2 H0)) (C.current_values ex) Logic.eq_refl).
 - exact ((proj2 (proj2 H1)) (C.current_values ex) Logic.eq_refl).
 - exact ((proj2 (proj2 H2)) (C.current_values ex) Logic.eq_refl).
 - exact ((proj2 (proj2 H3)) (C.current_values ex) Logic.eq_refl).
 - exact ((proj2 (proj2 H4)) (C.current_values ex) Logic.eq_refl).
 - exact ((proj2 (proj2 H5)) (C.current_values ex) Logic.eq_refl).
 - exact ((proj2 (proj2 H6)) (C.current_values ex) Logic.eq_refl).
 - exact ((proj2 (proj2 H7)) (C.current_values ex) Logic.eq_refl).
 - exact ((proj2 (proj2 H8)) (C.current_values ex) Logic.eq_refl).
 - exact ((proj2 (proj2 H9)) (C.current_values ex) Logic.eq_refl).
 - exact ((proj2 (proj2 H10)) (C.current_values ex) Logic.eq_refl).
 - exact ((proj2 (proj2 H11)) (C.current_values ex) Logic.eq_refl).
Qed.
Theorem linked {choices p0 p1 p2 older i0 s0 i1 s1 i2 s2}
 (v:edge_view choices p0 older i0 s0)
 (w:edge_view choices p1 s0 i1 s1)
 (u:edge_view choices p2 s1 i2 s2) :
 prior p1 s0 s1 ->
 R.eval_module choices p2 1 [::lo_module_0] (0%num) [::] s1 i2 false = Some s2 ->
 forall r, CSRPortData.CSRPortData.read (lane_store u) (spec r) =
 CSRPortData.CSRPortData.read (lane_store v) (register r).
Proof.
 move=> Prior Eval r.
 have [actual [Root [start [initial [env [Init [Frame _]]]]]]] :=
   RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Eval.
 rewrite (view_root u) in Root. have Eq:=Some_inj Root. subst actual.
 change (R.initialize_regs choices p2 [::] lo_module_0_stmts (C.state_at [::] s1)
 (L.upd_typenv_fports (filter C.is_input lo_module_0_ports) (TE.empty _))
 (C.input_store i2) Store.empty = Some (start,initial)) in Init.
 rewrite (view_root w) in Init.
 have [d [k [e Bind]]]:=declared r.
 have Value:=CSRPortData.CSRPortData.initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Init.
 have Prev:=stored _ _ _ _ _ (view_root v) (view_root w) Prior r.
 unfold CSRPortData.CSRPortData.read,lane_store.
 rewrite (Frame _ (held r)) Value Prev. exact (CSRPortData.CSRPortData.twice _).
Qed.
Print Assumptions linked.
End CSRPortAnchors.
