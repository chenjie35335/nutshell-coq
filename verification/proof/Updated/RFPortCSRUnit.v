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
From NutUpdated Require Import UpdatedStatic ResetExecution.
From NutUpdated Require Import TLBExecution.
From NutUpdated Require Import CheckerSnapshot.
From NutUpdated Require Import RFPortStorage CheckerRows CheckerWiring.
Module RFCSRUnit.
Import CheckerRows.CheckerRows.
Import ActualFlatEdgeView ActualRegisterLane.
Module S:=CheckerSnapshot.CheckerSnapshot.
Module N:=LoFormalNodeEquations.LoFormalNodeEquations.
Module G:=LoRFRegisterFacts.LoRFRegisterFacts.
(* The FU tag is captured on the same edge as the five writeback lanes.
   This specialization uses the register and driver split of CSRPortIssueRegisters. *)
Definition reg := 7484%num.
Definition data := 7483%num.
Definition width := 3.
Definition clock := 1298%num.
Definition decl := 93511.
Definition drive := 94578.
Definition body := @Eref VarOrder.T data.
Definition before i := take i lo_module_0_stmts.
Definition after i := drop i.+1 lo_module_0_stmts.
Lemma declaration : nth (@Sskip VarOrder.T) lo_module_0_stmts decl =
 @Sreg VarOrder.T (G.inactive_self_register reg width clock).
Proof. vm_compute. reflexivity. Qed.
Lemma driver : nth (@Sskip VarOrder.T) lo_module_0_stmts drive =
 @Sfcnct VarOrder.T reg body.
Proof. vm_compute. reflexivity. Qed.
Definition valid ss (regs:seq VarOrder.T) pending n :=
 (decl < n) && ((drive < n) && ((reg \in regs) &&
 (all (G.reg_outside reg) (take decl ss) &&
 (all (G.reg_outside reg) (drop decl.+1 ss) &&
 (all (register_outside reg) (drop drive.+1 ss) &&
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets reg) pending))))).
Lemma checked : (valid lo_module_0_stmts (C.reg_ids lo_module_0_stmts) nut_pending (size lo_module_0_stmts)).
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp.
Lemma declared : lo_module_0_stmts = before decl ++
 @Sreg VarOrder.T (G.inactive_self_register reg width clock)::after decl.
Proof.
 have /andP [B _] := checked.
 rewrite (G.nth_split _ (@Sskip VarOrder.T) _ _ B) declaration. reflexivity.
Qed.
Lemma driven : lo_module_0_stmts = before drive ++
 @Sfcnct VarOrder.T reg body::after drive.
Proof.
 have /andP [_ /andP[B _]] := checked.
 rewrite (G.nth_split _ (@Sskip VarOrder.T) _ _ B) driver. reflexivity.
Qed.
Section Runtime.
Context {choices phase previous inputs states} (v:edge_view choices phase previous inputs states).
Lemma next :
 Store.acc reg (C.next_registers (view_state v)) =
 C.fit (Fuint width) (C.value body (lane_store v) (view_types v)).
Proof.
 have /andP[_ /andP[_ /andP[M /andP[P /andP[Q /andP[R _]]]]]] :=
   checked.
 have [word [Ev Eq]]:=lane_driver_value v _ _ _ _ _ _ _ _ declared driven M P Q R.
 have Free : F.invalid_free body=true by reflexivity.
 rewrite (F.invalid_free_value body choices phase [::] (F.ConnectionBody reg)
   (lane_store v) (view_types v) Free) in Ev.
 by rewrite Eq -(Some_inj Ev).
Qed.
Lemma carry prior : C.state_at [::] previous = Some prior ->
 Store.acc reg (lane_store v) = Store.acc reg (C.next_registers prior).
Proof.
 move=> Root. have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   checked.
 exact (lane_current_carry v _ _ _ _ _ prior Root declared Q Frame).
Qed.
End Runtime.
Lemma rd : chain S.table S.base regs 3 8279%num reg [::94154].
Proof. vm_compute. reflexivity. Qed.
Lemma wr : chain S.table S.base regs 3 8876%num 8367%num [::23165].
Proof. vm_compute. reflexivity. Qed.
Lemma wires : check_wire S.table S.base reg 3 && check_wire S.table S.base 8876%num 3.
Proof. vm_compute. reflexivity. Qed.
Definition ref := @Eref VarOrder.T.
Definition mux := @Emux VarOrder.T (ref 8856%num) (ref 8876%num) (ref reg).
Lemma stage : List.In (@Snode VarOrder.T data mux) lo_module_0_stmts.
Proof.
 have Eq:nth (@Sskip VarOrder.T) lo_module_0_stmts 93573 = @Snode VarOrder.T data mux.
 { vm_compute. reflexivity. }
 have B:93573<size lo_module_0_stmts by vm_compute.
 rewrite (G.nth_split _ (@Sskip VarOrder.T) _ _ B) Eq. apply List.in_or_app; right; by left.
Qed.
Module T := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Theorem captured {choices p q older i j prev states}
 (v:edge_view choices p older i prev) (w:edge_view choices q prev j states) :
 is_zero (Store.acc 8856%num (lane_store v))=false ->
 Store.acc 8279%num (lane_store w)=C.fit (Fuint 3) (Store.acc 8367%num (lane_store v)).
Proof.
 move=> Live. have A:=RFStorage.snapshot v. have B:=RFStorage.snapshot w.
 have [R D]:=andP wires.
 have [_ V]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes A _ _ stage) Logic.eq_refl.
 rewrite /mux /ref T.value_mux !T.value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (wire A _ _ R) (wire A _ _ D) in V.
 have Q:=carry w _ (view_root v). have P:=next v.
 unfold body in P. rewrite T.value_ref in P.
 unfold lane_store in Q,P,Live |- *.
 rewrite (path_value B _ _ _ _ rd) Q P V Live (path_value A _ _ _ _ wr).
 change (C.fit (Fuint 3) (C.fit (Fuint 3) (C.fit (Fuint 3)
  (zext 0 (C.fit (Fuint 3) (Store.acc 8367%num (lane_store v))))))=C.fit (Fuint 3) (Store.acc 8367%num (lane_store v))).
 by rewrite zext0 !T.fit_idempotent.
Qed.
Print Assumptions captured.
End RFCSRUnit.
