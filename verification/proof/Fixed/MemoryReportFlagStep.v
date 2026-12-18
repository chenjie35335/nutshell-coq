From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CSRRegister MemoryReportFlagCone.
Module MemoryReportFlagStep.
Export SharedCircuitAliases.ExportCircuit.
Export SharedCircuitAliases.ExportExpression.
Module L := LoRFRegisterFacts.LoRFRegisterFacts.
Module O := MemoryReportFlagCone.MemoryReportFlagCone.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ActualFlatEdgeView ActualRegisterLane.
Definition reg (read:bool) := if read then 13%num else 11%num.
Definition next (read:bool) := if read then 12%num else 10%num.
Definition clock (read:bool) := 60%num.
Definition reset (read:bool) := 2%num.
Definition declaration (read:bool) : nat := if read then 101585 else 101586.
Definition drive (read:bool) : nat := if read then 102874 else 102875.
Definition body read := @Emux VarOrder.T (@Eref VarOrder.T (reset read))
 (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (next read)).
Lemma binding read : CSRRegister.CSRRegister.binding lo_module_0_stmts
 (reg read) 1 (clock read) (declaration read) (drive read) (body read).
Proof. destruct read; vm_compute; repeat split; reflexivity. Qed.
Lemma declaration_split read : lo_module_0_stmts =
 take (declaration read) lo_module_0_stmts ++
 @Sreg VarOrder.T (L.inactive_self_register (reg read) 1 (clock read)) ::
 drop (declaration read).+1 lo_module_0_stmts.
Proof.
 have [At [Bound _]] := binding read.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma drive_split read : lo_module_0_stmts =
 take (drive read) lo_module_0_stmts ++ @Sfcnct VarOrder.T (reg read) (body read) ::
 drop (drive read).+1 lo_module_0_stmts.
Proof.
 have [_ [_ [At [Bound _]]]] := binding read.
 rewrite {1}(L.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma pending_frame read : all
 (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (reg read)) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. destruct read; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending.
Theorem equations {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) :
 List.Forall (V.actual_node_equation choices phase [::] (view_types view) (lane_store view)) O.nodes.
Proof.
 apply List.Forall_forall. move=> st Member.
 have Tag := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ O.tags Member.
 have Present := O.member st Member. destruct st; try discriminate Tag.
 apply view_nodes. apply snode_is_pending. exact Present.
Qed.
Lemma body_value read te store bit :
 TE.vtyp (next read) te = Fuint 1 -> Store.acc (next read) store = [::bit] ->
 C.value (body read) store te = [::if is_zero (Store.acc (reset read) store) then bit else false].
Proof.
 move=> Typ Word. unfold body.
 rewrite P.value_mux P.value_literal !P.value_ref.
 cbn [LoFirrtl.type_of_fexpr]. rewrite Typ Word.
 case: (is_zero (Store.acc (reset read) store)); by destruct bit.
Qed.
Definition next_bit (read r w rr wr response:bool) := if read then
 O.next_read r w rr wr response else O.next_write r w rr wr response.
Theorem next_value {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) read r w rr wr response :
 V.frontier_facts (view_types view) (lane_store view) (O.frontier r w rr wr response) ->
 Store.acc (reg read) (C.next_registers (view_state view)) =
 [::if is_zero (Store.acc (reset read) (lane_store view))
 then next_bit read r w rr wr response else false].
Proof.
 move=> Frontier.
 have InList : List.In (next read,(Fuint 1,[::next_bit read r w rr wr response]))
 (O.targets r w rr wr response).
 { destruct read; [by left|right;by left]. }
 have [Typ Word] := O.control_value view r w rr wr response (next read) (Fuint 1)
 [::next_bit read r w rr wr response] Frontier InList.
 have [_ [_ [_ [_ [Member [Before [After Tail]]]]]]] := binding read.
 have [word [Value Saved]] := lane_driver_value view (reg read) 1 (clock read)
  (take (declaration read) lo_module_0_stmts) (drop (declaration read).+1 lo_module_0_stmts)
  (take (drive read) lo_module_0_stmts) (drop (drive read).+1 lo_module_0_stmts)
  (body read) (declaration_split read) (drive_split read) Member Before After Tail.
 rewrite (F.invalid_free_value (body read) choices phase [::] _ (lane_store view) (view_types view) Logic.eq_refl)
  (body_value read _ _ _ Typ Word) in Value.
 rewrite Saved -(Some_inj Value).
 case: (is_zero (Store.acc (reset read) (lane_store view))); first by destruct (next_bit read r w rr wr response).
 reflexivity.
Qed.
Theorem current_carry {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) read old :
 C.state_at [::] previous = Some old ->
 Store.acc (reg read) (lane_store view) = Store.acc (reg read) (C.next_registers old).
Proof.
 move=> Root. have [_ [_ [_ [_ [_ [_ [After _]]]]]]] := binding read.
 exact (lane_current_carry view (reg read) 1 (clock read)
  (take (declaration read) lo_module_0_stmts) (drop (declaration read).+1 lo_module_0_stmts)
  old Root (declaration_split read) After (pending_frame read)).
Qed.
Print Assumptions next_value.
Print Assumptions current_carry.
End MemoryReportFlagStep.
