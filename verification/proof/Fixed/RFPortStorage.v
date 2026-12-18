From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
Strategy -100 [nut_pending nut_initial_known].
Module RFStorage.
(* Reference register frames use the same position scan as the DUT bank.
   This version has an explicit sync path back from DUT register storage. *)
Definition declaration_position p := 88857 + index p.
Definition drive_position p := 90748 + index p.
Definition zero p := N.of_nat (12149 - 2*index p).
Definition mux p := N.of_nat (12148 - 2*index p).
Definition sync p := N.of_nat (10427 - index p).
Definition next p := N.of_nat (12624 - index p).
Definition declaration p :=
 LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (state_reg p) 64 10445%num.
Definition driver p := @Emux VarOrder.T (@Eref VarOrder.T 10444%num)
 (@Eref VarOrder.T (zero p)) (@Eref VarOrder.T (mux p)).
Definition sync_path p := map (fun n=>n+index p) [::92085;92396;93054;92732;94205;93858;16890;16797].
Definition next_path p := [::88528 + index p].
Definition zero_stmt p := @Snode VarOrder.T (zero p) (@Econst VarOrder.T (Fuint 64) (nseq 64 false)).
Definition mux_stmt p := @Snode VarOrder.T (mux p) (@Emux VarOrder.T (@Eref VarOrder.T 10430%num)
 (@Eref VarOrder.T (sync p)) (@Eref VarOrder.T (next p))).
Definition entry_ok p :=
 chain S.table S.base regs 64 (sync p) (RFTrace.bank (index p)) (sync_path p) &&
 chain S.table S.base regs 64 (next p) (right_source (path p)) (next_path p) &&
 check_wire S.table S.base (sync p) 64 && check_wire S.table S.base (next p) 64 &&
 check_node dictionary (zero_stmt p) && check_node dictionary (mux_stmt p).
Lemma reset_routes :
 chain S.table S.base regs 1 10444%num 1297%num [::92073;92389;93048;94129] /\
 chain S.table S.base regs 1 8544%num 1297%num [::93924].
Proof. vm_compute. split; reflexivity. Qed.
Lemma entries : all entry_ok lanes.
Proof. vm_compute. reflexivity. Qed.
Definition actual p :=
 (nth (@Sskip VarOrder.T) lo_module_0_stmts (declaration_position p),
 nth (@Sskip VarOrder.T) lo_module_0_stmts (drive_position p)).
Definition expected p :=
 (@Sreg VarOrder.T (declaration p),@Sfcnct VarOrder.T (state_reg p) (driver p)).
Lemma positions : map actual lanes = map expected lanes.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun p=> (declaration_position p < size lo_module_0_stmts) &&
 (drive_position p < size lo_module_0_stmts)) lanes.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts declaration_position drive_position lanes.
Lemma pair_member {U V:Type} (f g:U -> V) xs : map f xs = map g xs ->
 forall p, List.In p xs -> f p = g p.
Proof.
 induction xs as [|x xs IH]; first (intros _ p In; contradiction).
 cbn [map]. move=> Eq p [Same|In].
 - subst x. exact (f_equal (head (g p)) Eq).
 - exact (IH (f_equal behead Eq) p In).
Qed.
Lemma position_pair p : List.In p lanes -> actual p = expected p.
Proof. exact (pair_member _ _ _ positions p). Qed.
Definition slot p := (state_reg p,(declaration_position p,drive_position p)).
Definition slots := map slot lanes.
Definition position_check position (st:C.stmt) := match st with
 | Sreg reg => all (fun item => if rid reg == item.1 then position == item.2.1 else true) slots
 | Sfcnct sink _ | Sinvalid sink =>
     all (fun item => if sink == item.1 then position == item.2.2 else true) slots
 | _ => true end.
Fixpoint position_scan offset (ss:seq firrtl.LoCircuit.LoCircuit.stmt) : bool := match ss with
 | [::] => true
 | st::tail => position_check offset st && position_scan offset.+1 tail end.
Lemma all_lane_positions_certificate : position_scan 0 lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma all_lanes_initial_known_certificate :
 all (fun p => state_reg p \in nut_initial_known) lanes = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env nut_initial_known nut_pending lanes.
Lemma position_scan_nth offset ss index :
 position_scan offset ss = true -> Nat.lt index (size ss) ->
 position_check (offset + index) (nth (@Sskip VarOrder.T) ss index) = true.
Proof.
 move: offset index. induction ss as [|head tail IH]; intros offset index Scan Bound.
 - cbn [size] in Bound. lia.
 - cbn [position_scan] in Scan. move/andP: Scan => [Head Tail].
   destruct index as [|index].
   + by rewrite addn0.
   + have TailBound : Nat.lt index (size tail) by cbn [size] in Bound; lia.
     have Fact := IH offset.+1 index Tail TailBound.
     rewrite addSn in Fact. by rewrite addnS.
Qed.
Lemma actual_position_check index : Nat.lt index (size lo_module_0_stmts) ->
 position_check index (nth (@Sskip VarOrder.T) lo_module_0_stmts index) = true.
Proof.
 move=> Bound.
 have Check := position_scan_nth 0 lo_module_0_stmts index all_lane_positions_certificate Bound.
 by rewrite add0n in Check.
Qed.
Lemma declaration_position_unique p position reg :
 List.In p lanes -> position_check position (@Sreg VarOrder.T reg) = true ->
 rid reg = state_reg p -> position = declaration_position p.
Proof.
 move=> Member Checked Same.
 have One := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Checked (List.in_map slot lanes p Member).
 cbn [slot] in One. rewrite Same eqxx /= in One. exact (eqP One).
Qed.
Lemma connection_position_unique p position sink body :
 List.In p lanes -> position_check position (@Sfcnct VarOrder.T sink body) = true ->
 sink = state_reg p -> position = drive_position p.
Proof.
 move=> Member Checked Same.
 have One := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Checked (List.in_map slot lanes p Member).
 cbn [slot] in One. rewrite Same eqxx /= in One. exact (eqP One).
Qed.
Lemma invalid_position_unique p position sink :
 List.In p lanes -> position_check position (@Sinvalid VarOrder.T sink) = true ->
 sink = state_reg p -> position = drive_position p.
Proof.
 move=> Member Checked Same.
 have One := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Checked (List.in_map slot lanes p Member).
 cbn [slot] in One. rewrite Same eqxx /= in One. exact (eqP One).
Qed.

Theorem lane_declaration_frames p : List.In p lanes ->
 all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (state_reg p)) (take (declaration_position p) lo_module_0_stmts) = true /\
 all (NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (state_reg p)) (drop (declaration_position p).+1 lo_module_0_stmts) = true.
Proof.
 move=> Member. apply (NutProof.IndexedRegisterFrames.IndexedRegisterFrames.outside_except_index_frames firrtl.LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T)).
 intros index Bound Different.
 have Check := actual_position_check index Bound.
 destruct (nth (@Sskip VarOrder.T) lo_module_0_stmts index) eqn:At;
   rewrite ?At; cbn [NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside]; try reflexivity.
 apply/negP => /eqP Same. apply Different.
 apply (declaration_position_unique p index _ Member Check). symmetry. exact Same.
Qed.
Theorem lane_drive_tail_frame p : List.In p lanes ->
 all (register_outside (state_reg p)) (drop (drive_position p).+1 lo_module_0_stmts) = true.
Proof.
 move=> Member. apply (NutProof.IndexedRegisterFrames.IndexedRegisterFrames.outside_after_index_frame firrtl.LoCircuit.LoCircuit.stmt (@Sskip VarOrder.T)).
 intros index Bound Later.
 have Check := actual_position_check index Bound.
 destruct (nth (@Sskip VarOrder.T) lo_module_0_stmts index) eqn:At;
   rewrite ?At; cbn [register_outside]; try reflexivity.
 - apply/negP => /eqP Same.
   have Equal := connection_position_unique p index _ _ Member Check (esym Same).
   lia.
 - apply/negP => /eqP Same.
   have Equal := invalid_position_unique p index _ Member Check (esym Same).
   lia.
Qed.
Lemma lane_initial_known p : List.In p lanes -> state_reg p \in nut_initial_known.
Proof.
 move=> Member. exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ all_lanes_initial_known_certificate Member).
Qed.
Theorem lane_pending_frame p : List.In p lanes ->
 all (firrtl.LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (state_reg p)) nut_pending = true.
Proof.
 move=> Member. apply firrtl.LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. move=> Target.
 exact (nut_pending_targets_disjoint_initial_known (state_reg p) Target
   (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ (lane_initial_known p Member))).
Qed.

Definition dp p := take (declaration_position p) lo_module_0_stmts.
Definition ds p := drop (declaration_position p).+1 lo_module_0_stmts.
Definition cp p := take (drive_position p) lo_module_0_stmts.
Definition cs p := drop (drive_position p).+1 lo_module_0_stmts.
Lemma decl_split p : List.In p lanes -> lo_module_0_stmts = dp p ++ @Sreg VarOrder.T (declaration p)::ds p.
Proof.
 move=> In. have /andP [Bound _] := N.all_list_member _ _ _ _ bounds In.
 have At := f_equal fst (position_pair p In). cbn [fst snd actual expected] in At.
 rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma drive_split p : List.In p lanes -> lo_module_0_stmts = cp p ++ @Sfcnct VarOrder.T (state_reg p) (driver p)::cs p.
Proof.
 move=> In. have /andP [_ Bound] := N.all_list_member _ _ _ _ bounds In.
 have At := f_equal snd (position_pair p In). cbn [fst snd actual expected] in At.
 rewrite {1}(LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ Bound) At. reflexivity.
Qed.
Lemma member p : List.In p lanes -> state_reg p \in C.reg_ids lo_module_0_stmts.
Proof.
 move=> In. have /andP [Bound _] := N.all_list_member _ _ _ _ bounds In.
 apply (IndexedRegisterFrames.IndexedRegisterFrames.declaration_at_reg_ids lo_module_0_stmts (declaration p) (declaration_position p)).
 - exact (elimT ltP Bound).
 - exact (f_equal fst (position_pair p In)).
Qed.
Local Transparent nut_pending.
Local Opaque R.eval_module.
Lemma initial p choices inputs states :
 List.In p lanes ->
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] inputs true = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc (state_reg p) (C.current_values state) = nseq 64 false /\
 Store.acc (state_reg p) (C.next_registers state) = nseq 64 false.
Proof.
 move=> In Run. have [_ After] := lane_declaration_frames p In.
 exact (RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0]
   0%num [::] [::] inputs states lo_module_0_ports lo_module_0_stmts (state_reg p) 64 10445%num
   (dp p) (ds p) nutcore_top_lookup (decl_split p In) After (lane_pending_frame p In) Run).
Qed.
Section Edge.
Context {choices phase previous inputs states} (v:edge_view choices phase previous inputs states).
Local Notation state := (view_state v).
Local Notation s := (lane_store v).
Local Notation te := (view_types v).
Lemma snapshot : S.snapshot choices phase states state te.
Proof.
 constructor; first exact (view_root v).
 - move=> x Absent. have Same : TE.find x te = TE.find x S.base.
   { eapply S.X.x0_settle_type_frame; [exact (view_settle v)|exact (S.no_node x Absent)]. }
   exact (S.find_type _ _ _ Same).
 - move=> x b M. exact (view_nodes v x b (snode_is_pending _ _ _ M)).
 - exact (view_connections v).
Qed.
Lemma carry p old :
 List.In p lanes -> C.state_at [::] previous = Some old ->
 Store.acc (state_reg p) s = Store.acc (state_reg p) (C.next_registers old).
Proof.
 move=> In Root. have [_ After] := lane_declaration_frames p In.
 exact (lane_current_carry v (state_reg p) 64 10445%num (dp p) (ds p)
  old Root (decl_split p In) After (lane_pending_frame p In)).
Qed.
Theorem transition p : List.In p lanes ->
 Store.acc (state_reg p) (C.next_registers state) =
 if is_zero (Store.acc 8544%num s) then
   if is_zero (Store.acc 10430%num s)
   then low 64 (Store.acc (reference_source p s) s)
   else low 64 (Store.acc (RFTrace.bank (index p)) s)
 else nseq 64 false.
Proof.
 move=> In.
 have Cert := N.all_list_member _ _ _ _ entries In.
 move/andP: Cert=> [/andP[/andP[/andP[/andP[Sync Next] Sw] Nw] Zero] Select].
 have TS := wire snapshot _ _ Sw. have TN := wire snapshot _ _ Nw.
 have EZ := S.nodes snapshot _ _ (find_member _ Zero).
 have EU := S.nodes snapshot _ _ (find_member _ Select).
 have [TZ VZ] := P.node_legacy choices phase [::] te s _ _ EZ Logic.eq_refl.
 have [TU VU] := P.node_legacy choices phase [::] te s _ _ EU Logic.eq_refl.
 change (TE.vtyp (zero p) te = Fuint 64) in TZ.
 change (Store.acc (zero p) s = nseq 64 false) in VZ.
 cbn [L.type_of_fexpr] in TU,VU. rewrite TS TN in TU,VU.
 change (TE.vtyp (mux p) te = Fuint 64) in TU.
 rewrite (P.value_mux64 (@Eref VarOrder.T 10430%num) (@Eref VarOrder.T (sync p))
    (@Eref VarOrder.T (next p)) s te TS TN) !P.value_ref in VU.
 have [Before After] := lane_declaration_frames p In.
 have [word [Ev Save]] := lane_driver_value v (state_reg p) 64 10445%num
   (dp p) (ds p) (cp p) (cs p) (driver p) (decl_split p In) (drive_split p In)
   (member p In) Before After (lane_drive_tail_frame p In).
 rewrite (F.invalid_free_value (driver p) choices phase [::] (F.ConnectionBody (state_reg p)) s te Logic.eq_refl) in Ev.
 have Eq := Some_inj Ev. rewrite Save -Eq /driver.
 rewrite (P.value_mux64 (@Eref VarOrder.T 10444%num) (@Eref VarOrder.T (zero p))
    (@Eref VarOrder.T (mux p)) s te TZ TU) !P.value_ref VZ VU.
 have [RefReset DutReset] := reset_routes.
 have RR := path_value snapshot _ _ _ _ RefReset.
 have DR := path_value snapshot _ _ _ _ DutReset.
 have Reset : Store.acc 10444%num s = Store.acc 8544%num s := eq_trans RR (esym DR).
 have VS := path_value snapshot _ _ _ _ Sync. have VN := path_value snapshot _ _ _ _ Next.
 rewrite Reset. case: (is_zero (Store.acc 8544%num s)); last reflexivity.
 case: (is_zero (Store.acc 10430%num s)).
 - rewrite VN !P.fit_idempotent. exact (effect snapshot p In).
 - rewrite VS !P.fit_idempotent. exact (P.fit_uint_low _ _).
Qed.
End Edge.
End RFStorage.
Print Assumptions RFStorage.initial.
Print Assumptions RFStorage.transition.
