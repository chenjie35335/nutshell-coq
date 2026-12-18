From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution TLBBindings TLBDProof TLBIProof.
Import ActualFlatEdgeView ActualRegisterLane ProtocolRun LoRunPrefixSamples.LoRunPrefixSamples.

(* Both walker resets follow top-level reset through two one-bit wires.
   These certificates are checked directly on the updated statement list. *)
Module StartupWires.

Definition positions : seq nat := [::99317;102825;96764;102773].
Definition statements : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_99317;lo_module_0_stmt_102825;lo_module_0_stmt_96764;lo_module_0_stmt_102773].
Lemma actual_statements :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_in_range : all (fun i => i < size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma bounded_nth_member (A : Type) (fallback : A) xs index :
 index < size xs -> List.In (nth fallback xs index) xs.
Proof.
 elim: xs index => [|head tail IH] [|index] //= Bound; first by left.
 right. exact (IH index Bound).
Qed.
Lemma statement_member st :
 List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- actual_statements. intro Member.
 apply List.in_map_iff in Member. destruct Member as [index [Equal Member]].
 subst st. apply bounded_nth_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member
   _ _ _ _ positions_in_range Member).
Qed.
Lemma m99299 : List.In lo_module_0_stmt_99317 (C.pending lo_module_0_stmts).
Proof.
 unfold C.pending. apply List.filter_In. split.
 - apply statement_member. left. reflexivity.
 - reflexivity.
Qed.
Lemma m102807 : List.In lo_module_0_stmt_102825 (C.pending lo_module_0_stmts).
Proof.
 unfold C.pending. apply List.filter_In. split.
 - apply statement_member. right. left. reflexivity.
 - reflexivity.
Qed.
Lemma m96746 : List.In lo_module_0_stmt_96764 (C.pending lo_module_0_stmts).
Proof.
 unfold C.pending. apply List.filter_In. split.
 - apply statement_member. right. right. left. reflexivity.
 - reflexivity.
Qed.
Lemma m102755 : List.In lo_module_0_stmt_102773 (C.pending lo_module_0_stmts).
Proof.
 unfold C.pending. apply List.filter_In. split.
 - apply statement_member. right. right. right. left. reflexivity.
 - reflexivity.
Qed.

Local Transparent lo_module_0_stmts.
Definition fields : seq (VarOrder.T * nat) := [::(107%num,1);(3623%num,1);(205%num,1);(5766%num,1)].
Lemma field_types : all (fun entry =>
 TE.vtyp (fst entry) (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)
 == Fuint (snd entry)) fields = true.
Proof. vm_compute. reflexivity. Qed.
Lemma field_frames : all (fun entry =>
 all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (fst entry))
 lo_module_0_stmts) fields = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env.
Lemma actual_type {choices phase previous inputs states}
 (view : ActualFlatEdgeView.edge_view choices phase previous inputs states)
 reg width : List.In (reg,width) fields ->
 TE.vtyp reg (ActualFlatEdgeView.view_types view) = Fuint width.
Proof.
 intro Member.
 apply (ActualRegisterLane.lane_type_from_frame view).
 - have Typ := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member
     _ _ _ _ field_types Member.
   apply/eqP. exact Typ.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member
     _ _ _ _ field_frames Member).
Qed.

End StartupWires.
Module ActualResetInputWidth.
Definition fields := [::2%num].
Lemma register_frames : all(fun id=>all(LoRFRegisterFacts.LoRFRegisterFacts.reg_outside id)lo_module_0_stmts)fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_known : all(fun id=>id \in nut_initial_known)fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids nut_initial_known.
Lemma pending_frame id : List.In id fields -> all(LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets id)(LoCircuit.LoCircuit.pending lo_module_0_stmts)=true.
Proof. intro Member. have Known:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_known Member.
 apply LoFormalNodeEquations.LoFormalNodeEquations.outside_targets_from_absent. intro Target.
 exact(nut_pending_targets_disjoint_initial_known id Target(LoFormalNodeEquations.LoFormalNodeEquations.mem_to_list_in _ _ Known)).
Qed.
Theorem actual_input {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id fields -> Store.acc id(ActualRegisterLane.lane_store view)=Store.acc id(LoCircuit.LoCircuit.input_store inputs).
Proof. intro Member.
 have RegFrame:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ register_frames Member.
 have PendingFrame:=pending_frame id Member.
 have [Initialize _]:=LoRFInitializationFacts.LoRFInitializationFacts.initialize_regs_frame choices phase [::]lo_module_0_stmts (LoCircuit.LoCircuit.state_at [::]previous) _ _ _ _ _ id(ActualFlatEdgeView.view_initialize view)RegFrame.
 have Settle:Store.acc id(ActualRegisterLane.lane_store view)=Store.acc id(ActualFlatEdgeView.view_initial_store view).
 { eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame;[exact(ActualFlatEdgeView.view_settle view)|exact PendingFrame]. }
 rewrite Settle. exact Initialize.
Qed.

Lemma fold_input_frame id sample : ~List.In id(map fst sample) ->forall store,
 Store.acc id(List.fold_left(fun s kv=>Store.upd kv.1 kv.2 s)sample store)=Store.acc id store.
Proof.
 induction sample as[|[key word]tail IH];intros Absent store;first reflexivity.
 cbn[List.fold_left]. rewrite IH;last (intro Member;apply Absent;by right).
 apply Store.acc_upd_neq. apply/negP=>/eqP Same. apply Absent. left. symmetry. exact Same.
Qed.
Lemma input_store_lookup sample : uniq(map fst sample)=true ->forall id word,
 LoCircuit.LoCircuit.lookup id sample=Some word ->Store.acc id(LoCircuit.LoCircuit.input_store sample)=word.
Proof.
 intros Unique id word Found. unfold LoCircuit.LoCircuit.input_store.
 have General:forall start,Store.acc id(List.fold_left(fun s kv=>Store.upd kv.1 kv.2 s)sample start)=word.
 { induction sample as[|[key data]tail IH];intros start;first discriminate.
   move/andP:Unique=>[Absent Rest]. cbn[LoCircuit.LoCircuit.lookup]in Found.
   case Same:(id == key)in Found.
   - injection Found as Equal. subst word. move/eqP:Same=>Same. subst id.
     cbn[List.fold_left]. rewrite fold_input_frame.
     + apply Store.acc_upd_eq. reflexivity.
     + intro Member. have Mem:key \in map fst tail:=LoFormalNodeEquations.LoFormalNodeEquations.list_in_to_mem _ _ Member.
       move/negP:Absent=>Absent. exact(Absent Mem).
   - exact(IH Rest Found(Store.upd key data start)). }
 exact(General Store.empty).
Qed.
End ActualResetInputWidth.

Strategy -100 [nut_pending nut_initial_known].
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Lemma walker_resets {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample false = Some states ->
 C.lookup 2%num sample = Some [::true] ->
 Store.acc 3623%num (lane_store view) = [::true] /\ Store.acc 5766%num (lane_store view) = [::true].
Proof.
 move=> Eval Lookup.
 have Valid := successful_eval_valid_sample choices phase 1 [::lo_module_0] 0%num [::]
   previous sample false states lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Eval.
 unfold C.valid_sample in Valid. move/andP:Valid=>[/andP[Unique _] _].
 have Top := ActualResetInputWidth.actual_input view 2%num (or_introl (erefl _)).
 rewrite (ActualResetInputWidth.input_store_lookup sample Unique 2%num [::true] Lookup) in Top.
 have W107 := lane_reference_connection view 107%num 2%num 1 StartupWires.m102807
   (StartupWires.actual_type view 107%num 1 ltac:(unfold StartupWires.fields; repeat (first [left; reflexivity|right]))).
 rewrite Top in W107.
 change (Store.acc 107%num (lane_store view) = [::true]) in W107.
 have W3623 := lane_reference_connection view 3623%num 107%num 1 StartupWires.m99299
   (StartupWires.actual_type view 3623%num 1 ltac:(unfold StartupWires.fields; repeat (first [left; reflexivity|right]))).
 rewrite W107 in W3623.
 change (Store.acc 3623%num (lane_store view) = [::true]) in W3623.
 have W205 := lane_reference_connection view 205%num 2%num 1 StartupWires.m102755
   (StartupWires.actual_type view 205%num 1 ltac:(unfold StartupWires.fields; repeat (first [left; reflexivity|right]))).
 rewrite Top in W205.
 change (Store.acc 205%num (lane_store view) = [::true]) in W205.
 have W5766 := lane_reference_connection view 5766%num 205%num 1 StartupWires.m96746
   (StartupWires.actual_type view 5766%num 1 ltac:(unfold StartupWires.fields; repeat (first [left; reflexivity|right]))).
 rewrite W205 in W5766.
 change (Store.acc 5766%num (lane_store view) = [::true]) in W5766.
 exact (conj W3623 W5766).
Qed.

(* With at most two actual cycles, any preceding edge is Cycle 0.
   Initial is the separate initialization step, never a response edge. *)
Theorem startup_protocol choices inputs result :
 generated_lo_run choices inputs = Some result -> R.input_count inputs <= 2 ->
 supported (fun s => ProtocolDEdge.response_ok s /\ ProtocolIEdge.response_ok s) choices inputs.
Proof.
 move=> Run Short initial prefix last states state Init Hist Nonempty Execute Root.
 have Length := f_equal (@size C.sample) Hist.
 rewrite /samples size_map size_iota size_rcons in Length.
 destruct prefix as [|x [|y rest]]; first by exfalso; apply Nonempty.
 2: { rewrite Length in Short. discriminate Short. }
 change (R.input_count inputs = 2) in Length.
 rewrite /samples Length in Hist.
 have First := f_equal (head ([::] : C.sample)) Hist.
 change (sample_at inputs 0 = x) in First. subst x.
 have [prev [_ Eval]] := split_last choices initial [::] (sample_at inputs 0) states Execute.
 have [view _] := successful_edge_view _ _ _ _ _ Eval.
 have Reset := ResetExecution.actual_reset_samples choices inputs result Run 0 ltac:(by rewrite Length).
 have [D IReset] := walker_resets view Eval Reset.
 rewrite (view_root view) in Root. rewrite <- (Some_inj Root).
 change (ProtocolDEdge.response_ok (lane_store view) /\ ProtocolIEdge.response_ok (lane_store view)).
 split; [unfold ProtocolDEdge.response_ok; rewrite D | unfold ProtocolIEdge.response_ok; rewrite IReset];
   move=> Contra; discriminate Contra.
Qed.

Theorem generated_tlb_startup choices inputs result :
 generated_lo_run choices inputs = Some result -> R.input_count inputs <= 2 ->
 lo_assert_dtlb_tlbExec_assert_2_0 choices (R.observation_phase inputs) (C.final_state result) /\
 lo_assert_dtlb_tlbExec_assert_1_1 choices (R.observation_phase inputs) (C.final_state result) /\
 lo_assert_dtlb_tlbExec_assert_2 choices (R.observation_phase inputs) (C.final_state result) /\
 lo_assert_itlb_tlbExec_assert_2_3 choices (R.observation_phase inputs) (C.final_state result) /\
 lo_assert_itlb_tlbExec_assert_1_4 choices (R.observation_phase inputs) (C.final_state result) /\
 lo_assert_itlb_tlbExec_assert_5 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Short.
 have P := startup_protocol choices inputs result Run Short.
 have D : OriginalDTLBReadProtocol.supported_run choices inputs.
 { move=> i p x s st Init Hist N Ex Root. exact (proj1 (P i p x s st Init Hist N Ex Root)). }
 have IProof : OriginalITLBReadProtocol.supported_run choices inputs.
 { move=> i p x s st Init Hist N Ex Root. exact (proj2 (P i p x s st Init Hist N Ex Root)). }
 split; first exact (OriginalDTLBReadProtocol.generated_assert0 choices inputs result Run D).
 split; first exact (OriginalDTLBReadProtocol.generated_assert1 choices inputs result Run D).
 split; first exact (OriginalDTLBReadProtocol.generated_assert2 choices inputs result Run D).
 split; first exact (OriginalITLBReadProtocol.generated_assert3 choices inputs result Run IProof).
 split; first exact (OriginalITLBReadProtocol.generated_assert4 choices inputs result Run IProof).
 exact (OriginalITLBReadProtocol.generated_assert5 choices inputs result Run IProof).
Qed.
Print Assumptions generated_tlb_startup.
