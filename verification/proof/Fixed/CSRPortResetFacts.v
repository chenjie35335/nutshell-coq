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
 PCPortRegisters CSRPortCursorBase CSRPortMasterPath EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates CSRPortResetType.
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
Module CSRPortResetFacts.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortData.CSRPortData CSRPortWindow.CSRPortWindow CSRIdPredicates.CSRIdPredicates
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Module WB := EventPortCommitRegisters.EventPortCommitRegisters.
Module Commit := EventPortCommit.EventPortCommit.
Module PC := CSRPortCursorBase.CSRPortCursorBase.
Module Input := ActualResetInputWidth.
Definition common_enable (gate:VarOrder.T) :=
 @Eprim_binop VarOrder.T Band (@Eprim_binop VarOrder.T Band
 (@Eprim_binop VarOrder.T Band (@Econst VarOrder.T (Fuint 1) [::true]) (@Eref VarOrder.T (9959%num))) (@Eref VarOrder.T gate))
 (@Econst VarOrder.T (Fuint 1) [::true]).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma selected_commit r gate choices phase state :
 enable r = common_enable gate -> enabled r choices phase state ->
 is_zero (Store.acc (9959%num) (C.current_values state)) = false.
Proof.
 move=> Eq. rewrite /enabled Eq. move=> En.
 have [_ H] := proj1 (P.invalid_free_expr_true_iff_legacy choices phase [::] (F.PropertyEnable (number r))
   lo_module_0_ports lo_module_0_stmts (common_enable gate) state Logic.eq_refl) En.
 change (C.value (common_enable gate) (C.current_values state) canonical_types = [::true]) in H.
 have NZ : is_zero (C.value (common_enable gate) (C.current_values state) canonical_types) = false by rewrite H.
 unfold common_enable in NZ. rewrite !LoExpressionFacts.value_binary !value_ref in NZ.
 have B := Commit.first_active _ _ _ _ NZ.
 have A := Commit.first_active _ _ _ _ B.
 cbn [LoFirrtl.type_of_fexpr] in A. rewrite CSRPortResetType.CSRPortResetType.commit_type in A.
 case E:(is_zero (Store.acc (9959%num) (C.current_values state))); last reflexivity.
 by rewrite (zero_band_uint_right _ _ _ _ E) in A.
Qed.
Lemma rooted {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 is_zero (Store.acc (8990%num) (C.current_values state)) = true ->
 is_zero (Store.acc (9959%num) (C.current_values state)) = true.
Proof.
 have [_ V] := node_legacy _ _ _ _ _ _ _
   (S.nodes snap _ _ (Commit.member lo_module_0_stmt_91716 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary value_ref in V.
 rewrite V (path_value snap _ _ _ _ PC.enable).
 move=> Z. exact (zero_fit _ _ (zero_band_left _ _ _ _ (zero_fit _ _ Z))).
Qed.
Definition distribution b s :=
 reset s = b /\ active s (10444%num) = b /\ active s (10430%num) = false /\
 (is_zero (Store.acc (8990%num) s) = true -> is_zero (Store.acc (9959%num) s) = true).
Lemma sample_reset choices phase prev sample resetting states b :
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] prev sample resetting = Some states ->
 C.lookup (2%num) sample = Some [::b] ->
 exists state, C.state_at [::] states = Some state /\ distribution b (C.current_values state).
Proof.
 move=> Eval Lookup. have [state [te snap]] := S.evaluated choices phase prev sample resetting states Eval.
 have Valid := successful_eval_valid_sample choices phase 1 [::lo_module_0] 0%num [::]
   prev sample resetting states lo_module_0_ports lo_module_0_stmts nutcore_top_lookup Eval.
 unfold C.valid_sample in Valid. move/andP:Valid=>[/andP[Unique _] _].
 have [other [Root Snapshot]] := LoFormalSnapshots.LoFormalSnapshots.eval_module_settlement_snapshot
  choices phase 1 [::lo_module_0] (0%num) [::] prev sample resetting states Eval.
 rewrite (S.root snap) in Root. injection Root as Eq. subst other.
 destruct Snapshot as [ps [ss [s [rs [types [known [children [Actual [Initialize Settle]]]]]]]]].
 rewrite nutcore_top_lookup in Actual.
 have Eq := Some_inj Actual.
 have H := f_equal (fun m : C.modul => match m with FInmod _ ps _ | FExmod _ ps _ => ps end) Eq.
 have G := f_equal (fun m : C.modul => match m with FInmod _ _ ss | FExmod _ _ ss => ss end) Eq.
 cbn in H,G. subst ps ss.
 have D := N.all_list_member _ _ _ _ Input.register_frames (or_introl (erefl _)).
 have [Init _] := LoRFInitializationFacts.LoRFInitializationFacts.initialize_regs_frame
     choices phase [::] lo_module_0_stmts _ _ _ _ _ _ (2%num) Initialize D.
 have Frame : Store.acc (2%num) (C.current_values state) = Store.acc (2%num) s.
 { eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; first exact Settle.
   exact (Input.pending_frame _ (or_introl (erefl _))). }
 have Top := Input.input_store_lookup sample Unique 2%num [::b] Lookup.
 exists state. split; first exact (S.root snap).
 split.
 - rewrite /reset /active (path_value snap _ _ _ _ CSRPortMasterPath.CSRPortMasterPath.master) Frame Init Top. by destruct b.
 split.
 - rewrite /active (path_value snap _ _ _ _ PC.master) Frame Init Top. by destruct b.
 split; last exact (rooted snap).
 by rewrite /active (PC.no_sync snap).
Qed.
Print Assumptions sample_reset.
End CSRPortResetFacts.
