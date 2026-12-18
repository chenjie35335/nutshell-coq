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
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates CSRPortResetType.
Module CSRPortResetFacts.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortData.CSRPortData CSRPortWindow.CSRPortWindow CSRIdPredicates.CSRIdPredicates
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Module WB := EventPortCommitRegisters.EventPortCommitRegisters.
Module Commit := EventPortCommit.EventPortCommit.
Module PC := PCPortCursor.PCPortCursor.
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
   (S.nodes snap _ _ (Commit.member lo_module_0_stmt_91698 ltac:(do 7 right;by left))) Logic.eq_refl.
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
 - rewrite /reset /active (path_value snap _ _ _ _ EventPortHistory.EventPortHistory.master) Frame Init Top. by destruct b.
 split.
 - rewrite /active (path_value snap _ _ _ _ PC.master) Frame Init Top. by destruct b.
 split; last exact (rooted snap).
 by rewrite /active (PC.no_sync snap).
Qed.
Print Assumptions sample_reset.
End CSRPortResetFacts.
