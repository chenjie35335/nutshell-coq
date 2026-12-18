From NutFixed Require Import RFPortJointCounterArithmetic CSRPortArithmetic CSRPortIssueEnable CSRPortOwnerTypes CSRPortDecode CSRPortALU CSRPortLocal.
From NutFixed Require Import RFPortJointCounterEdges DUTAdd64Cone.
From NutFixed Require SharedCircuitAliases.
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
From NutFixed Require Import TLBExecution.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import CheckerRows CheckerWiring PCPortRegisters CSRTypePath
 CSRPortCursorBase RFPortRun RFPortObservation CSRPortData CSRZero.
From NutFixed Require LatestVisibleWrite.
Module RFJointCounterDUT.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFJointCounterEdges RFJointCounterPins
 CSRPortData.CSRPortData CSRPortArithmetic.CSRPortArithmetic.
Definition steps:=[::19674;19948;20184;20185;20186;20187;20188;20189].
Definition bodies:=[::lo_module_0_stmt_19674;lo_module_0_stmt_19948;lo_module_0_stmt_20184;lo_module_0_stmt_20185;
 lo_module_0_stmt_20186;lo_module_0_stmt_20187;lo_module_0_stmt_20188;lo_module_0_stmt_20189].
Lemma extent: all (fun i=>i<size lo_module_0_stmts) steps.
Proof. vm_compute. reflexivity. Qed.
Lemma found:CheckerWiring.select steps=bodies.
Proof. vm_compute. reflexivity. Qed.
Lemma routed:chain S.table S.base regs 1 77881%num 8321%num [::21508;23599;94119;93890;93044].
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base R.eval_module.
Lemma in_nodes st:List.In st bodies -> List.In st lo_module_0_stmts.
Proof.
 rewrite -found. apply (selected_nth_member (@Sskip VarOrder.T) _ steps).
 move=> i M. exact (N.all_list_member _ _ _ _ extent M).
Qed.
Lemma present i st:List.nth_error bodies i=Some st -> List.In st lo_module_0_stmts.
Proof. move=> E. apply in_nodes. exact (List.nth_error_In _ _ E). Qed.
Definition enabled x:= ~~is_zero (C.fit (Fuint 1) (Store.acc 8321%num x)).
Definition software x:= ~~is_zero (CSRPortDecode.CSRPortDecode.run_binop Band 1 1
 (CSRPortIssueEnable.CSRPortIssueEnable.control x)
 (CSRPortDecode.CSRPortDecode.run_binop (Bcomp Beq) 12 12 (Store.acc 78898%num x)
 (CSRPortDecode.CSRPortDecode.literal 12 (from_nat 12 2818)))).
Definition advance x old:=
 if active x 76042%num then zeros 64 else
 if enabled x then RFJointCounterArithmetic.increment old else
 if software x then norm (CSRPortALU.CSRPortALU.data (CSRPortALU.CSRPortALU.ex_request x)) else old.
Fixpoint retired (past:seq Store.t):bits:=
 match past with [::]=>zeros 64 | x::older=>advance x (retired older) end.
Section Edge.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation x:=(C.current_values state).
Lemma payload:
 Store.acc 79082%num x=norm (Store.acc 78921%num x).
Proof.
 have T:=CSRPortOwnerTypes.CSRPortOwnerTypes.widths snap 78921%num 64 Logic.eq_refl.
 have M:=full _ _ _ _ _ (S.nodes snap _ _ (present 0 lo_module_0_stmt_19674 Logic.eq_refl)).
 have N:=inverse _ _ _ _ _ _ _ (S.nodes snap _ _ (present 5 lo_module_0_stmt_20187 Logic.eq_refl)) M.
 have A:=retained _ _ _ _ _ _ _ (S.nodes snap _ _ (present 6 lo_module_0_stmt_20188 Logic.eq_refl)) (RFJointCounterPins.t76652 snap) N.
 have Size:=node_size _ _ _ _ _ _ (S.nodes snap _ _ (present 1 lo_module_0_stmt_19948 Logic.eq_refl)) T.
 have B:=applied _ _ _ _ _ _ _ (S.nodes snap _ _ (present 4 lo_module_0_stmt_20186 Logic.eq_refl)) T Size M.
 have [_ E]:=join _ _ _ _ _ _ _ _ _ (S.nodes snap _ _ (present 7 lo_module_0_stmt_20189 Logic.eq_refl)) B A.
 by rewrite E right_id.
Qed.
Lemma controls:CSRPortALU.CSRPortALU.operands x ->
 active x 79083%num=software x.
Proof.
 move=> [Data _].
 have A:=CSRPortOwnerTypes.CSRPortOwnerTypes.widths snap 78898%num 12 Logic.eq_refl.
 have B:=CSRPortOwnerTypes.CSRPortOwnerTypes.widths snap 79019%num 1 Logic.eq_refl.
 have Node:=S.nodes snap _ _ (present 2 lo_module_0_stmt_20184 Logic.eq_refl).
 have Cmp:=CSRPortDecode.CSRPortDecode.right _ _ _ _ _ _ _ _ _ _ Node A.
 have T:=proj1 Node. cbn [LoFirrtl.type_of_fexpr] in T. rewrite ?A in T.
 have G:=CSRPortDecode.CSRPortDecode.gate _ _ _ _ _ _ _ (S.nodes snap _ _ (present 3 lo_module_0_stmt_20185 Logic.eq_refl)) B T.
 rewrite /active G Cmp (proj1 (CSRPortIssueEnable.CSRPortIssueEnable.strobes snap)) Data. reflexivity.
Qed.
Lemma update old:CSRPortALU.CSRPortALU.operands x ->
 RFJointCounterArithmetic.evolve DInstret x old=advance x old.
Proof.
 move=> G. unfold RFJointCounterArithmetic.evolve,advance.
 rewrite (controls G) payload (proj1 G) twice /active (path_value snap _ _ _ _ routed). reflexivity.
Qed.
End Edge.
Theorem actual choices input initial xs final past:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true=Some initial ->
 RFObservation.logged choices initial xs final past ->
 replay DInstret past=retired past.
Proof.
 move=> Init Log. rewrite (RFJointCounterArithmetic.counts _ _ _ _ _ _ DInstret Init Log).
 induction Log as [|p prev prior sample states st Log IH Eval Root];first reflexivity.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 have Good:=CSRPortLocal.CSRPortLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortLocal.CSRPortLocal.good Root in Good.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 cbn [RFJointCounterArithmetic.count retired]. rewrite IH.
 exact (update (PCPortRegisters.PCPortRegisters.snap v) _ (proj1 Good)).
Qed.
End RFJointCounterDUT.

Definition counter_dut_audit :=
 (@RFJointCounterDUT.payload,
  @RFJointCounterDUT.controls,
  @RFJointCounterDUT.update,
  @RFJointCounterDUT.actual).
Print Assumptions counter_dut_audit.
