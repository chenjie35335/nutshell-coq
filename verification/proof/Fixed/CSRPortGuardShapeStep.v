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

From NutFixed Require Import CSRPortMisaPath CSRPortIRQCones CSRPortIRQTrace CSRPortIRQPorts
 CSRPortIRQMasks CSRPortResetFacts RegisterEdge.
From NutFixed Require Import CSRPortIRQClosure CSRPortIRQPaths CSRPortIRQPolicy.
From NutFixed Require Import CSRPortGuardSources CSRPortGuardEdges CSRPortGuardShape CSRPortGuardPaths CSRPortReserved.
Module CSRPortGuardShapeStep.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortData.CSRPortData CSRPortWindow.CSRPortWindow CSRPortGuardBindings
 CSRPortTrapLogic.CSRPortTrapLogic CSRPortSilent.CSRPortSilent
 CSRPortGuardShape.CSRPortGuardShape CSRPortReserved.CSRPortReserved.
Definition flags_ok s:=shape vec_mask (Store.acc 11513%num s) /\ shape irq_mask (Store.acc 11517%num s) /\ shape exc_mask (Store.acc 11519%num s).
Definition sources s:=shape vec_mask (Store.acc 19340%num s) /\ shape irq_mask (Store.acc 21020%num s) /\ shape exc_mask (Store.acc 21023%num s).
Definition saved states := exists st, C.state_at [::] states = Some st /\ flags_ok (C.next_registers st).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma initial choices init start :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start -> saved start.
Proof.
 move=> Eval.
 have [next [Root [s [i [env [Init [_ [_ Fin]]]]]]]] :=
   RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Eval.
 have [_ [_ [_ A0]]]:=CSRPortGuardStep.mtvec_initialize choices F.Initial None _ _ _ _ _ Logic.I Init.
 have [_ [_ [_ A1]]]:=CSRPortGuardStep.mideleg_initialize choices F.Initial None _ _ _ _ _ Logic.I Init.
 have [_ [_ [_ A2]]]:=CSRPortGuardStep.medeleg_initialize choices F.Initial None _ _ _ _ _ Logic.I Init.
 exists next. split;first exact Root.
 change (C.next_registers next = i) in Fin. rewrite Fin /flags_ok A0 A1 A2.
 split;last split. all:split;first reflexivity. all:exists (zeros 64);by split.
Qed.
Lemma cycle_value choices phase te start s initial final known raw :
 CSRPortGuardWriteEvaluation.view choices phase te start s ->
 CSRPortGuardMasks.mtvec_effects s ->
 CSRPortGuardMasks.mideleg_effects s ->
 CSRPortGuardMasks.medeleg_effects s ->
 flags_ok start ->
 active s 10430%num=false ->
 R.register_drives choices phase [::] lo_module_0_stmts (C.reg_ids lo_module_0_stmts) known s te initial = Some raw ->
 R.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final ->
 flags_ok final /\ sources s.
Proof.
 move=> [Frame [W [E0 [E1 [E2 E3]]]]] Eff1 Eff2 Eff3 [A [B D]] No Drives Fits.
 have [Types Ws] := CSRPortGuardSilentHistory.widths_cat te CSRPortGuardWriteCertificate.reg_widths _ W.
 have [W0 Rest] := CSRPortGuardSilentHistory.widths_cat te CSRPortGuardWriteCones.mepc_widths _ Ws.
 have [W1 Last] := CSRPortGuardSilentHistory.widths_cat te CSRPortGuardWriteCones.mtvec_widths _ Rest.
 have [W2 W3] := CSRPortGuardSilentHistory.widths_cat te CSRPortGuardWriteCones.mideleg_widths _ Last.

 destruct Types as [T76583 Types].
 destruct Types as [T76584 Types].
 destruct Types as [T76595 Types].
 destruct Types as [T76596 Types].
 destruct Types as [T76589 Types].
 destruct Types as [T76590 Types].
 destruct Types as [T76591 Types].
 destruct Types as [T76592 Types].
 destruct Types as [T11503 Types].
 destruct Types as [T11513 Types].
 destruct Types as [T11517 Types].
 destruct Types as [T11519 Types].
 have R1:shape vec_mask (Store.acc 11513%num s).
 { rewrite (Frame 11513%num ltac:(do 9 right;by left)). exact A. }
 have [[_ Q1] [Cold1 Hold1]]:=CSRPortGuardPaths.CSRPortGuardPaths.mtvec choices phase te s E1 W1 T11513 R1 No Eff1.
 have R2:shape irq_mask (Store.acc 11517%num s).
 { rewrite (Frame 11517%num ltac:(do 10 right;by left)). exact B. }
 have [[_ Q2] [Cold2 Hold2]]:=CSRPortGuardPaths.CSRPortGuardPaths.mideleg choices phase te s E2 W2 T11517 R2 No Eff2.
 have R3:shape exc_mask (Store.acc 11519%num s).
 { rewrite (Frame 11519%num ltac:(do 11 right;by left)). exact D. }
 have [[_ Q3] [Cold3 Hold3]]:=CSRPortGuardPaths.CSRPortGuardPaths.medeleg choices phase te s E3 W3 T11519 R3 No Eff3.
 split;last (rewrite /sources Q1 Q2 Q3 (stable _ _ R1) (stable _ _ R2) (stable _ _ R3);exact (conj R1 (conj R2 R3))).
 split;last split.
 - rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mtvec_spec_binding Drives Fits Logic.eq_refl).
   have M:norm (LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T 10444%num) (@Eref VarOrder.T 12063%num) (@Eref VarOrder.T 12062%num)) s te) = (if active s 10444%num then norm (zeros 64) else norm (Store.acc 12062%num s)) := (mux te s 10444%num 12063%num 12062%num _ _ Cold1 (CSRPortGuardPaths.CSRPortGuardPaths.self _ _ _ _ Hold1)).
   refine (eq_ind_r (shape vec_mask) _ M).
   case:(active s 10444%num);first (split;[reflexivity|exists (zeros 64);by split]).
   rewrite (stable _ _ (proj2 Hold1)). exact (proj2 Hold1).
 - rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mideleg_spec_binding Drives Fits Logic.eq_refl).
   have M:norm (LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T 10444%num) (@Eref VarOrder.T 12067%num) (@Eref VarOrder.T 12066%num)) s te) = (if active s 10444%num then norm (zeros 64) else norm (Store.acc 12066%num s)) := (mux te s 10444%num 12067%num 12066%num _ _ Cold2 (CSRPortGuardPaths.CSRPortGuardPaths.self _ _ _ _ Hold2)).
   refine (eq_ind_r (shape irq_mask) _ M).
   case:(active s 10444%num);first (split;[reflexivity|exists (zeros 64);by split]).
   rewrite (stable _ _ (proj2 Hold2)). exact (proj2 Hold2).
 - rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ medeleg_spec_binding Drives Fits Logic.eq_refl).
   have M:norm (LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T 10444%num) (@Eref VarOrder.T 12069%num) (@Eref VarOrder.T 12068%num)) s te) = (if active s 10444%num then norm (zeros 64) else norm (Store.acc 12068%num s)) := (mux te s 10444%num 12069%num 12068%num _ _ Cold3 (CSRPortGuardPaths.CSRPortGuardPaths.self _ _ _ _ Hold3)).
   refine (eq_ind_r (shape exc_mask) _ M).
   case:(active s 10444%num);first (split;[reflexivity|exists (zeros 64);by split]).
   rewrite (stable _ _ (proj2 Hold3)). exact (proj2 Hold3).
Qed.
Theorem step choices phase prev sample states :
 saved prev ->
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false = Some states ->
 saved states /\ (forall st,C.state_at [::] states=Some st -> sources (C.current_values st)).
Proof.
 move=> [st [Root [A [B D]]]] Eval.
 have [actual [env Snap]] := S.evaluated choices phase prev sample false states Eval.
 have At:=S.root Snap.
 have No:active (C.current_values actual) 10430%num = false by rewrite /active (CSRPortCursorBase.CSRPortCursorBase.no_sync Snap).
 have Good:=CSRPortGuardLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortGuardLocal.good At in Good.
 have [_ [_ [Eff1 [Eff2 Eff3]]]]:=Good.
 move: Eval.
 cbn [LoFormalCircuit.LoFormalCircuit.eval_module]. rewrite nutcore_top_lookup. move=> Run.
 case Guard:(all (fun p=>LoCircuit.LoCircuit.explicit (LoCircuit.LoCircuit.port_type p)) lo_module_0_ports && all LoCircuit.LoCircuit.supported lo_module_0_stmts &&
 uniq (map LoCircuit.LoCircuit.port_id lo_module_0_ports ++ flatten (map LoCircuit.LoCircuit.declared lo_module_0_stmts)) &&
 uniq (flatten (map LoCircuit.LoCircuit.drivers lo_module_0_stmts)) && LoCircuit.LoCircuit.valid_sample lo_module_0_ports sample) in Run; last discriminate.
 have /andP[_ Valid] := Guard.
 set source := (LoCircuit.LoCircuit.state_at [::] prev) in Run.
 case Init:(LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts source
 (LoFirrtl.upd_typenv_fports (filter LoCircuit.LoCircuit.is_input lo_module_0_ports) (TE.empty _))
 (LoCircuit.LoCircuit.input_store sample) Store.empty) => [[start initial]|] in Run; last discriminate.
 case Settle:(LoFormalCircuit.LoFormalCircuit.settle choices phase [::] [::lo_module_0]
 (match source with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
 (match source with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)
 (fun child path inputs => LoFormalCircuit.LoFormalCircuit.eval_module choices phase 0 [::lo_module_0] child path prev inputs false)
 (size (LoCircuit.LoCircuit.pending lo_module_0_stmts)) (LoCircuit.LoCircuit.pending lo_module_0_stmts)
 (map fst sample ++ LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) start
 (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) [::]) => [[[[s te] known] kids]|] in Run; last discriminate.
 case Outputs:(LoCircuit.LoCircuit.all_known (map LoCircuit.LoCircuit.port_id (filter (fun q=>~~ LoCircuit.LoCircuit.is_input q) lo_module_0_ports)) known) in Run; last discriminate.
 have View := CSRPortGuardWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
 case Drives:(LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts
     (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) known s te initial) => [raw|] in Run; last discriminate.
   case Mem:(LoCircuit.LoCircuit.edge_memories lo_module_0_stmts known s
    (match source with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
    (match source with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)) => [[mm rd]|] in Run; last discriminate.
   case Fits:(LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw) => [final|] in Run; last discriminate.

 injection Run as EqRun. subst states. have Eq:=Some_inj At. subst actual.
 unfold source in Init. change (R.initialize_regs choices phase [::] lo_module_0_stmts (C.state_at [::] prev)
 (L.upd_typenv_fports (filter C.is_input lo_module_0_ports) (TE.empty _))
 (C.input_store sample) Store.empty = Some (start,initial)) in Init.
 rewrite Root in Init.
 have Curr1:=initialized choices phase _ st _ _ _ _ _ _ _ _ _ _ _ mtvec_spec_binding Init.
 have Curr2:=initialized choices phase _ st _ _ _ _ _ _ _ _ _ _ _ mideleg_spec_binding Init.
 have Curr3:=initialized choices phase _ st _ _ _ _ _ _ _ _ _ _ _ medeleg_spec_binding Init.
 have Ready:flags_ok start. { rewrite /flags_ok Curr1 Curr2 Curr3. exact (conj A (conj B D)). }
 have [Next Cur]:=cycle_value _ _ _ _ _ _ _ _ _ View Eff1 Eff2 Eff3 Ready No Drives Fits.
 split;first (eexists;split;first reflexivity;exact Next).
 move=> state E. have Eq2:=Some_inj E. subst state. exact Cur.
Qed.
Print Assumptions step.
End CSRPortGuardShapeStep.
