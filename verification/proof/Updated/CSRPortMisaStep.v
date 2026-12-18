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

From NutUpdated Require Import CSRPortMisaPath CSRPortIRQCones CSRPortIRQTrace CSRPortIRQPorts
 CSRPortIRQMasks CSRPortResetFacts RegisterEdge.
Module CSRPortMisaStep.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortData.CSRPortData CSRPortWindow.CSRPortWindow CSRPortIRQPorts.CSRPortIRQPorts
 CSRPortIRQBindings CSRPortIRQTrace.CSRPortIRQTrace.
Definition saved d states := exists st, C.state_at [::] states = Some st /\ Store.acc 11521%num (C.next_registers st) = d.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma initial choices init start :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 saved (zeros 64) start.
Proof.
 move=> Eval.
 have [next [Root [s [i [env [Init [_ [_ Fin]]]]]]]] :=
   RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Eval.
 have [_ [_ [_ Z]]]:=CSRPortIRQStep.misa_initialize choices F.Initial None _ _ _ _ _ Logic.I Init.
 exists next. split;first exact Root.
 change (C.next_registers next = i) in Fin. by rewrite Fin.
Qed.
Lemma cycle_value choices phase te start s initial final known raw d :
 CSRPortIRQWriteEvaluation.view choices phase te start s ->
 CSRPortIRQMasks.CSRPortIRQMasks.misa_effects s ->
 Store.acc 11521%num start = d -> norm d = d ->
 active s 10430%num = false ->
 (d = misa_reset \/ active s 10444%num = true) ->
 R.register_drives choices phase [::] lo_module_0_stmts (C.reg_ids lo_module_0_stmts) known s te initial = Some raw ->
 R.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final ->
 Store.acc 11521%num final = misa_reset /\ Store.acc 20533%num s = d.
Proof.
 move=> [Frame [W [E0 [E1 [E2 E3]]]]] Eff D Fit No Warm Drives Fits.
 have [Types Ws] := widths_cat te CSRPortIRQWriteCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRPortIRQWriteCones.satp_widths _ Ws.
 have [W1 Last] := widths_cat te CSRPortIRQWriteCones.misa_widths _ Rest.
 have [W2 W3] := widths_cat te CSRPortIRQWriteCones.sie_widths _ Last.

 destruct Types as [T76553 Types].
 destruct Types as [T76554 Types].
 destruct Types as [T76597 Types].
 destruct Types as [T76598 Types].
 destruct Types as [T76573 Types].
 destruct Types as [T76574 Types].
 destruct Types as [T76575 Types].
 destruct Types as [T76576 Types].
 destruct Types as [T11069 Types].
 destruct Types as [T11521 Types].
 have Current : Store.acc 11521%num s = d by rewrite (Frame (11521%num) ltac:(do 9 right; by left)) D.
 have Full : Store.acc 11521%num s = norm (Store.acc 11521%num s) by rewrite Current Fit.
 have [[_ Read] [Cold Hold]]:=CSRPortMisaPath.CSRPortMisaPath.paths choices phase te s E1 W1 T11521 Full No Eff.
 split;last by rewrite Read Current Fit.
 rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ misa_spec_binding Drives Fits Logic.eq_refl).
 transitivity (if active s 10444%num then norm misa_reset else norm (Store.acc 11521%num s)).
 - exact (mux te s (10444%num) (12071%num) (12070%num) _ _ Cold Hold).
 - rewrite Current Fit.
 case:Warm=>[->|->];last reflexivity. by case:(active s 10444%num).
Qed.
Theorem step choices phase prev sample states d :
 saved d prev -> norm d = d ->
 (d = misa_reset \/ C.lookup 2%num sample = Some [::true]) ->
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] prev sample false = Some states ->
 saved misa_reset states /\
 (forall st, C.state_at [::] states = Some st -> Store.acc 20533%num (C.current_values st) = d).
Proof.
 move=> [st [Root D]] Fit Base Eval.
 have [actual [env Snap]] := S.evaluated choices phase prev sample false states Eval.
 have At:=S.root Snap.
 have No:active (C.current_values actual) 10430%num = false by rewrite /active (PCPortCursor.PCPortCursor.no_sync Snap).
 have Warm:d = misa_reset \/ active (C.current_values actual) 10444%num = true.
 { case:Base=> B;first by left. right.
   have [next [Top [_ [Reset _]]]]:=CSRPortResetFacts.CSRPortResetFacts.sample_reset _ _ _ _ _ _ _ Eval B.
   rewrite At in Top. have Eq:=Some_inj Top. subst next. exact Reset. }
 have Good:=CSRPortIRQMasks.CSRPortIRQLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortIRQMasks.CSRPortIRQLocal.good At in Good.
 have [_ [_ [Eff _]]]:=Good.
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
 have View := CSRPortIRQWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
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
 have Curr:=initialized choices phase _ st _ _ _ _ _ _ _ _ _ _ _ misa_spec_binding Init.
 have [Next Cur]:=cycle_value _ _ _ _ _ _ _ _ _ _ View Eff (Logic.eq_trans Curr D) Fit No Warm Drives Fits.
 split;first (eexists;split;first reflexivity;exact Next).
 move=> state E. have Eq2:=Some_inj E. subst state. exact Cur.
Qed.
Print Assumptions step.
End CSRPortMisaStep.
