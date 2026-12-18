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
Module CSRPortIRQMachineStep.
Import CSRPortIRQPolicy.CSRPortIRQPolicy CSRPortIRQClosure.CSRPortIRQClosure.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortData.CSRPortData CSRPortWindow.CSRPortWindow CSRPortIRQPorts.CSRPortIRQPorts
 CSRPortIRQBindings CSRPortIRQTrace.CSRPortIRQTrace.
Definition flags_ok s:=machine (Store.acc 11515%num s) /\ machine (Store.acc 11499%num s).
Definition sources s:=machine (Store.acc 21058%num s) /\ machine (Store.acc 21032%num s).
Definition saved states := exists st, C.state_at [::] states = Some st /\ flags_ok (C.next_registers st).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma initial choices init start :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start -> saved start.
Proof.
 move=> Eval.
 have [next [Root [s [i [env [Init [_ [_ Fin]]]]]]]] :=
   RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Eval.
 have [_ [_ [_ A]]]:=CSRPortIRQStep.sie_initialize choices F.Initial None _ _ _ _ _ Logic.I Init.
 have [_ [_ [_ B]]]:=CSRPortIRQStep.sip_initialize choices F.Initial None _ _ _ _ _ Logic.I Init.
 exists next. split;first exact Root.
 change (C.next_registers next = i) in Fin. by rewrite Fin /flags_ok A B;split;exact zero.
Qed.
Lemma cycle_value choices phase te start s initial final known raw :
 CSRPortIRQWriteEvaluation.view choices phase te start s ->
 CSRPortIRQMasks.CSRPortIRQMasks.sie_effects s ->
 CSRPortIRQMasks.CSRPortIRQMasks.sip_effects s -> flags_ok start ->
 active s 10430%num=false ->
 R.register_drives choices phase [::] lo_module_0_stmts (C.reg_ids lo_module_0_stmts) known s te initial = Some raw ->
 R.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final ->
 flags_ok final /\ sources s.
Proof.
 move=> [Frame [W [E0 [E1 [E2 E3]]]]] Eff1 Eff2 [A B] No Drives Fits.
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
 destruct Types as [T11515 Types].
 destruct Types as [T11499 Types].
 have Enable:machine (Store.acc 11515%num s) by rewrite (Frame 11515%num ltac:(do 10 right;by left)).
 have Pending:machine (Store.acc 11499%num s) by rewrite (Frame 11499%num ltac:(do 11 right;by left)).
 have [[_ SIE] [Cold1 Hold1]]:=CSRPortIRQPaths.CSRPortIRQPaths.sie choices phase te s E2 W2 T11515 Enable No Eff1.
 have [[_ SIP] [Cold2 Hold2]]:=CSRPortIRQPaths.CSRPortIRQPaths.sip choices phase te s E3 W3 T11499 Pending No Eff2.
 split;last (rewrite /sources SIE SIP (CSRPortIRQClosure.CSRPortIRQClosure.stable _ Enable) (CSRPortIRQClosure.CSRPortIRQClosure.stable _ Pending); exact (conj Enable Pending)).
 split.
 - rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ sie_spec_binding Drives Fits Logic.eq_refl).
   have E1m:norm (LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T 10444%num) (@Eref VarOrder.T 12065%num) (@Eref VarOrder.T 12064%num)) s te) = (if active s 10444%num then norm (zeros 64) else norm (Store.acc 12064%num s)) := (mux te s 10444%num 12065%num 12064%num _ _ Cold1 (CSRPortIRQPaths.CSRPortIRQPaths.self _ _ _ Hold1)).
   refine (eq_ind_r machine _ E1m).
   case:(active s 10444%num);first exact CSRPortIRQClosure.CSRPortIRQClosure.zero. by rewrite (CSRPortIRQClosure.CSRPortIRQClosure.stable _ (proj2 Hold1));exact (proj2 Hold1).
 - rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ sip_spec_binding Drives Fits Logic.eq_refl).
   have E2m:norm (LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T 10444%num) (@Eref VarOrder.T 12049%num) (@Eref VarOrder.T 12048%num)) s te) = (if active s 10444%num then norm (zeros 64) else norm (Store.acc 12048%num s)) := (mux te s 10444%num 12049%num 12048%num _ _ Cold2 (CSRPortIRQPaths.CSRPortIRQPaths.self _ _ _ Hold2)).
   refine (eq_ind_r machine _ E2m).
   case:(active s 10444%num);first exact CSRPortIRQClosure.CSRPortIRQClosure.zero. by rewrite (CSRPortIRQClosure.CSRPortIRQClosure.stable _ (proj2 Hold2));exact (proj2 Hold2).
Qed.
Theorem step choices phase prev sample states :
 saved prev ->
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] prev sample false = Some states ->
 saved states /\ (forall st,C.state_at [::] states=Some st -> sources (C.current_values st)).
Proof.
 move=> [st [Root [A B]]] Eval.
 have [actual [env Snap]] := S.evaluated choices phase prev sample false states Eval.
 have At:=S.root Snap.
 have No:active (C.current_values actual) 10430%num = false by rewrite /active (CSRPortCursorBase.CSRPortCursorBase.no_sync Snap).
 have Good:=CSRPortIRQMasks.CSRPortIRQLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortIRQMasks.CSRPortIRQLocal.good At in Good.
 have [_ [_ [_ [Eff1 Eff2]]]]:=Good.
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
 have Curr1:=initialized choices phase _ st _ _ _ _ _ _ _ _ _ _ _ sie_spec_binding Init.
 have Curr2:=initialized choices phase _ st _ _ _ _ _ _ _ _ _ _ _ sip_spec_binding Init.
 have Ready:flags_ok start. { rewrite /flags_ok Curr1 Curr2. exact (conj A B). }
 have [Next Cur]:=cycle_value _ _ _ _ _ _ _ _ _ View Eff1 Eff2 Ready No Drives Fits.
 split;first (eexists;split;first reflexivity;exact Next).
 move=> state E. have Eq2:=Some_inj E. subst state. exact Cur.
Qed.
Print Assumptions step.
End CSRPortIRQMachineStep.
