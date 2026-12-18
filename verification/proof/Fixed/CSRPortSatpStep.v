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

From NutFixed Require Import CSRPortSatpMode CSRPortIRQCones CSRPortIRQTrace CSRPortIRQPorts
 CSRPortIRQMasks CSRPortResetFacts RegisterEdge.
Module CSRPortSatpStep.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortData.CSRPortData CSRPortWindow.CSRPortWindow CSRPortIRQPorts.CSRPortIRQPorts
 CSRPortIRQBindings CSRPortIRQTrace.CSRPortIRQTrace.
Import CSRPortSatpMode.CSRPortSatpMode.
Definition correct d:=norm d=d /\ valid_mode d.
Definition saved states := exists st,C.state_at [::] states=Some st /\ correct (Store.acc 76565%num (C.next_registers st)).
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma initial choices init start :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] init true = Some start ->
 saved start.
Proof.
 move=> Eval.
 have [next [Root [s [i [env [Init [_ [_ Fin]]]]]]]] :=
   RegisterEdge.RegisterEdge.evaluated _ _ _ _ _ _ Eval.
 have [_ [Z _]]:=CSRPortIRQStep.satp_initialize choices F.Initial None _ _ _ _ _ Logic.I Init.
 exists next. split;first exact Root.
 change (C.next_registers next = i) in Fin. by rewrite Fin Z;split.
Qed.
Lemma cycle_value choices phase te start s initial final known raw :
 CSRPortIRQWriteEvaluation.view choices phase te start s ->
 correct (Store.acc 76565%num start) ->
 (active s 79235%num=true -> valid_mode (Store.acc 79234%num s)) ->
 R.register_drives choices phase [::] lo_module_0_stmts (C.reg_ids lo_module_0_stmts) known s te initial = Some raw ->
 R.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final ->
 correct (Store.acc 76565%num final) /\ correct (Store.acc 76565%num s).
Proof.
 move=> [Frame [W [E _]]] Prior Next Drives Fits.
 have [Types Ws] := widths_cat te CSRPortIRQWriteCertificate.reg_widths _ W.
 have [T _] := widths_cat te CSRPortIRQWriteCones.satp_widths _ Ws.
 have Current:correct (Store.acc 76565%num s) by rewrite (Frame 76565%num ltac:(by left)).
 split;last exact Current.
 have H76553:wire te s 76565%num (Store.acc 76565%num s):=conj (proj1 Types) (Logic.eq_sym (proj1 Current)).
 destruct T as [T9672 T].
 destruct T as [T9072 T].
 destruct T as [T7706 T].
 destruct T as [T8620 T].
 destruct T as [T76114 T].
 destruct T as [T10487 T].
 destruct T as [T12156 T].
 destruct T as [T30913 T].
 destruct T as [T30919 T].
 destruct T as [T30924 T].
 destruct T as [T30930 T].
 destruct T as [T30936 T].
 destruct T as [T30967 T].
 destruct T as [T11070 T].
 destruct T as [T10162 T].
 destruct T as [T79222 T].
 destruct E as [E76685 E].
 destruct E as [E76114 E].
 destruct E as [E8620 E].
 destruct E as [E7705 E].
 destruct E as [E7706 E].
 destruct E as [E9071 E].
 destruct E as [E9072 E].
 destruct E as [E9672 E].
 destruct E as [E30913 E].
 destruct E as [E30919 E].
 destruct E as [E30924 E].
 destruct E as [E30930 E].
 destruct E as [E30936 E].
 destruct E as [E30967 E].
 destruct E as [E11070 E].
 destruct E as [E21029 E].
 destruct E as [E30939 E].
 destruct E as [E30938 E].
 destruct E as [E30937 E].
 destruct E as [E30931 E].
 destruct E as [E30935 E].
 destruct E as [E30934 E].
 destruct E as [E30933 E].
 destruct E as [E30932 E].
 destruct E as [E30925 E].
 destruct E as [E30929 E].
 destruct E as [E30928 E].
 destruct E as [E30927 E].
 destruct E as [E30926 E].
 destruct E as [E30920 E].
 destruct E as [E30923 E].
 destruct E as [E30922 E].
 destruct E as [E30921 E].
 destruct E as [E30914 E].
 destruct E as [E30918 E].
 destruct E as [E30917 E].
 destruct E as [E30916 E].
 destruct E as [E30915 E].
 destruct E as [E30908 E].
 destruct E as [E30912 E].
 destruct E as [E30911 E].
 destruct E as [E30910 E].
 destruct E as [E30909 E].
 destruct E as [E30907 E].
 destruct E as [E30906 E].
 destruct E as [E13538 E].
 destruct E as [E12156 E].
 destruct E as [E10487 E].
 destruct E as [E9974 E].
 destruct E as [E13034 E].
 destruct E as [E13033 E].
 destruct E as [E11619 E].
 destruct E as [E10162 E].
 destruct E as [E11618 E].
 destruct E as [E79222 E].
 destruct E as [E76657 E].
 have H79222 := leaf choices phase te s (79234%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (79237%num)) (@Eref VarOrder.T (79236%num))) E79222 T79222.
 have H76657 := select choices phase te s (76669%num) (79235%num) (79234%num) (76565%num) _ _ E76657 H79222 H76553.
 rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ satp_dut_binding Drives Fits Logic.eq_refl).
 change (correct (norm (C.value CSRPortIRQBindings.satp_dut_expr s te))).
 rewrite (zero_mux te s 76669%num _ H76657).
 case:(reset s); first by split.
 unfold choose. case Hit:(active s 79235%num);split;try apply twice.
 - exact (normal _ (Next Hit)).
 - exact (normal _ (proj2 Current)).
Qed.
Theorem step choices phase prev sample states :
 saved prev ->
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] prev sample false = Some states ->
 saved states /\
 (forall st, C.state_at [::] states = Some st -> valid_mode (Store.acc 76565%num (C.current_values st))).
Proof.
 move=> [st [Root D]] Eval.
 have [actual [env Snap]] := S.evaluated choices phase prev sample false states Eval.
 have At:=S.root Snap.
 have Good:=CSRPortIRQMasks.CSRPortIRQLocal.evaluation _ _ _ _ _ _ Eval.
 rewrite /CSRPortIRQMasks.CSRPortIRQLocal.good At in Good.
 have [_ [Eff _]]:=Good.
 have Allow:=active_mode Snap Eff.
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
 have Curr:=initialized choices phase _ st _ _ _ _ _ _ _ _ _ _ _ satp_dut_binding Init.
 rewrite -Curr in D.
 have [Next Cur]:=cycle_value _ _ _ _ _ _ _ _ _ View D Allow Drives Fits.
 split;first (eexists;split;first reflexivity;exact Next).
 move=> state E. have Eq2:=Some_inj E. subst state. exact (proj2 Cur).
Qed.
Print Assumptions step.
End CSRPortSatpStep.
