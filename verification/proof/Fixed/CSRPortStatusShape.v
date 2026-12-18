From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortTrapLogic CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CheckerRows.
From NutFixed Require Import CSRPortStatusCones CSRPortWindow.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CSRPortTrapMux.
From NutFixed Require Import CSRPortStatusPacked.
Module CSRPortStatusShape.
Import CSRPortData.CSRPortData CSRPortStatusPacked.CSRPortStatusPacked CSRPortStatusBindings.
Definition mode_expr : fexpr VarOrder.T := (@Emux VarOrder.T (@Eref VarOrder.T (76042%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (76657%num))).
Lemma mode_binding : CSRRegister.CSRRegister.binding lo_module_0_stmts (76658%num) 2 (76043%num) 19666 22853 mode_expr.
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma preserved :
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (76599%num)) nut_pending /\
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (76658%num)) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. by split. Qed.
Definition sized states :=
 match LoCircuit.LoCircuit.state_at [::] states with
 | Some st => shape (LoCircuit.LoCircuit.current_values st) /\ shape (LoCircuit.LoCircuit.next_registers st)
 | None => False
 end.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Strategy -100 [nut_pending].
Lemma lengths (x y:bits) k : x=y -> size y=k -> size x=k.
Proof. by move=> ->. Qed.
Lemma length_fit k x : size (LoCircuit.LoCircuit.fit (Fuint k) x) = k.
Proof. by rewrite dut_fit_uint_low size_low. Qed.
Lemma evaluation choices phase previous sample resetting states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 (if resetting then True else sized previous) -> sized states.
Proof.
 move=> Eval Before. move: Eval.
 cbn [LoFormalCircuit.LoFormalCircuit.eval_module]. rewrite nutcore_top_lookup. move=> Run.
 case Guard:(all (fun p=>LoCircuit.LoCircuit.explicit (LoCircuit.LoCircuit.port_type p)) lo_module_0_ports && all LoCircuit.LoCircuit.supported lo_module_0_stmts &&
 uniq (map LoCircuit.LoCircuit.port_id lo_module_0_ports ++ flatten (map LoCircuit.LoCircuit.declared lo_module_0_stmts)) &&
 uniq (flatten (map LoCircuit.LoCircuit.drivers lo_module_0_stmts)) && LoCircuit.LoCircuit.valid_sample lo_module_0_ports sample) in Run; last discriminate.
 have /andP[_ Valid] := Guard.
 set prev := (if resetting then None else LoCircuit.LoCircuit.state_at [::] previous) in Run.
 case Init:(LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts prev
 (LoFirrtl.upd_typenv_fports (filter LoCircuit.LoCircuit.is_input lo_module_0_ports) (TE.empty _))
 (LoCircuit.LoCircuit.input_store sample) Store.empty) => [[start initial]|] in Run; last discriminate.
 case Settle:(LoFormalCircuit.LoFormalCircuit.settle choices phase [::] [::lo_module_0]
 (match prev with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
 (match prev with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)
 (fun child path inputs => LoFormalCircuit.LoFormalCircuit.eval_module choices phase 0 [::lo_module_0] child path previous inputs resetting)
 (size (LoCircuit.LoCircuit.pending lo_module_0_stmts)) (LoCircuit.LoCircuit.pending lo_module_0_stmts)
 (map fst sample ++ LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) start
 (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) [::]) => [[[[s te] known] kids]|] in Run; last discriminate.
 case Outputs:(LoCircuit.LoCircuit.all_known (map LoCircuit.LoCircuit.port_id (filter (fun q=>~~ LoCircuit.LoCircuit.is_input q) lo_module_0_ports)) known) in Run; last discriminate.
 have Frame v : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets v) nut_pending ->
      Store.acc v s = Store.acc v start.
 { move=> H. eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; [exact Settle|exact H]. }
 have A := Frame _ (proj1 preserved).
 have B := Frame _ (proj2 preserved).
 destruct resetting.
 - unfold prev in Init.
   have [C D] := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ None _ _ _ _ _ _ _ _ _ _ _
     sstatus_dut_binding I Init.
   have [E F] := CSRRegister.CSRRegister.initialize_zero choices phase [::] _ None _ _ _ _ _ _ _ _ _ _ _
     mode_binding I Init.
   move: Run => [<-]. change (shape s /\ shape initial).
   exact (conj
      (conj (lengths _ _ _ A (lengths _ _ _ C (size_zeros 64)))
            (lengths _ _ _ B (lengths _ _ _ E (size_zeros 2))))
      (conj (lengths _ _ _ D (size_zeros 64)) (lengths _ _ _ F (size_zeros 2)))).
 - case Drives:(LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts
     (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) known s te initial) => [raw|] in Run; last discriminate.
   case Mem:(LoCircuit.LoCircuit.edge_memories lo_module_0_stmts known s
    (match prev with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
    (match prev with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)) => [[mm rd]|] in Run; last discriminate.
   case Fits:(LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw) => [final|] in Run; last discriminate.
   have Next := drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _ sstatus_dut_binding Drives Fits Logic.eq_refl.
   have Mode := drive choices phase [::] _ _ _ _ _ _ _ _ _ _ _ _ _ mode_binding Drives Fits Logic.eq_refl.
   move: Run => [<-]. change (shape s /\ shape final). split.
   + unfold sized in Before. unfold prev in Init.
     case P:(LoCircuit.LoCircuit.state_at [::] previous) => [st|] in Init Before; last contradiction.
     have X := initialized choices phase _ st _ _ _ _ _ _ _ _ _ _ _ sstatus_dut_binding Init.
     have Y := initialized choices phase _ st _ _ _ _ _ _ _ _ _ _ _ mode_binding Init.
     have [P0 P1] := proj2 Before.
     exact (conj (lengths _ _ _ A (lengths _ _ _ X P0)) (lengths _ _ _ B (lengths _ _ _ Y P1))).
   + exact (conj (lengths _ _ _ Next (length_fit 64 _)) (lengths _ _ _ Mode (length_fit 2 _))).
Qed.
Print Assumptions evaluation.
End CSRPortStatusShape.
