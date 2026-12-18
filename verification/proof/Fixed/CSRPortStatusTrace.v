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
From NutFixed Require Import CSRPortStatusPorts.
Module CSRPortStatusTrace.
Import CSRPortData.CSRPortData CSRPortWindow.CSRPortWindow CSRPortStatusPorts CSRPortStatusBindings CSRPortStatusHistory.

(* Two edge delays separate a DUT write port from its checker. *)
Definition values (prev:option LoCircuit.LoCircuit.circuit_state) :=
 match prev with None => None | Some xs => option_map LoCircuit.LoCircuit.current_values (LoCircuit.LoCircuit.state_at [::] xs) end.


Definition relation q p s :=
 linked q p s (76599%num) (76600%num) (11523%num) sstatus_port /\
 linked q p s (76599%num) (76600%num) (11523%num) mstatus_port.
Definition matched q p s :=
 (control q p s /\ (selected s -> cold p = false)) /\
 ((forall prev, q = Some prev -> reset prev = false -> (Store.acc (21061%num) s) = read prev (76599%num)) -> compatible q (76599%num) sstatus_port (sstatus_write s)) /\
 ((forall prev, q = Some prev -> reset prev = false -> (Store.acc (21061%num) s) = read prev (76599%num)) -> compatible q (76599%num) mstatus_port (mstatus_write s)).
Definition gates older prev current :=
 match LoCircuit.LoCircuit.state_at [::] current with
 | None => False
 | Some state => matched (values older) (values prev) (LoCircuit.LoCircuit.current_values state)
 end.
Definition protocol choices inputs :=
 CSRPortPairs.CSRPortPairs.protocol gates choices (0%num) [::lo_module_0] inputs.
Definition invariant (_:LoFormalExpr.LoFormalExpr.formal_phase) prev states :=
 exists state, LoCircuit.LoCircuit.state_at [::] states = Some state /\
 relation (values prev) (Some (LoCircuit.LoCircuit.current_values state)) (LoCircuit.LoCircuit.next_registers state) /\
 CSRPortStatusHistory.checks (LoCircuit.LoCircuit.current_values state).
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma initialize choices phase prev te s rs start initial q p :
 relation q p (LoCircuit.LoCircuit.next_registers prev) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts (Some prev) te s rs = Some (start,initial) ->
 relation q p start.
Proof.
 move=> [A0 A1] Init.
 have F00 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ sstatus_dut_binding Init.
 have F01 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ sstatus_delay_binding Init.
 have F02 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ sstatus_spec_binding Init.
 have B0 := move_link q p _ _ (76599%num) (76600%num) (11523%num) sstatus_port F00 F01 F02 A0.
 have F10 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mstatus_dut_binding Init.
 have F11 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mstatus_delay_binding Init.
 have F12 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mstatus_spec_binding Init.
 have B1 := move_link q p _ _ (76599%num) (76600%num) (11523%num) mstatus_port F10 F11 F12 A1.
 exact (conj B0 B1).
Qed.
Lemma base s : CSRPortStatusHistory.ids s -> relation None None s.
Proof. move=> [A B]. split; [exact (start_link _ _ _ _ _ A)|exact (start_link _ _ _ _ _ B)]. Qed.
Lemma widths_cat te xs ys :
 CSRPortStatusWriteCones.widths te (xs ++ ys) -> CSRPortStatusWriteCones.widths te xs /\ CSRPortStatusWriteCones.widths te ys.
Proof.
 elim: xs => [|[i w] tl IH] H; first exact (conj I H).
 destruct H as [Hi Ht]. have [A B] := IH Ht. exact (conj (conj Hi A) B).
Qed.
Lemma sstatus_anchor choices phase te s q p :
 CSRPortStatusWriteCones.equations choices phase te s CSRPortStatusWriteCones.sstatus_slice ->
 CSRPortStatusWriteCones.widths te CSRPortStatusWriteCones.sstatus_widths ->
 TE.vtyp (11523%num) te = Fuint 64 ->
 linked q p s (76599%num) (76600%num) (11523%num) sstatus_port ->
 forall prev, q = Some prev -> reset prev = false -> (Store.acc (21061%num) s) = read prev (76599%num).
Proof.
 move=> E T Tr [_ [_ [R [_ [_ Anchor]]]]] prev Q Warm.
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [E11524 E].
 destruct E as [E21061 E].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [Tx T].
 have H : wire te s (11523%num) (Store.acc (11523%num) s) := conj Tr R.
 have C := connect choices phase te s (11524%num) (11523%num) _ E11524 Tx H.
 have [_ A] := alias choices phase te s (21061%num) (11524%num) _ E21061 C.
 by rewrite A -R (Anchor prev Q Warm).
Qed.
Lemma mstatus_anchor choices phase te s q p :
 CSRPortStatusWriteCones.equations choices phase te s CSRPortStatusWriteCones.mstatus_slice ->
 CSRPortStatusWriteCones.widths te CSRPortStatusWriteCones.mstatus_widths ->
 TE.vtyp (11523%num) te = Fuint 64 ->
 linked q p s (76599%num) (76600%num) (11523%num) mstatus_port ->
 forall prev, q = Some prev -> reset prev = false -> (Store.acc (21061%num) s) = read prev (76599%num).
Proof.
 move=> E T Tr [_ [_ [R [_ [_ Anchor]]]]] prev Q Warm.
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [_ E].
 destruct E as [E11524 E].
 destruct E as [E21061 E].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [_ T].
 destruct T as [Tx T].
 have H : wire te s (11523%num) (Store.acc (11523%num) s) := conj Tr R.
 have C := connect choices phase te s (11524%num) (11523%num) _ E11524 Tx H.
 have [_ A] := alias choices phase te s (21061%num) (11524%num) _ E21061 C.
 by rewrite A -R (Anchor prev Q Warm).
Qed.
Lemma cycle q p choices phase te start s initial final :
 CSRPortStatusWriteEvaluation.view choices phase te start s ->
 relation q p start -> matched q p s ->
 ((q = None /\ p = None /\ CSRPortStatusHistory.ids final) \/ exists known raw,
  LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
   known s te initial = Some raw /\
  LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final) ->
 relation p (Some s) final /\ CSRPortStatusHistory.checks s.
Proof.
 move=> [Frame [W [E0 E1]]] [A0 A1] [[Control Observe] [G0 G1]] Run.
 have [Types Ws] := widths_cat te CSRPortStatusWriteCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRPortStatusWriteCones.sstatus_widths _ Ws.
 have W1 := Rest.
 destruct Types as [T76587 Types].
 destruct Types as [T76588 Types].
 destruct Types as [_ Types].
 destruct Types as [_ Types].
 destruct Types as [T11523 Types].
 destruct Types as [_ Types].
 have A0x := move_link q p start s (76599%num) (76600%num) (11523%num) sstatus_port
  (Frame (76599%num) ltac:(by left))
  (Frame (76600%num) ltac:(do 1 right; by left))
  (Frame (11523%num) ltac:(do 4 right; by left))
  A0.
 specialize (G0 (sstatus_anchor _ _ _ _ _ _ E0 W0 T11523 A0x)).
 have [Check0 [Z0 [Sync0 Gen0]]] := sstatus_paths choices phase te s q p E0 W0
   T76587 T76588 T11523 Control A0x G0.
 have A1x := move_link q p start s (76599%num) (76600%num) (11523%num) mstatus_port
  (Frame (76599%num) ltac:(do 2 right; by left))
  (Frame (76600%num) ltac:(do 3 right; by left))
  (Frame (11523%num) ltac:(do 5 right; by left))
  A1.
 specialize (G1 (mstatus_anchor _ _ _ _ _ _ E1 W1 T11523 A1x)).
 have [Check1 [Z1 [Sync1 Gen1]]] := mstatus_paths choices phase te s q p E1 W1
   T76587 T76588 T11523 Control A1x G1.
 split; last first.
 { move=> Sel. have Warm := Observe Sel. exact (conj (Check0 Warm) (Check1 Warm)). }
 destruct Run as [[-> [-> Zero]]|[known [raw [Drives Fits]]]].
 - have Reset := proj1 (proj2 Control) Logic.eq_refl.
   destruct Zero as [A B].
   exact (conj (init_link _ _ _ _ _ _ A0x Reset A) (init_link _ _ _ _ _ _ A1x Reset B)).
 -
   have Same := proj2 (proj2 (proj2 (proj2 Control))).
   have B0 : linked p (Some s) final (76599%num) (76600%num) (11523%num) sstatus_port.
   { apply (transition _ _ _ _ _ _ _ _ status_reset _ Control A0x G0).
     - rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ sstatus_dut_binding Drives Fits Logic.eq_refl).
       exact (CSRPortTrapMux.CSRPortTrapMux.status_mux te s (76682%num) _ Gen0).
     - exact (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ sstatus_delay_binding Drives Fits Logic.eq_refl).
     - rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ sstatus_spec_binding Drives Fits Logic.eq_refl) -Same.
       exact (mux te s (10444%num) (12073%num) (12072%num) _ _ Z0 Sync0). }
   have B1 : linked p (Some s) final (76599%num) (76600%num) (11523%num) mstatus_port.
   { apply (transition _ _ _ _ _ _ _ _ status_reset _ Control A1x G1).
     - rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mstatus_dut_binding Drives Fits Logic.eq_refl).
       exact (CSRPortTrapMux.CSRPortTrapMux.status_mux te s (76682%num) _ Gen1).
     - exact (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mstatus_delay_binding Drives Fits Logic.eq_refl).
     - rewrite (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mstatus_spec_binding Drives Fits Logic.eq_refl) -Same.
       exact (mux te s (10444%num) (12073%num) (12072%num) _ _ Z1 Sync1). }
   exact (conj B0 B1).
Qed.

Lemma evaluation choices phase previous sample (resetting:bool) states older :
 (if resetting then older = None else invariant phase older previous) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting =
 Some states ->
 gates older (if resetting then None else Some previous) states ->
 invariant phase (if resetting then None else Some previous) states.
Proof.
 move=> Prior.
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
 have View := CSRPortStatusWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
 destruct resetting.
 - change (older = None) in Prior. subst older. unfold prev in Init.
   have [Current Initialized] := CSRPortStatusHistory.initialize choices phase None _ _ _ _ _ I Init.
   move: Run => [<-] Quiet. eexists. split; first reflexivity.
   exact (cycle None None choices phase te start s initial initial View
     (base start Current) Quiet (or_introl (conj Logic.eq_refl (conj Logic.eq_refl Initialized)))).
 - case Drives:(LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts
     (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) known s te initial) => [raw|] in Run; last discriminate.
   case Mem:(LoCircuit.LoCircuit.edge_memories lo_module_0_stmts known s
    (match prev with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
    (match prev with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)) => [[mm rd]|] in Run; last discriminate.
   case Fits:(LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw) => [final|] in Run; last discriminate.
   move: Run => [<-] Quiet. eexists. split; first reflexivity.
   change (invariant phase older previous) in Prior. destruct Prior as [before [Root [Rel _]]].
   unfold prev in Init. rewrite Root in Init.
   have Held := initialize choices phase before _ _ _ _ _ _ _ Rel Init.
   have Val : values (Some previous) = Some (LoCircuit.LoCircuit.current_values before).
   { unfold values. by rewrite Root. }
   rewrite Val. unfold gates in Quiet. rewrite Val in Quiet.
   apply (cycle _ _ choices phase te start s initial final View Held Quiet).
   right. exists known,raw. by split.
Qed.
Theorem run choices inputs result :
 generated_lo_run choices inputs = Some result -> protocol choices inputs ->
 exists prior, invariant (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) prior (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> H Protocol.
 have Original := ResetExecution.ResetExecution.generated_run_original choices inputs result H.
 apply (CSRPortPairs.CSRPortPairs.quiet_successful_run_inductive_invariant gates choices (0%num) [::lo_module_0]
   inputs result invariant); last exact Original.
 3: exact Protocol.
 - move=> sample states Init. exact (evaluation choices LoFormalExpr.LoFormalExpr.Initial [::] sample true states None Logic.eq_refl Init).
 - move=> phase index older prev sample next Prior Run.
   exact (evaluation choices (LoFormalExpr.LoFormalExpr.Cycle index) prev sample false next older Prior Run).
Qed.
Print Assumptions run.
End CSRPortStatusTrace.
