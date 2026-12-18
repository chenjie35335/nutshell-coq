From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import CSRZero CSRPortWriteCones CSRPortStep CSRPortWriteCertificate CSRPortWriteEvaluation
 UpdatedStatic ResetExecution CSRPortPairs.
From NutUpdated Require Import CSRPortData CSRPortWrites CSRPortAdvance CSRPortSilent CSRPortBindings CSRPortHistory.
Import CSRPortData.CSRPortData CSRPortWrites.CSRPortWrites CSRPortAdvance.CSRPortAdvance CSRPortSilent CSRPortBindings.CSRPortBindings.
Module CSRPortSilentHistory.
(* Two edge delays separate a DUT write port from its checker. *)
Definition values (prev:option LoCircuit.LoCircuit.circuit_state) :=
 match prev with None => None | Some xs => option_map LoCircuit.LoCircuit.current_values (LoCircuit.LoCircuit.state_at [::] xs) end.


Definition relation q p s :=
 linked q p s (76585%num) (76586%num) (11505%num) (79037%num) (79036%num) /\
 linked q p s (76555%num) (76556%num) (11077%num) (79202%num) (79201%num) /\
 linked q p s (76551%num) (76552%num) (11487%num) (79009%num) (79008%num) /\
 linked q p s (76549%num) (76550%num) (11485%num) (79044%num) (79043%num).
Definition matched q p s :=
 control q p s /\
 compatible q (76585%num) (79037%num) (79036%num) (mscratch_write s) /\
 compatible q (76555%num) (79202%num) (79201%num) (sscratch_write s) /\
 compatible q (76551%num) (79009%num) (79008%num) (pmpcfg0_write s) /\
 compatible q (76549%num) (79044%num) (79043%num) (pmpcfg1_write s).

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
 CSRPortHistory.CSRPortHistory.checks (LoCircuit.LoCircuit.current_values state).
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma initialize choices phase prev te s rs start initial q p :
 relation q p (LoCircuit.LoCircuit.next_registers prev) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts (Some prev) te s rs = Some (start,initial) ->
 relation q p start.
Proof.
 move=> [A0 [A1 [A2 A3]]] Init.
 have F00 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mscratch_dut_binding Init.
 have F01 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mscratch_delay_binding Init.
 have F02 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ mscratch_spec_binding Init.
 have B0 := move_link q p _ _ (76585%num) (76586%num) (11505%num) (79037%num) (79036%num) F00 F01 F02 A0.
 have F10 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ sscratch_dut_binding Init.
 have F11 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ sscratch_delay_binding Init.
 have F12 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ sscratch_spec_binding Init.
 have B1 := move_link q p _ _ (76555%num) (76556%num) (11077%num) (79202%num) (79201%num) F10 F11 F12 A1.
 have F20 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpcfg0_dut_binding Init.
 have F21 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpcfg0_delay_binding Init.
 have F22 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpcfg0_spec_binding Init.
 have B2 := move_link q p _ _ (76551%num) (76552%num) (11487%num) (79009%num) (79008%num) F20 F21 F22 A2.
 have F30 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpcfg1_dut_binding Init.
 have F31 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpcfg1_delay_binding Init.
 have F32 := initialized choices phase _ prev te s rs start initial _ _ _ _ _ _ pmpcfg1_spec_binding Init.
 have B3 := move_link q p _ _ (76549%num) (76550%num) (11485%num) (79044%num) (79043%num) F30 F31 F32 A3.
 exact (conj B0 (conj B1 (conj B2 B3))).
Qed.
Lemma base s : CSRPortHistory.CSRPortHistory.ids s -> relation None None s.
Proof.
 move=> [A [B [D E]]].
 split; first exact (start_link _ _ _ _ _ _ A).
 split; first exact (start_link _ _ _ _ _ _ B).
 split; [exact (start_link _ _ _ _ _ _ D)|exact (start_link _ _ _ _ _ _ E)].
Qed.
Lemma widths_cat te xs ys :
 CSRPortWriteCones.CSRPortWriteCones.widths te (xs ++ ys) -> CSRPortWriteCones.CSRPortWriteCones.widths te xs /\ CSRPortWriteCones.CSRPortWriteCones.widths te ys.
Proof.
 elim: xs => [|[i w] tl IH] H; first exact (conj I H).
 destruct H as [Hi Ht]. have [A B] := IH Ht. exact (conj (conj Hi A) B).
Qed.
Lemma cycle q p choices phase te start s initial final :
 CSRPortWriteEvaluation.CSRPortWriteEvaluation.view choices phase te start s ->
 relation q p start -> matched q p s ->
 ((q = None /\ p = None /\ CSRPortHistory.CSRPortHistory.ids final) \/ exists known raw,
  LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
   known s te initial = Some raw /\
  LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final) ->
 relation p (Some s) final /\ CSRPortHistory.CSRPortHistory.checks s.
Proof.
 move=> [Frame [W [E0 [E1 [E2 E3]]]]] [A0 [A1 [A2 A3]]] [Control [G0 [G1 [G2 G3]]]] Run.
 have [Types Ws] := widths_cat te CSRPortWriteCertificate.CSRPortWriteCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRPortWriteCones.CSRPortWriteCones.mscratch_widths _ Ws.
 have [W1 Last] := widths_cat te CSRPortWriteCones.CSRPortWriteCones.sscratch_widths _ Rest.
 have [W2 W3] := widths_cat te CSRPortWriteCones.CSRPortWriteCones.pmpcfg0_widths _ Last.

 destruct Types as [T76585 Types].
 destruct Types as [T76586 Types].
 destruct Types as [T76555 Types].
 destruct Types as [T76556 Types].
 destruct Types as [T76551 Types].
 destruct Types as [T76552 Types].
 destruct Types as [T76549 Types].
 destruct Types as [T76550 Types].
 destruct Types as [T11505 Types].
 destruct Types as [T11077 Types].
 destruct Types as [T11487 Types].
 destruct Types as [T11485 Types].
 have A0x := move_link q p start s (76585%num) (76586%num) (11505%num) (79037%num) (79036%num)
  (Frame (76585%num) ltac:(by left))
  (Frame (76586%num) ltac:(do 1 right; by left))
  (Frame (11505%num) ltac:(do 8 right; by left))
  A0.
 have [q0 [Rel0 Eff0]] := effective q p s (76585%num) (76586%num) (11505%num) (79037%num) (79036%num) _ A0x G0.
 have [Check0 [Z0 [Sync0 Gen0]]] := mscratch_paths choices phase te s q0 p E0 W0
   T76585 T76586 T11505 Rel0 Eff0.
 have A1x := move_link q p start s (76555%num) (76556%num) (11077%num) (79202%num) (79201%num)
  (Frame (76555%num) ltac:(do 2 right; by left))
  (Frame (76556%num) ltac:(do 3 right; by left))
  (Frame (11077%num) ltac:(do 9 right; by left))
  A1.
 have [q1 [Rel1 Eff1]] := effective q p s (76555%num) (76556%num) (11077%num) (79202%num) (79201%num) _ A1x G1.
 have [Check1 [Z1 [Sync1 Gen1]]] := sscratch_paths choices phase te s q1 p E1 W1
   T76555 T76556 T11077 Rel1 Eff1.
 have A2x := move_link q p start s (76551%num) (76552%num) (11487%num) (79009%num) (79008%num)
  (Frame (76551%num) ltac:(do 4 right; by left))
  (Frame (76552%num) ltac:(do 5 right; by left))
  (Frame (11487%num) ltac:(do 10 right; by left))
  A2.
 have [q2 [Rel2 Eff2]] := effective q p s (76551%num) (76552%num) (11487%num) (79009%num) (79008%num) _ A2x G2.
 have [Check2 [Z2 [Sync2 Gen2]]] := pmpcfg0_paths choices phase te s q2 p E2 W2
   T76551 T76552 T11487 Rel2 Eff2.
 have A3x := move_link q p start s (76549%num) (76550%num) (11485%num) (79044%num) (79043%num)
  (Frame (76549%num) ltac:(do 6 right; by left))
  (Frame (76550%num) ltac:(do 7 right; by left))
  (Frame (11485%num) ltac:(do 11 right; by left))
  A3.
 have [q3 [Rel3 Eff3]] := effective q p s (76549%num) (76550%num) (11485%num) (79044%num) (79043%num) _ A3x G3.
 have [Check3 [Z3 [Sync3 Gen3]]] := pmpcfg1_paths choices phase te s q3 p E3 W3
   T76549 T76550 T11485 Rel3 Eff3.
 split; last exact (conj Check0 (conj Check1 (conj Check2 Check3))).
 destruct Run as [[-> [-> Zero]]|[known [raw [Drives Fits]]]].
 - have Reset := proj1 (proj2 Control) Logic.eq_refl.
   destruct Zero as [A [B [D E]]].
   exact (conj (init_link _ _ _ _ _ _ _ A0x Reset A)
      (conj (init_link _ _ _ _ _ _ _ A1x Reset B)
      (conj (init_link _ _ _ _ _ _ _ A2x Reset D)
            (init_link _ _ _ _ _ _ _ A3x Reset E)))).
 -
   have B0 := step te q p s final (76585%num) (76586%num) (11505%num) (79037%num) (79036%num) (76667%num) (12055%num) (12054%num)
    Control A0x Z0 Sync0 Gen0
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mscratch_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mscratch_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ mscratch_spec_binding Drives Fits Logic.eq_refl).
   have B1 := step te q p s final (76555%num) (76556%num) (11077%num) (79202%num) (79201%num) (76653%num) (11627%num) (11626%num)
    Control A1x Z1 Sync1 Gen1
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ sscratch_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ sscratch_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ sscratch_spec_binding Drives Fits Logic.eq_refl).
   have B2 := step te q p s final (76551%num) (76552%num) (11487%num) (79009%num) (79008%num) (76666%num) (12037%num) (12036%num)
    Control A2x Z2 Sync2 Gen2
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpcfg0_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpcfg0_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpcfg0_spec_binding Drives Fits Logic.eq_refl).
   have B3 := step te q p s final (76549%num) (76550%num) (11485%num) (79044%num) (79043%num) (76665%num) (12035%num) (12034%num)
    Control A3x Z3 Sync3 Gen3
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpcfg1_dut_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpcfg1_delay_binding Drives Fits Logic.eq_refl)
    (drive choices phase [::] _ known s te initial raw final _ _ _ _ _ _ pmpcfg1_spec_binding Drives Fits Logic.eq_refl).
   exact (conj B0 (conj B1 (conj B2 B3))).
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
 have View := CSRPortWriteEvaluation.CSRPortWriteEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
 destruct resetting.
 - change (older = None) in Prior. subst older. unfold prev in Init.
   have [Current Initialized] := CSRPortHistory.CSRPortHistory.initialize choices phase None _ _ _ _ _ I Init.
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
End CSRPortSilentHistory.
