From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import IBFHistory.
From NutFixed Require Import CSRZero CSRIdCones CSRIdStep CSRIdCertificate CSRIdEvaluation
 UpdatedStatic ResetExecution.
Module CSRIdHistory.

Definition ids s := CSRIdStep.CSRIdStep.mhartid_zero s /\ CSRIdStep.CSRIdStep.mimpid_zero s /\ CSRIdStep.CSRIdStep.marchid_zero s /\ CSRIdStep.CSRIdStep.mvendorid_zero s.
Definition checks (s : Store.t) :=
 Store.acc (10016%num) s = [::true] /\ Store.acc (10018%num) s = [::true] /\
 Store.acc (10020%num) s = [::true] /\ Store.acc (10022%num) s = [::true].
Definition invariant (_:LoFormalExpr.LoFormalExpr.formal_phase) states :=
 exists state, LoCircuit.LoCircuit.state_at [::] states = Some state /\
 ids (LoCircuit.LoCircuit.next_registers state) /\ checks (LoCircuit.LoCircuit.current_values state).
Lemma widths_cat te xs ys :
 CSRIdCones.CSRIdCones.widths te (xs ++ ys) -> CSRIdCones.CSRIdCones.widths te xs /\ CSRIdCones.CSRIdCones.widths te ys.
Proof.
 elim: xs => [|[i w] tl IH] H; first exact (conj I H).
 destruct H as [Hi Ht]. have [A B] := IH Ht. exact (conj (conj Hi A) B).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma initialize choices phase prev te s rs start initial :
 (match prev with None => True | Some p => ids (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts prev te s rs = Some (start,initial) ->
 ids start /\ ids initial.
Proof.
 move=> H Init.
 have [A0 B0] := CSRIdStep.CSRIdStep.mhartid_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H0|exact I]) Init.
 have [A1 B1] := CSRIdStep.CSRIdStep.mimpid_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H1|exact I]) Init.
 have [A2 B2] := CSRIdStep.CSRIdStep.marchid_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H2|exact I]) Init.
 have [A3 B3] := CSRIdStep.CSRIdStep.mvendorid_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H3|exact I]) Init.
 exact (conj (conj A0 (conj A1 (conj A2 A3))) (conj B0 (conj B1 (conj B2 B3)))).
Qed.

Lemma cycle choices phase te start s initial final :
 CSRIdEvaluation.CSRIdEvaluation.view choices phase te start s ->
 ids start -> ids initial ->
 (final = initial \/ exists known raw,
  LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
   known s te initial = Some raw /\
  LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final) ->
 ids final /\ checks s.
Proof.
 move=> [Frame [W [E0 [E1 [E2 E3]]]]] [A0 [A1 [A2 A3]]] Reset Run.
 have [Types Ws] := widths_cat te CSRIdCertificate.CSRIdCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRIdCones.CSRIdCones.mhartid_widths _ Ws.
 have [W1 Last] := widths_cat te CSRIdCones.CSRIdCones.mimpid_widths _ Rest.
 have [W2 W3] := widths_cat te CSRIdCones.CSRIdCones.marchid_widths _ Last.

 destruct Types as [T76589 Types].
 destruct Types as [T76590 Types].
 destruct Types as [T76591 Types].
 destruct Types as [T76592 Types].
 destruct Types as [T76593 Types].
 destruct Types as [T76594 Types].
 destruct Types as [T76595 Types].
 destruct Types as [T76596 Types].
 destruct Types as [T11527 Types].
 destruct Types as [T11529 Types].
 destruct Types as [T11531 Types].
 destruct Types as [T11533 Types].
 have H0 : CSRIdStep.CSRIdStep.mhartid_zero s.
 { unfold CSRIdStep.CSRIdStep.mhartid_zero.
   rewrite (Frame (76601%num) ltac:(by left)).
   rewrite (Frame (76602%num) ltac:(do 1 right; by left)).
   rewrite (Frame (11527%num) ltac:(do 8 right; by left)).
   exact A0. }
 have H1 : CSRIdStep.CSRIdStep.mimpid_zero s.
 { unfold CSRIdStep.CSRIdStep.mimpid_zero.
   rewrite (Frame (76603%num) ltac:(do 2 right; by left)).
   rewrite (Frame (76604%num) ltac:(do 3 right; by left)).
   rewrite (Frame (11529%num) ltac:(do 9 right; by left)).
   exact A1. }
 have H2 : CSRIdStep.CSRIdStep.marchid_zero s.
 { unfold CSRIdStep.CSRIdStep.marchid_zero.
   rewrite (Frame (76605%num) ltac:(do 4 right; by left)).
   rewrite (Frame (76606%num) ltac:(do 5 right; by left)).
   rewrite (Frame (11531%num) ltac:(do 10 right; by left)).
   exact A2. }
 have H3 : CSRIdStep.CSRIdStep.mvendorid_zero s.
 { unfold CSRIdStep.CSRIdStep.mvendorid_zero.
   rewrite (Frame (76607%num) ltac:(do 6 right; by left)).
   rewrite (Frame (76608%num) ltac:(do 7 right; by left)).
   rewrite (Frame (11533%num) ltac:(do 11 right; by left)).
   exact A3. }
 destruct Run as [->|[known [raw [Drives Fits]]]].
 - split; first exact Reset.
   have [P0 _] := CSRIdCones.CSRIdCones.mhartid_predicate_and_feedback choices phase te s E0 W0
    (conj T76590 (proj1 (proj2 H0))) (conj T11527 (proj2 (proj2 H0))).
   have [P1 _] := CSRIdCones.CSRIdCones.mimpid_predicate_and_feedback choices phase te s E1 W1
    (conj T76592 (proj1 (proj2 H1))) (conj T11529 (proj2 (proj2 H1))).
   have [P2 _] := CSRIdCones.CSRIdCones.marchid_predicate_and_feedback choices phase te s E2 W2
    (conj T76594 (proj1 (proj2 H2))) (conj T11531 (proj2 (proj2 H2))).
   have [P3 _] := CSRIdCones.CSRIdCones.mvendorid_predicate_and_feedback choices phase te s E3 W3
    (conj T76596 (proj1 (proj2 H3))) (conj T11533 (proj2 (proj2 H3))).
   exact (conj P0 (conj P1 (conj P2 P3))).
 -
   have [P0 B0] := CSRIdStep.CSRIdStep.mhartid_edge choices phase known s te initial raw final E0 W0
    T76589 T76590 T11527 H0 Drives Fits.
   have [P1 B1] := CSRIdStep.CSRIdStep.mimpid_edge choices phase known s te initial raw final E1 W1
    T76591 T76592 T11529 H1 Drives Fits.
   have [P2 B2] := CSRIdStep.CSRIdStep.marchid_edge choices phase known s te initial raw final E2 W2
    T76593 T76594 T11531 H2 Drives Fits.
   have [P3 B3] := CSRIdStep.CSRIdStep.mvendorid_edge choices phase known s te initial raw final E3 W3
    T76595 T76596 T11533 H3 Drives Fits.
   exact (conj (conj B0 (conj B1 (conj B2 B3))) (conj P0 (conj P1 (conj P2 P3)))).
Qed.

Lemma evaluation choices phase previous sample (resetting:bool) states :
 (match (if resetting then None else LoCircuit.LoCircuit.state_at [::] previous) with
  | None => True | Some p => ids (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting =
 Some states -> invariant phase states.
Proof.
 move=> Prior.
 cbn [LoFormalCircuit.LoFormalCircuit.eval_module]. rewrite nutcore_top_lookup. move=> Run.
 case Guard:(all (fun p=>LoCircuit.LoCircuit.explicit (LoCircuit.LoCircuit.port_type p)) lo_module_0_ports && all LoCircuit.LoCircuit.supported lo_module_0_stmts &&
 uniq (map LoCircuit.LoCircuit.port_id lo_module_0_ports ++ flatten (map LoCircuit.LoCircuit.declared lo_module_0_stmts)) &&
 uniq (flatten (map LoCircuit.LoCircuit.drivers lo_module_0_stmts)) && LoCircuit.LoCircuit.valid_sample lo_module_0_ports sample) in Run; last discriminate.
 have /andP[_ Valid] := Guard.
 set prev := (if resetting then None else LoCircuit.LoCircuit.state_at [::] previous) in Run Prior.
 case Init:(LoFormalCircuit.LoFormalCircuit.initialize_regs choices phase [::] lo_module_0_stmts prev
 (LoFirrtl.upd_typenv_fports (filter LoCircuit.LoCircuit.is_input lo_module_0_ports) (TE.empty _))
 (LoCircuit.LoCircuit.input_store sample) Store.empty) => [[start initial]|] in Run; last discriminate.
 have [Current Initialized] := initialize choices phase prev _ _ _ _ _ Prior Init.
 case Settle:(LoFormalCircuit.LoFormalCircuit.settle choices phase [::] [::lo_module_0]
 (match prev with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
 (match prev with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)
 (fun child path inputs => LoFormalCircuit.LoFormalCircuit.eval_module choices phase 0 [::lo_module_0] child path previous inputs resetting)
 (size (LoCircuit.LoCircuit.pending lo_module_0_stmts)) (LoCircuit.LoCircuit.pending lo_module_0_stmts)
 (map fst sample ++ LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) start
 (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) [::]) => [[[[s te] known] kids]|] in Run; last discriminate.
 case Outputs:(LoCircuit.LoCircuit.all_known (map LoCircuit.LoCircuit.port_id (filter (fun q=>~~ LoCircuit.LoCircuit.is_input q) lo_module_0_ports)) known) in Run; last discriminate.
 have View := CSRIdEvaluation.CSRIdEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
 destruct resetting.
 - move: Run => [<-]. eexists. split; first reflexivity.
   exact (cycle choices phase te start s initial initial View Current Initialized (or_introl Logic.eq_refl)).
 - case Drives:(LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts
     (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) known s te initial) => [raw|] in Run; last discriminate.
   case Mem:(LoCircuit.LoCircuit.edge_memories lo_module_0_stmts known s
    (match prev with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
    (match prev with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)) => [[mm rd]|] in Run; last discriminate.
   case Fits:(LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw) => [final|] in Run; last discriminate.
   move: Run => [<-]. eexists. split; first reflexivity.
   apply (cycle choices phase te start s initial final View Current Initialized).
   right. exists known,raw. by split.
Qed.

Theorem run choices inputs result :
 generated_lo_run choices inputs = Some result ->
 invariant (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> H.
 have Original := ResetExecution.ResetExecution.generated_run_original choices inputs result H.
 apply (ibf_successful_run_inductive_invariant choices (0%num) [::lo_module_0]
   inputs result invariant); last exact Original.
 - move=> sample states Init. exact (evaluation choices LoFormalExpr.LoFormalExpr.Initial [::] sample true states I Init).
 - move=> phase index prev sample next [state [Root [Before _]]] Run.
   apply (evaluation choices (LoFormalExpr.LoFormalExpr.Cycle index) prev sample false next); last exact Run.
   by rewrite Root.
Qed.
Print Assumptions run.
End CSRIdHistory.
