From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import CSRZero CSRPortCones CSRPortStep CSRPortCertificate CSRPortEvaluation
 UpdatedStatic ResetExecution CSRPortTrace.
Module CSRPortHistory.

(* Each quiet condition checks the six reference CSR decoder branches
   and the write enable of one DUT register. No store data is prescribed. *)
Definition quiet s :=
 CSRPortCones.CSRPortCones.mscratch_quiet s /\
 CSRPortCones.CSRPortCones.sscratch_quiet s /\
 CSRPortCones.CSRPortCones.pmpcfg0_quiet s /\
 CSRPortCones.CSRPortCones.pmpcfg1_quiet s.
Definition gates states :=
 match LoCircuit.LoCircuit.state_at [::] states with
 | Some state => quiet (LoCircuit.LoCircuit.current_values state)
 | None => False
 end.
Definition protocol choices inputs :=
 CSRPortTrace.CSRPortTrace.protocol gates choices (0%num) [::lo_module_0] inputs.

Definition ids s := CSRPortStep.CSRPortStep.mscratch_zero s /\ CSRPortStep.CSRPortStep.sscratch_zero s /\ CSRPortStep.CSRPortStep.pmpcfg0_zero s /\ CSRPortStep.CSRPortStep.pmpcfg1_zero s.
Definition checks (s : Store.t) :=
 Store.acc (10012%num) s = [::true] /\ Store.acc (9976%num) s = [::true] /\
 Store.acc (9972%num) s = [::true] /\ Store.acc (9970%num) s = [::true].
Definition invariant (_:LoFormalExpr.LoFormalExpr.formal_phase) states :=
 exists state, LoCircuit.LoCircuit.state_at [::] states = Some state /\
 ids (LoCircuit.LoCircuit.next_registers state) /\ checks (LoCircuit.LoCircuit.current_values state).
Lemma widths_cat te xs ys :
 CSRPortCones.CSRPortCones.widths te (xs ++ ys) -> CSRPortCones.CSRPortCones.widths te xs /\ CSRPortCones.CSRPortCones.widths te ys.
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
 have [A0 B0] := CSRPortStep.CSRPortStep.mscratch_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H0|exact I]) Init.
 have [A1 B1] := CSRPortStep.CSRPortStep.sscratch_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H1|exact I]) Init.
 have [A2 B2] := CSRPortStep.CSRPortStep.pmpcfg0_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H2|exact I]) Init.
 have [A3 B3] := CSRPortStep.CSRPortStep.pmpcfg1_initialize choices phase prev te s rs start initial
    ltac:(destruct prev; [destruct H as [H0 [H1 [H2 H3]]]; exact H3|exact I]) Init.
 exact (conj (conj A0 (conj A1 (conj A2 A3))) (conj B0 (conj B1 (conj B2 B3)))).
Qed.

Lemma cycle choices phase te start s initial final :
 CSRPortEvaluation.CSRPortEvaluation.view choices phase te start s ->
 ids start -> ids initial -> quiet s ->
 (final = initial \/ exists known raw,
  LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
   known s te initial = Some raw /\
  LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw = Some final) ->
 ids final /\ checks s.
Proof.
 move=> [Frame [W [E0 [E1 [E2 E3]]]]] [A0 [A1 [A2 A3]]] Reset [G0 [G1 [G2 G3]]] Run.
 have [Types Ws] := widths_cat te CSRPortCertificate.CSRPortCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRPortCones.CSRPortCones.mscratch_widths _ Ws.
 have [W1 Last] := widths_cat te CSRPortCones.CSRPortCones.sscratch_widths _ Rest.
 have [W2 W3] := widths_cat te CSRPortCones.CSRPortCones.pmpcfg0_widths _ Last.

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
 have H0 : CSRPortStep.CSRPortStep.mscratch_zero s.
 { unfold CSRPortStep.CSRPortStep.mscratch_zero.
   rewrite (Frame (76585%num) ltac:(by left)).
   rewrite (Frame (76586%num) ltac:(do 1 right; by left)).
   rewrite (Frame (11505%num) ltac:(do 8 right; by left)).
   exact A0. }
 have H1 : CSRPortStep.CSRPortStep.sscratch_zero s.
 { unfold CSRPortStep.CSRPortStep.sscratch_zero.
   rewrite (Frame (76555%num) ltac:(do 2 right; by left)).
   rewrite (Frame (76556%num) ltac:(do 3 right; by left)).
   rewrite (Frame (11077%num) ltac:(do 9 right; by left)).
   exact A1. }
 have H2 : CSRPortStep.CSRPortStep.pmpcfg0_zero s.
 { unfold CSRPortStep.CSRPortStep.pmpcfg0_zero.
   rewrite (Frame (76551%num) ltac:(do 4 right; by left)).
   rewrite (Frame (76552%num) ltac:(do 5 right; by left)).
   rewrite (Frame (11487%num) ltac:(do 10 right; by left)).
   exact A2. }
 have H3 : CSRPortStep.CSRPortStep.pmpcfg1_zero s.
 { unfold CSRPortStep.CSRPortStep.pmpcfg1_zero.
   rewrite (Frame (76549%num) ltac:(do 6 right; by left)).
   rewrite (Frame (76550%num) ltac:(do 7 right; by left)).
   rewrite (Frame (11485%num) ltac:(do 11 right; by left)).
   exact A3. }
 destruct Run as [->|[known [raw [Drives Fits]]]].
 - split; first exact Reset.
   have [P0 _] := CSRPortCones.CSRPortCones.mscratch_predicate_and_feedback choices phase te s E0 W0 G0 (conj T76585 (proj1 H0))
    (conj T76586 (proj1 (proj2 H0))) (conj T11505 (proj2 (proj2 H0))).
   have [P1 _] := CSRPortCones.CSRPortCones.sscratch_predicate_and_feedback choices phase te s E1 W1 G1 (conj T76555 (proj1 H1))
    (conj T76556 (proj1 (proj2 H1))) (conj T11077 (proj2 (proj2 H1))).
   have [P2 _] := CSRPortCones.CSRPortCones.pmpcfg0_predicate_and_feedback choices phase te s E2 W2 G2 (conj T76551 (proj1 H2))
    (conj T76552 (proj1 (proj2 H2))) (conj T11487 (proj2 (proj2 H2))).
   have [P3 _] := CSRPortCones.CSRPortCones.pmpcfg1_predicate_and_feedback choices phase te s E3 W3 G3 (conj T76549 (proj1 H3))
    (conj T76550 (proj1 (proj2 H3))) (conj T11485 (proj2 (proj2 H3))).
   exact (conj P0 (conj P1 (conj P2 P3))).
 -
   have [P0 B0] := CSRPortStep.CSRPortStep.mscratch_edge choices phase known s te initial raw final E0 W0 G0
    T76585 T76586 T11505 H0 Drives Fits.
   have [P1 B1] := CSRPortStep.CSRPortStep.sscratch_edge choices phase known s te initial raw final E1 W1 G1
    T76555 T76556 T11077 H1 Drives Fits.
   have [P2 B2] := CSRPortStep.CSRPortStep.pmpcfg0_edge choices phase known s te initial raw final E2 W2 G2
    T76551 T76552 T11487 H2 Drives Fits.
   have [P3 B3] := CSRPortStep.CSRPortStep.pmpcfg1_edge choices phase known s te initial raw final E3 W3 G3
    T76549 T76550 T11485 H3 Drives Fits.
   exact (conj (conj B0 (conj B1 (conj B2 B3))) (conj P0 (conj P1 (conj P2 P3)))).
Qed.

Lemma evaluation choices phase previous sample (resetting:bool) states :
 (match (if resetting then None else LoCircuit.LoCircuit.state_at [::] previous) with
  | None => True | Some p => ids (LoCircuit.LoCircuit.next_registers p) end) ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting =
 Some states -> gates states -> invariant phase states.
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
 have View := CSRPortEvaluation.CSRPortEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
 destruct resetting.
 - move: Run => [<-] Quiet. eexists. split; first reflexivity.
   exact (cycle choices phase te start s initial initial View Current Initialized Quiet (or_introl Logic.eq_refl)).
 - case Drives:(LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts
     (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) known s te initial) => [raw|] in Run; last discriminate.
   case Mem:(LoCircuit.LoCircuit.edge_memories lo_module_0_stmts known s
    (match prev with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
    (match prev with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)) => [[mm rd]|] in Run; last discriminate.
   case Fits:(LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw) => [final|] in Run; last discriminate.
   move: Run => [<-] Quiet. eexists. split; first reflexivity.
   apply (cycle choices phase te start s initial final View Current Initialized Quiet).
   right. exists known,raw. by split.
Qed.

Theorem run choices inputs result :
 generated_lo_run choices inputs = Some result -> protocol choices inputs ->
 invariant (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> H Protocol.
 have Original := ResetExecution.ResetExecution.generated_run_original choices inputs result H.
 apply (CSRPortTrace.CSRPortTrace.quiet_successful_run_inductive_invariant gates choices (0%num) [::lo_module_0]
   inputs result invariant); last exact Original.
 3: exact Protocol.
 - move=> sample states Init. exact (evaluation choices LoFormalExpr.LoFormalExpr.Initial [::] sample true states I Init).
 - move=> phase index prev sample next [state [Root [Before _]]] Run.
   apply (evaluation choices (LoFormalExpr.LoFormalExpr.Cycle index) prev sample false next); last exact Run.
   by rewrite Root.
Qed.
Print Assumptions run.
End CSRPortHistory.
