From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import CSRPortSourceCones CSRPortSourceCertificate CSRPortSourceEvaluation
 CSRPortALU CSRPortMasks UpdatedStatic.
Import CSRPortALU.CSRPortALU CSRPortMasks.CSRPortMasks.
Module CSRPortLocal.
Definition facts (s : Store.t) :=
 operands s /\ mscratch_effects s /\ sscratch_effects s /\ pmpcfg0_effects s /\ pmpcfg1_effects s.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma widths_cat te xs ys :
 CSRPortSourceCones.CSRPortSourceCones.widths te (xs ++ ys) -> CSRPortSourceCones.CSRPortSourceCones.widths te xs /\ CSRPortSourceCones.CSRPortSourceCones.widths te ys.
Proof.
 elim: xs => [|[i w] tl IH] H; first exact (conj I H).
 destruct H as [Hi Ht]. have [A B] := IH Ht. exact (conj (conj Hi A) B).
Qed.
Lemma settled choices phase te start s :
 CSRPortSourceEvaluation.CSRPortSourceEvaluation.view choices phase te start s -> facts s.
Proof.
 move=> [_ [W [E0 [E1 [E2 E3]]]]].
 have [Types Ws] := widths_cat te CSRPortSourceCertificate.CSRPortSourceCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRPortSourceCones.CSRPortSourceCones.mscratch_widths _ Ws.
 have [W1 Last] := widths_cat te CSRPortSourceCones.CSRPortSourceCones.sscratch_widths _ Rest.
 have [W2 W3] := widths_cat te CSRPortSourceCones.CSRPortSourceCones.pmpcfg0_widths _ Last.

 exact (conj (extracted choices phase te s E0 W0)
  (conj (mscratch_masks choices phase te s E0 W0)
  (conj (sscratch_masks choices phase te s E1 W1)
  (conj (pmpcfg0_masks choices phase te s E2 W2)
        (pmpcfg1_masks choices phase te s E3 W3))))).
Qed.
Definition good states :=
 match LoCircuit.LoCircuit.state_at [::] states with
 | Some state => facts (LoCircuit.LoCircuit.current_values state)
 | None => False
 end.
Lemma evaluation choices phase previous sample resetting states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample resetting = Some states ->
 good states.
Proof.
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
 have View := CSRPortSourceEvaluation.CSRPortSourceEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
 destruct resetting.
 - move: Run => [<-]. exact (settled choices phase te start s View).
 - case Drives:(LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts
     (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) known s te initial) => [raw|] in Run; last discriminate.
   case Mem:(LoCircuit.LoCircuit.edge_memories lo_module_0_stmts known s
    (match prev with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
    (match prev with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)) => [[mm rd]|] in Run; last discriminate.
   case Fits:(LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw) => [final|] in Run; last discriminate.
   move: Run => [<-]. exact (settled choices phase te start s View).
Qed.
Print Assumptions evaluation.
End CSRPortLocal.
