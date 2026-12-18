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
From NutFixed Require Import PCRegisterCapture CSRPortReserved CSRPortStatusFields CSRPortStatusSources.
Import CSRPortArithmetic.CSRPortArithmetic CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortReserved.CSRPortReserved CSRPortStatusFields.CSRPortStatusFields CSRPortStatusSourceCones.
From NutFixed Require Import CSRPortLocal CSRPortStatusPacked CSRPortStatusUpdates CSRPortStatusReturns CSRPortStatusDecoded CSRPortStatusImmediate.
Module CSRPortStatusMasks.
Import CSRPortStatusPacked.CSRPortStatusPacked CSRPortStatusUpdates.CSRPortStatusUpdates
 CSRPortStatusReturns.CSRPortStatusReturns CSRPortStatusDecoded.CSRPortStatusDecoded CSRPortStatusImmediate.CSRPortStatusImmediate.
Lemma split_nodes choices phase te s xs ys :
 equations choices phase te s (xs ++ ys) ->
 equations choices phase te s xs /\ equations choices phase te s ys.
Proof.
 elim: xs => [|x tl IH] H; first exact (conj I H).
 destruct H as [Hi Ht]. have [A B] := IH Ht. exact (conj (conj Hi A) B).
Qed.
Definition effects (s:Store.t) :=
 (Store.acc (41712%num) s) = incoming (active s (19320%num)) (Store.acc (19164%num) s) (Store.acc (21061%num) s) /\
 (Store.acc (41719%num) s) = recompute (referenceS (Store.acc (21061%num) s) (Store.acc (30765%num) s)) /\
 (Store.acc (41720%num) s) = recompute (referenceM (Store.acc (21061%num) s) (Store.acc (30765%num) s)) /\
 (Store.acc (41727%num) s) = recompute (referenceS (Store.acc (21061%num) s) (Store.acc (30761%num) s)) /\
 (Store.acc (41728%num) s) = recompute (referenceM (Store.acc (21061%num) s) (Store.acc (30761%num) s)) /\
 (Store.acc (41734%num) s) = recompute (referenceS (Store.acc (21061%num) s) (Store.acc (30757%num) s)) /\
 (Store.acc (41735%num) s) = recompute (referenceM (Store.acc (21061%num) s) (Store.acc (30757%num) s)) /\
 (Store.acc (41742%num) s) = recompute (referenceS (Store.acc (21061%num) s) (Store.acc (30753%num) s)) /\
 (Store.acc (41743%num) s) = recompute (referenceM (Store.acc (21061%num) s) (Store.acc (30753%num) s)) /\
 (Store.acc (41750%num) s) = recompute (referenceS (Store.acc (21061%num) s) (Store.acc (30749%num) s)) /\
 (Store.acc (41751%num) s) = recompute (referenceM (Store.acc (21061%num) s) (Store.acc (30749%num) s)) /\
 (Store.acc (41757%num) s) = recompute (referenceS (Store.acc (21061%num) s) (Store.acc (30773%num) s)) /\
 (Store.acc (43401%num) s) = recompute (referenceM (Store.acc (21061%num) s) (Store.acc (30773%num) s)) /\
 (Store.acc (45130%num) s) = mret (Store.acc (21061%num) s) /\
 (Store.acc (45356%num) s) = supervisor_ret (active s (45354%num)) (Store.acc (21061%num) s) /\
 (Store.acc (77894%num) s) = incoming (active s (77999%num)) (Store.acc (76658%num) s) (Store.acc (76599%num) s) /\
 (Store.acc (78032%num) s) = uret (Store.acc (76599%num) s) /\
 (Store.acc (78133%num) s) = sret (Store.acc (76599%num) s) /\
 (Store.acc (78235%num) s) = mret (Store.acc (76599%num) s) /\
 (Store.acc (79104%num) s) = recompute (writeM (Store.acc (76599%num) s) (Store.acc (78921%num) s)) /\
 (Store.acc (79160%num) s) = recompute (writeS (Store.acc (76599%num) s) (Store.acc (78921%num) s)) /\
 (Store.acc (19746%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256))) /\
 (Store.acc (20460%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768))) /\
 (Store.acc (22078%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256))) /\
 (Store.acc (22792%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768))) /\
 (Store.acc (24240%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256))) /\
 (Store.acc (24954%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768))) /\
 (Store.acc (26445%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256))) /\
 (Store.acc (27159%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768))) /\
 (Store.acc (28615%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256))) /\
 (Store.acc (29329%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768))) /\
 (Store.acc (31552%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 256))) /\
 (Store.acc (41709%num) s) = (run_binop (Bcomp Beq) 12 12 (Store.acc (19671%num) s) (literal 12 (from_nat 12 768))) /\
 (Store.acc (79105%num) s) = (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 10 (Store.acc (78898%num) s) (literal 10 (from_nat 10 768)))) /\
 (Store.acc (79161%num) s) = (run_binop Band 1 1 (Store.acc (79019%num) s) (run_binop (Bcomp Beq) 12 9 (Store.acc (78898%num) s) (literal 9 (from_nat 9 256)))).
Lemma projections choices phase te s :
 equations choices phase te s sstatus_slice ->
 equations choices phase te s mstatus_slice ->
 widths te sstatus_widths -> shape s -> effects s.
Proof.
 move=> E F T [W76587 W76646].

 destruct T as [T19164 T].
 destruct T as [T21061 T].
 destruct T as [T76587 T].
 destruct T as [T78909 T].
 destruct T as [T30773 T].
 destruct T as [T30765 T].
 destruct T as [T30761 T].
 destruct T as [T30757 T].
 destruct T as [T30753 T].
 destruct T as [T30749 T].
 destruct T as [T76646 T].
 destruct T as [T19671 T].
 destruct T as [T78886 T].
 destruct T as [T79007 T].
 destruct T as [T19145 T].
 destruct E as [E19746 E].
 destruct E as [E20460 E].
 destruct E as [E22078 E].
 destruct E as [E22792 E].
 destruct E as [E24240 E].
 destruct E as [E24954 E].
 destruct E as [E26445 E].
 destruct E as [E27159 E].
 destruct E as [E28615 E].
 destruct E as [E29329 E].
 destruct E as [E31552 E].
 destruct E as [E41709 E].
 destruct E as [E79093 E].
 destruct E as [E79104 E].
 destruct E as [E79149 E].
 destruct E as [E79160 E].
 destruct E as [E19164 E].
 destruct E as [E21061 E].
 destruct E as [E78909 E].
 destruct E as [E30773 E].
 destruct E as [E30765 E].
 destruct E as [E30761 E].
 destruct E as [E30757 E].
 destruct E as [E30753 E].
 destruct E as [E30749 E].
 have W19164 := shaped choices phase te s (19164%num) _ 2 E19164 T19164.
 have W21061 := shaped choices phase te s (21061%num) _ 64 E21061 T21061.
 have W78909 := shaped choices phase te s (78921%num) _ 64 E78909 T78909.
 have W30773 := shaped choices phase te s (30773%num) _ 64 E30773 T30773.
 have W30765 := shaped choices phase te s (30765%num) _ 64 E30765 T30765.
 have W30761 := shaped choices phase te s (30761%num) _ 64 E30761 T30761.
 have W30757 := shaped choices phase te s (30757%num) _ 64 E30757 T30757.
 have W30753 := shaped choices phase te s (30753%num) _ 64 E30753 T30753.
 have W30749 := shaped choices phase te s (30749%num) _ 64 E30749 T30749.
 have Ready : widths_ready te s := (conj T19164 (conj T21061 (conj T76587 (conj T78909 (conj T30773 (conj T30765 (conj T30761 (conj T30757 (conj T30753 (conj T30749 (conj T76646 (conj W19164 (conj W21061 (conj W76587 (conj W78909 (conj W30773 (conj W30765 (conj W30761 (conj W30757 (conj W30753 (conj W30749 W76646))))))))))))))))))))).
 have A19746 := CSRPortDecode.CSRPortDecode.right choices phase te s (19746%num) (19671%num) 12 12 (from_nat 12 256) (Bcomp Beq) E19746 T19671.
 have A20460 := CSRPortDecode.CSRPortDecode.right choices phase te s (20460%num) (19671%num) 12 12 (from_nat 12 768) (Bcomp Beq) E20460 T19671.
 have A22078 := CSRPortDecode.CSRPortDecode.right choices phase te s (22078%num) (19671%num) 12 12 (from_nat 12 256) (Bcomp Beq) E22078 T19671.
 have A22792 := CSRPortDecode.CSRPortDecode.right choices phase te s (22792%num) (19671%num) 12 12 (from_nat 12 768) (Bcomp Beq) E22792 T19671.
 have A24240 := CSRPortDecode.CSRPortDecode.right choices phase te s (24240%num) (19671%num) 12 12 (from_nat 12 256) (Bcomp Beq) E24240 T19671.
 have A24954 := CSRPortDecode.CSRPortDecode.right choices phase te s (24954%num) (19671%num) 12 12 (from_nat 12 768) (Bcomp Beq) E24954 T19671.
 have A26445 := CSRPortDecode.CSRPortDecode.right choices phase te s (26445%num) (19671%num) 12 12 (from_nat 12 256) (Bcomp Beq) E26445 T19671.
 have A27159 := CSRPortDecode.CSRPortDecode.right choices phase te s (27159%num) (19671%num) 12 12 (from_nat 12 768) (Bcomp Beq) E27159 T19671.
 have A28615 := CSRPortDecode.CSRPortDecode.right choices phase te s (28615%num) (19671%num) 12 12 (from_nat 12 256) (Bcomp Beq) E28615 T19671.
 have A29329 := CSRPortDecode.CSRPortDecode.right choices phase te s (29329%num) (19671%num) 12 12 (from_nat 12 768) (Bcomp Beq) E29329 T19671.
 have A31552 := CSRPortDecode.CSRPortDecode.right choices phase te s (31552%num) (19671%num) 12 12 (from_nat 12 256) (Bcomp Beq) E31552 T19671.
 have A41709 := CSRPortDecode.CSRPortDecode.right choices phase te s (41709%num) (19671%num) 12 12 (from_nat 12 768) (Bcomp Beq) E41709 T19671.
 have A79104 := CSRPortDecode.CSRPortDecode.right choices phase te s (79116%num) (78898%num) 12 10 (from_nat 10 768) (Bcomp Beq) E79104 T78886.
 have A79160 := CSRPortDecode.CSRPortDecode.right choices phase te s (79172%num) (78898%num) 12 9 (from_nat 9 256) (Bcomp Beq) E79160 T78886.
 have G79093 := CSRPortDecode.CSRPortDecode.gate choices phase te s (79105%num) (79019%num) (79116%num) E79093 T79007 (proj1 E79104).
 rewrite A79104 in G79093.
 have G79149 := CSRPortDecode.CSRPortDecode.gate choices phase te s (79161%num) (79019%num) (79172%num) E79149 T79007 (proj1 E79160).
 rewrite A79160 in G79149.
 have [Cone41712 Rem41712] := split_nodes choices phase te s nodes41712 (nodes41719 ++ nodes41720 ++ nodes41727 ++ nodes41728 ++ nodes41734 ++ nodes41735 ++ nodes41742 ++ nodes41743 ++ nodes41750) E.
 have P41712 := eval41712 choices phase te s Ready Cone41712.
 have [Cone41719 Rem41719] := split_nodes choices phase te s nodes41719 (nodes41720 ++ nodes41727 ++ nodes41728 ++ nodes41734 ++ nodes41735 ++ nodes41742 ++ nodes41743 ++ nodes41750) Rem41712.
 have P41719 := eval41719 choices phase te s Ready Cone41719.
 have [Cone41720 Rem41720] := split_nodes choices phase te s nodes41720 (nodes41727 ++ nodes41728 ++ nodes41734 ++ nodes41735 ++ nodes41742 ++ nodes41743 ++ nodes41750) Rem41719.
 have P41720 := eval41720 choices phase te s Ready Cone41720.
 have [Cone41727 Rem41727] := split_nodes choices phase te s nodes41727 (nodes41728 ++ nodes41734 ++ nodes41735 ++ nodes41742 ++ nodes41743 ++ nodes41750) Rem41720.
 have P41727 := eval41727 choices phase te s Ready Cone41727.
 have [Cone41728 Rem41728] := split_nodes choices phase te s nodes41728 (nodes41734 ++ nodes41735 ++ nodes41742 ++ nodes41743 ++ nodes41750) Rem41727.
 have P41728 := eval41728 choices phase te s Ready Cone41728.
 have [Cone41734 Rem41734] := split_nodes choices phase te s nodes41734 (nodes41735 ++ nodes41742 ++ nodes41743 ++ nodes41750) Rem41728.
 have P41734 := eval41734 choices phase te s Ready Cone41734.
 have [Cone41735 Rem41735] := split_nodes choices phase te s nodes41735 (nodes41742 ++ nodes41743 ++ nodes41750) Rem41734.
 have P41735 := eval41735 choices phase te s Ready Cone41735.
 have [Cone41742 Rem41742] := split_nodes choices phase te s nodes41742 (nodes41743 ++ nodes41750) Rem41735.
 have P41742 := eval41742 choices phase te s Ready Cone41742.
 have [Cone41743 Rem41743] := split_nodes choices phase te s nodes41743 (nodes41750) Rem41742.
 have P41743 := eval41743 choices phase te s Ready Cone41743.
 have P41750 := eval41750 choices phase te s Ready Rem41743.
 have [Cone41751 Rem41751] := split_nodes choices phase te s nodes41751 (nodes41757 ++ nodes43401 ++ nodes45130 ++ nodes45356 ++ nodes77882 ++ nodes78020 ++ nodes78121 ++ nodes78223 ++ nodes79092 ++ nodes79148) F.
 have P41751 := eval41751 choices phase te s Ready Cone41751.
 have [Cone41757 Rem41757] := split_nodes choices phase te s nodes41757 (nodes43401 ++ nodes45130 ++ nodes45356 ++ nodes77882 ++ nodes78020 ++ nodes78121 ++ nodes78223 ++ nodes79092 ++ nodes79148) Rem41751.
 have P41757 := eval41757 choices phase te s Ready Cone41757.
 have [Cone43401 Rem43401] := split_nodes choices phase te s nodes43401 (nodes45130 ++ nodes45356 ++ nodes77882 ++ nodes78020 ++ nodes78121 ++ nodes78223 ++ nodes79092 ++ nodes79148) Rem41757.
 have P43401 := eval43401 choices phase te s Ready Cone43401.
 have [Cone45130 Rem45130] := split_nodes choices phase te s nodes45130 (nodes45356 ++ nodes77882 ++ nodes78020 ++ nodes78121 ++ nodes78223 ++ nodes79092 ++ nodes79148) Rem43401.
 have P45130 := eval45130 choices phase te s Ready Cone45130.
 have [Cone45356 Rem45356] := split_nodes choices phase te s nodes45356 (nodes77882 ++ nodes78020 ++ nodes78121 ++ nodes78223 ++ nodes79092 ++ nodes79148) Rem45130.
 have P45356 := eval45356 choices phase te s Ready Cone45356.
 have [Cone77882 Rem77882] := split_nodes choices phase te s nodes77882 (nodes78020 ++ nodes78121 ++ nodes78223 ++ nodes79092 ++ nodes79148) Rem45356.
 have P77882 := eval77882 choices phase te s Ready Cone77882.
 have [Cone78020 Rem78020] := split_nodes choices phase te s nodes78020 (nodes78121 ++ nodes78223 ++ nodes79092 ++ nodes79148) Rem77882.
 have P78020 := eval78020 choices phase te s Ready Cone78020.
 have [Cone78121 Rem78121] := split_nodes choices phase te s nodes78121 (nodes78223 ++ nodes79092 ++ nodes79148) Rem78020.
 have P78121 := eval78121 choices phase te s Ready Cone78121.
 have [Cone78223 Rem78223] := split_nodes choices phase te s nodes78223 (nodes79092 ++ nodes79148) Rem78121.
 have P78223 := eval78223 choices phase te s Ready Cone78223.
 have [Cone79092 Rem79092] := split_nodes choices phase te s nodes79092 (nodes79148) Rem78223.
 have P79092 := eval79092 choices phase te s Ready Cone79092.
 have P79148 := eval79148 choices phase te s Ready Rem79092.
 exact (conj P41712 (conj P41719 (conj P41720 (conj P41727 (conj P41728 (conj P41734 (conj P41735 (conj P41742 (conj P41743 (conj P41750 (conj P41751 (conj P41757 (conj P43401 (conj P45130 (conj P45356 (conj P77882 (conj P78020 (conj P78121 (conj P78223 (conj P79092 (conj P79148 (conj A19746 (conj A20460 (conj A22078 (conj A22792 (conj A24240 (conj A24954 (conj A26445 (conj A27159 (conj A28615 (conj A29329 (conj A31552 (conj A41709 (conj G79093 G79149)))))))))))))))))))))))))))))))))).
Qed.
End CSRPortStatusMasks.
Module CSRPortStatusLocal.
Import CSRPortALU.CSRPortALU CSRPortStatusMasks.
Definition facts (s : Store.t) :=
 operands s /\ (CSRPortStatusPacked.shape s -> effects s).
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma widths_cat te xs ys :
 CSRPortStatusSourceCones.widths te (xs ++ ys) -> CSRPortStatusSourceCones.widths te xs /\ CSRPortStatusSourceCones.widths te ys.
Proof.
 elim: xs => [|[i w] tl IH] H; first exact (conj I H).
 destruct H as [Hi Ht]. have [A B] := IH Ht. exact (conj (conj Hi A) B).
Qed.
Lemma settled choices phase te start s :
 CSRPortStatusSourceEvaluation.view choices phase te start s -> operands s -> facts s.
Proof.
 move=> [_ [W [E0 E1]]] Common.
 have [Types Ws] := widths_cat te CSRPortStatusSourceCertificate.reg_widths _ W.
 have [W0 Rest] := widths_cat te CSRPortStatusSourceCones.sstatus_widths _ Ws.
 exact (conj Common (projections choices phase te s E0 E1 W0)).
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
 move=> Eval. have Shared := CSRPortLocal.CSRPortLocal.evaluation choices phase previous sample resetting states Eval. move: Eval.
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
 have View := CSRPortStatusSourceEvaluation.settled choices phase _ _ _ _ _ _ _ _ _ _ _ _ Valid Settle.
 destruct resetting.
 - move: Run Shared => [<-] Shared. exact (settled choices phase te start s View (proj1 Shared)).
 - case Drives:(LoFormalCircuit.LoFormalCircuit.register_drives choices phase [::] lo_module_0_stmts
     (LoCircuit.LoCircuit.reg_ids lo_module_0_stmts) known s te initial) => [raw|] in Run; last discriminate.
   case Mem:(LoCircuit.LoCircuit.edge_memories lo_module_0_stmts known s
    (match prev with Some p => LoCircuit.LoCircuit.next_memories p | None => LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)
    (match prev with Some p => LoCircuit.LoCircuit.next_reads p | None => Store.empty end)) => [[mm rd]|] in Run; last discriminate.
   case Fits:(LoFormalCircuit.LoFormalCircuit.reset_and_fit choices phase [::] lo_module_0_stmts known s te raw) => [final|] in Run; last discriminate.
   move: Run Shared => [<-] Shared. exact (settled choices phase te start s View (proj1 Shared)).
Qed.
Print Assumptions evaluation.
End CSRPortStatusLocal.
