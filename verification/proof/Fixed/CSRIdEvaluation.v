From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs.
From NutFixed Require Import CSRZero CSRTypePath CSRIdCones CSRIdCertificate UpdatedStatic.

Module CSRIdEvaluation.

Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env CSRIdCertificate.CSRIdCertificate.type_slice CSRIdCertificate.CSRIdCertificate.leaves CSRIdCertificate.CSRIdCertificate.required CSRIdCertificate.CSRIdCertificate.positions CSRIdCertificate.CSRIdCertificate.regs CSRTypePath.CSRTypePath.infer CSRTypePath.CSRTypePath.outputs.
Lemma member st : List.In st CSRIdCertificate.CSRIdCertificate.statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> H. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -CSRIdCertificate.CSRIdCertificate.actual_positions in H.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts CSRIdCertificate.CSRIdCertificate.positions); last exact H.
   move=> i Hi. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRIdCertificate.CSRIdCertificate.actual_bounds Hi).
 - have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRIdCertificate.CSRIdCertificate.support H.
   destruct st; try discriminate OK; [reflexivity|exact OK].
Qed.

Lemma widths_sound te :
 (forall v e, List.In (@Snode VarOrder.T v e) CSRIdCertificate.CSRIdCertificate.type_slice -> TE.vtyp v te = LoFirrtl.type_of_fexpr e te) ->
 CSRTypePath.CSRTypePath.agrees CSRIdCertificate.CSRIdCertificate.leaves te CSRIdCertificate.CSRIdCertificate.initial ->
 CSRIdCones.CSRIdCones.widths te CSRIdCertificate.CSRIdCertificate.required.
Proof.
 move=> Nodes A.
 have Ag := CSRTypePath.CSRTypePath.infer_sound te CSRIdCertificate.CSRIdCertificate.type_slice CSRIdCertificate.CSRIdCertificate.leaves CSRIdCertificate.CSRIdCertificate.initial Nodes CSRIdCertificate.CSRIdCertificate.type_ready A.
 have Width i w : List.In (i,w) CSRIdCertificate.CSRIdCertificate.required -> TE.vtyp i te = Fuint w.
 { move=> M.
   have Av := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRIdCertificate.CSRIdCertificate.type_available M.
   have Verified := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRIdCertificate.CSRIdCertificate.type_verified M.
   rewrite (Ag i (CSRTypePath.CSRTypePath.available _ _ Av)). exact (eqP Verified). }
 move: Width. generalize CSRIdCertificate.CSRIdCertificate.required. elim=> [|[i w] tl IH] Width; first exact I.
 split; first by apply Width; left. apply IH. move=> x t H. apply Width. by right.
Qed.

Lemma equations_sound choices phase te s ss :
 (forall st, List.In st ss -> CSRZero.CSRZero.equation choices phase [::] te s st) ->
 CSRIdCones.CSRIdCones.equations choices phase te s ss.
Proof.
 elim: ss => [|h t IH] Eq; first exact I.
 split; first by apply Eq; left. apply IH. move=> st M. apply Eq. by right.
Qed.

Definition view choices phase te old s :=
 (forall i, List.In i CSRIdCertificate.CSRIdCertificate.regs -> Store.acc i s = Store.acc i old) /\
 CSRIdCones.CSRIdCones.widths te CSRIdCertificate.CSRIdCertificate.required /\
 CSRIdCones.CSRIdCones.equations choices phase te s CSRIdCones.CSRIdCones.mhartid_slice /\
 CSRIdCones.CSRIdCones.equations choices phase te s CSRIdCones.CSRIdCones.mimpid_slice /\
 CSRIdCones.CSRIdCones.equations choices phase te s CSRIdCones.CSRIdCones.marchid_slice /\
 CSRIdCones.CSRIdCones.equations choices phase te s CSRIdCones.CSRIdCones.mvendorid_slice.

Lemma type_congruence id before after : TE.find id before = TE.find id after -> TE.vtyp id before = TE.vtyp id after.
Proof. unfold TE.vtyp. move=> Eq. by rewrite Eq. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Strategy -100 [nut_pending nut_initial_known].
Theorem settled choices phase modules memories reads child fuel sample start children s te known kids :
 LoCircuit.LoCircuit.valid_sample lo_module_0_ports sample = true ->
 LoFormalCircuit.LoFormalCircuit.settle choices phase [::] modules memories reads child fuel
   (LoCircuit.LoCircuit.pending lo_module_0_stmts) (map fst sample ++ LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
   start (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) children =
   Some (s,te,known,kids) ->
 view choices phase te start s.
Proof.
 move=> Valid Settle.
 have Disjoint := targets_disjoint_valid_sample _ _ _ _
  nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known.
 have Nodes := LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_node_equations _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Settle nut_pending_targets_nodup Disjoint.
 have Connections := X0ConnectionEquations.X0ConnectionEquations.successful_settle_connection_equations _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Settle nut_pending_targets_nodup Disjoint.
 have All st : List.In st CSRIdCertificate.CSRIdCertificate.statements -> CSRZero.CSRZero.equation choices phase [::] te s st.
 { move=> M. have OK := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ CSRIdCertificate.CSRIdCertificate.support M.
   have Pending := member _ M.
   destruct st; try discriminate OK; [apply Nodes|apply Connections]; exact Pending. }
 have /andP[Types Regs] := CSRIdCertificate.CSRIdCertificate.frame_checked.
 split.
 - move=> i M. eapply LoFormalExecutionFacts.LoFormalExecutionFacts.settle_store_frame; first exact Settle.
   exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Regs M).
 split.
 - apply widths_sound.
   + move=> v e M. have H : List.In (@Snode VarOrder.T v e) CSRIdCertificate.CSRIdCertificate.statements by apply List.in_or_app; left. exact (proj1 (Nodes v e (member _ H))).
   + move=> i M. have Outside := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Types M.
     have Frame : TE.find i te = TE.find i CSRIdCertificate.CSRIdCertificate.initial.
     { eapply X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact Settle|exact Outside]. }
     exact (type_congruence i te CSRIdCertificate.CSRIdCertificate.initial Frame).
 split.
 - apply equations_sound. move=> st M. apply All. apply List.in_or_app. right.
   apply List.in_or_app. by left.
 split.
 - apply equations_sound. move=> st M. apply All. apply List.in_or_app. right.
   apply List.in_or_app. right. apply List.in_or_app. by left.
 split.
 - apply equations_sound. move=> st M. apply All. apply List.in_or_app. right.
   apply List.in_or_app. right. apply List.in_or_app. right. apply List.in_or_app. by left.
 - apply equations_sound. move=> st M. apply All. apply List.in_or_app. right.
   apply List.in_or_app. right. apply List.in_or_app. right. apply List.in_or_app. by right.
Qed.
Print Assumptions settled.
End CSRIdEvaluation.
