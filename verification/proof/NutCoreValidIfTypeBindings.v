From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreValidIfTypeTable.
Module NutCoreValidIfTypeBindings.
Module C := LoCircuit.LoCircuit.
Module T := NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.
Module Q := LoFormalNodeEquations.LoFormalNodeEquations.
Definition positions := flatten [::T.positions0;T.positions1;T.positions2;T.positions3;T.positions4;T.positions5;T.positions6;T.positions7;T.positions8;T.positions9;T.positions10;T.positions11;T.positions12;T.positions13;T.positions14;T.positions15;T.positions16;T.positions17;T.positions18;T.positions19;T.positions20;T.positions21;T.positions22;T.positions23;T.positions24;T.positions25;T.positions26;T.positions27;T.positions28;T.positions29;T.positions30;T.positions31;T.positions32;T.positions33;T.positions34;T.positions35;T.positions36;T.positions37;T.positions38;T.positions39;T.positions40;T.positions41;T.positions42;T.positions43;T.positions44;T.positions45;T.positions46;T.positions47;T.positions48;T.positions49;T.positions50;T.positions51;T.positions52;T.positions53;T.positions54;T.positions55;T.positions56;T.positions57;T.positions58;T.positions59;T.positions60;T.positions61;T.positions62;T.positions63;T.positions64;T.positions65;T.positions66;T.positions67;T.positions68;T.positions69;T.positions70;T.positions71;T.positions72;T.positions73;T.positions74;T.positions75;T.positions76].
Lemma nodes_are_nodes : all (fun st => match st with Snode _ _ => true | _ => false end) T.nodes = true.
Proof. vm_compute. reflexivity. Qed.
Definition node_initial_disjoint (st : C.stmt) := match st with
 | Snode sink _ => match TE.find sink T.initial_table with None => true | _ => false end
 | _ => true end.
Lemma initial_nodes_disjoint : all node_initial_disjoint lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts T.initial_table.
Local Opaque T.positions0 T.nodes0 T.positions1 T.nodes1 T.positions2 T.nodes2 T.positions3 T.nodes3 T.positions4 T.nodes4 T.positions5 T.nodes5 T.positions6 T.nodes6 T.positions7 T.nodes7 T.positions8 T.nodes8 T.positions9 T.nodes9 T.positions10 T.nodes10 T.positions11 T.nodes11 T.positions12 T.nodes12 T.positions13 T.nodes13 T.positions14 T.nodes14 T.positions15 T.nodes15 T.positions16 T.nodes16 T.positions17 T.nodes17 T.positions18 T.nodes18 T.positions19 T.nodes19 T.positions20 T.nodes20 T.positions21 T.nodes21 T.positions22 T.nodes22 T.positions23 T.nodes23 T.positions24 T.nodes24 T.positions25 T.nodes25 T.positions26 T.nodes26 T.positions27 T.nodes27 T.positions28 T.nodes28 T.positions29 T.nodes29 T.positions30 T.nodes30 T.positions31 T.nodes31 T.positions32 T.nodes32 T.positions33 T.nodes33 T.positions34 T.nodes34 T.positions35 T.nodes35 T.positions36 T.nodes36 T.positions37 T.nodes37 T.positions38 T.nodes38 T.positions39 T.nodes39 T.positions40 T.nodes40 T.positions41 T.nodes41 T.positions42 T.nodes42 T.positions43 T.nodes43 T.positions44 T.nodes44 T.positions45 T.nodes45 T.positions46 T.nodes46 T.positions47 T.nodes47 T.positions48 T.nodes48 T.positions49 T.nodes49 T.positions50 T.nodes50 T.positions51 T.nodes51 T.positions52 T.nodes52 T.positions53 T.nodes53 T.positions54 T.nodes54 T.positions55 T.nodes55 T.positions56 T.nodes56 T.positions57 T.nodes57 T.positions58 T.nodes58 T.positions59 T.nodes59 T.positions60 T.nodes60 T.positions61 T.nodes61 T.positions62 T.nodes62 T.positions63 T.nodes63 T.positions64 T.nodes64 T.positions65 T.nodes65 T.positions66 T.nodes66 T.positions67 T.nodes67 T.positions68 T.nodes68 T.positions69 T.nodes69 T.positions70 T.nodes70 T.positions71 T.nodes71 T.positions72 T.nodes72 T.positions73 T.nodes73 T.positions74 T.nodes74 T.positions75 T.nodes75 T.positions76 T.nodes76.
Lemma nodes_selection : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = T.nodes.
Proof.
 unfold positions, T.nodes. rewrite map_flatten.
 cbn [map].
 exact (f_equal (@flatten C.stmt) (f_equal2 (@cons (seq C.stmt)) T.actual_nodes0 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes1 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes2 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes3 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes4 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes5 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes6 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes7 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes8 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes9 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes10 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes11 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes12 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes13 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes14 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes15 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes16 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes17 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes18 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes19 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes20 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes21 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes22 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes23 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes24 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes25 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes26 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes27 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes28 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes29 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes30 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes31 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes32 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes33 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes34 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes35 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes36 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes37 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes38 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes39 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes40 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes41 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes42 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes43 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes44 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes45 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes46 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes47 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes48 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes49 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes50 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes51 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes52 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes53 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes54 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes55 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes56 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes57 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes58 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes59 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes60 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes61 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes62 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes63 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes64 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes65 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes66 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes67 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes68 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes69 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes70 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes71 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes72 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes73 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes74 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes75 (f_equal2 (@cons (seq C.stmt)) T.actual_nodes76 (@Logic.eq_refl (seq (seq C.stmt)) [::]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
Qed.
Local Opaque T.nodes positions.
Lemma nth_nondefault_member (V : Type) (default : V) xs index :
 nth default xs index <> default -> List.In (nth default xs index) xs.
Proof.
 revert index. induction xs as [|head tail IH]; intros index Different.
 - destruct index; contradiction.
 - destruct index; [left; reflexivity|right; apply IH; exact Different].
Qed.
Lemma nodes_member st : List.In st T.nodes -> List.In st lo_module_0_stmts.
Proof.
 intro Member.
 pose proof (Q.all_list_member _ _ _ _ nodes_are_nodes Member) as Node.
 rewrite <- nodes_selection in Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st.
 apply nth_nondefault_member. intro Skip. rewrite Skip in Node. discriminate.
Qed.
Print Assumptions initial_nodes_disjoint.
Print Assumptions nodes_member.
End NutCoreValidIfTypeBindings.
