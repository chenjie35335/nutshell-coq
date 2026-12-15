From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers TypeFlowCertificates LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics MscratchWriteOwnerZero.
From NutProof Require IMCExceptionReferenceOriginBreak IMCExceptionReferenceCause.
Module IMCExceptionReferenceOriginIllegal.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionReferenceOrigin.IMCExceptionReferenceOrigin.
Import IMCExceptionReferenceOriginDefault.IMCExceptionReferenceOriginDefault.
Import IMCExceptionReferenceOriginBreak.IMCExceptionReferenceOriginBreak.
Import IMCExceptionReferenceCause.IMCExceptionReferenceCause.
Import MscratchWriteOwnerZero.MscratchWriteOwnerZero.

(* The priorities before cause 2 are 3, 12 and 1. The lower-cause
   subtree is needed only for its checked six-bit result type. *)
Definition places : seq (nat*nat) := [::(234,16);(234,17);(234,18);(234,19);(234,20);(234,21);(234,22);(234,23);(234,24);(234,25);(234,26);(234,27);(234,28);(234,29);(234,30);(234,31);(234,32);(234,33);(234,34);(234,35);(234,36);(234,37);(234,38);(234,39);(234,40);(234,41);(234,42);(234,43);(234,44);(234,45);(234,46);(234,47);(234,48);(234,49);(234,50);(234,51);(234,53);(234,54);(234,56);(234,57);(234,58);(234,59);(234,60);(234,62);(234,63);(234,64);(234,65)].
Definition gates := map reference_type_position_statement places.
Definition gate_ids : seq VarOrder.T := [::35031%num;35064%num;35062%num;35063%num;35058%num;35060%num;35061%num;35059%num;35053%num;35055%num;35057%num;35056%num;35054%num;35048%num;35050%num;35052%num;35051%num;35049%num;35044%num;35046%num;35047%num;35045%num;35039%num;35041%num;35043%num;35042%num;35040%num;35034%num;35036%num;35038%num;35037%num;35035%num;35033%num;35032%num;35030%num;35029%num;35027%num;35026%num;35022%num;35024%num;35023%num;35021%num;35020%num;35017%num;35018%num;35016%num;35015%num].
Lemma valid:all ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position places=true.
Proof. vm_compute; reflexivity. Qed.
Lemma tags:all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node gates=true.
Proof. vm_compute; reflexivity. Qed.
Lemma checked:check_type_targets gate_ids (Fuint 1) (propagate_node_types gates (frontier_type_table [::]))=true.
Proof. vm_compute; reflexivity. Qed.
Lemma width_35028 : width 35028%num 6=true.
Proof. vm_compute; reflexivity. Qed.
Lemma width_35025 : width 35025%num 6=true.
Proof. vm_compute; reflexivity. Qed.
Lemma width_35019 : width 35019%num 6=true.
Proof. vm_compute; reflexivity. Qed.
Lemma width_35014 : width 35014%num 6=true.
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts gates TE.vtyp Store.acc.
Lemma pending st : List.In st gates -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>In. have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags In.
 have Member:=IMCExceptionReferenceBindings.IMCExceptionReferenceBindings.source places st valid In.
 destruct st; try discriminate Tag. apply type_source_snode_pending. exact Member.
Qed.
Local Opaque gates.
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).
Local Notation equation := (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view).
Lemma gate_type id : id \in gate_ids -> TE.vtyp id te=Fuint 1.
Proof.
 move=>In. apply (checked_type_targets_sound [::] gates gate_ids (Fuint 1) te).
 - constructor.
 - apply (formal_node_equations_give_type_equations choices phase [::] te s).
   exact (ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view gates tags pending).
 - exact checked.
 - exact (listed _ _ In).
Qed.
Lemma no_fetch_page_fault :
 Store.acc 9626%num s=[::true;true] -> is_zero (Store.acc 34920%num s)=true.
Proof.
 move=>Machine.
 have [TP P]:=node_legacy _ _ _ _ _ _ _ (equation (178,12) 14667%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 have T:=IMCExceptionReferenceTarget.IMCExceptionReferenceTarget.field_type view 9626%num (Fuint 2) ltac:(by left).
 cbn[LoFirrtl.type_of_fexpr] in TP,P. rewrite T in TP. rewrite T value_ref Machine in P.
 have L:=proj1 (equation (178,11) 41360%num _ Logic.eq_refl Logic.eq_refl).
 change (TE.vtyp 41360%num te=Fuint 1) in L.
 have [R V]:=node_legacy _ _ _ _ _ _ _ (equation (178,13) 41359%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change (TE.vtyp 41359%num te=Fuint 1) in R.
 rewrite value_binary value_ref value_literal in V. cbn[LoFirrtl.type_of_fexpr] in V.
 rewrite TP P in V. change (Store.acc 41359%num s=[::false]) in V.
 have [_ W]:=node_legacy _ _ _ _ _ _ _ (equation (178,14) 34920%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite W. apply zero_fit. rewrite value_binary !value_ref.
 cbn[LoFirrtl.type_of_fexpr]. rewrite L R V. apply zero_band_uint_right. reflexivity.
Qed.
Lemma illegal_guards :
 is_zero (Store.acc 9772%num s)=false -> is_zero (Store.acc 30289%num s)=true ->
 is_zero (Store.acc 34920%num s)=true -> is_zero (Store.acc 22229%num s)=false ->
 Store.acc 35015%num s=[::false] /\ Store.acc 35020%num s=[::false] /\
 Store.acc 35026%num s=[::false] /\ Store.acc 35029%num s=[::true].
Proof.
 move=>Valid Ordinary NoFetch Default.
 have [_ V35017]:=node_legacy _ _ _ _ _ _ _ (equation (234,62) 35017%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change (Store.acc 35017%num s=[::false]) in V35017.
 have [_ V35018]:=node_legacy _ _ _ _ _ _ _ (equation (234,63) 35018%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref ?value_literal in V35018. cbn[LoFirrtl.type_of_fexpr] in V35018.
 rewrite (gate_type 35017%num Logic.eq_refl) Ordinary V35017 in V35018.
 change (Store.acc 35018%num s=[::false]) in V35018.
 have [_ V35016]:=node_legacy _ _ _ _ _ _ _ (equation (234,64) 35016%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref ?value_literal in V35016. cbn[LoFirrtl.type_of_fexpr] in V35016.
 rewrite (gate_type 35018%num Logic.eq_refl) (gate_type 35017%num Logic.eq_refl) Valid V35018 in V35016.
 change (Store.acc 35016%num s=[::false]) in V35016.
 have [_ V35015]:=node_legacy _ _ _ _ _ _ _ (equation (234,65) 35015%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_ref in V35015. cbn[LoFirrtl.type_of_fexpr] in V35015.
 rewrite (gate_type 35016%num Logic.eq_refl) V35016 in V35015.
 change (Store.acc 35015%num s=[::false]) in V35015.
 have [_ V35022]:=node_legacy _ _ _ _ _ _ _ (equation (234,56) 35022%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change (Store.acc 35022%num s=[::false]) in V35022.
 have [_ V35023]:=node_legacy _ _ _ _ _ _ _ (equation (234,58) 35023%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref ?value_literal in V35023. cbn[LoFirrtl.type_of_fexpr] in V35023.
 rewrite (gate_type 35024%num Logic.eq_refl) (gate_type 35022%num Logic.eq_refl) NoFetch V35022 in V35023.
 change (Store.acc 35023%num s=[::false]) in V35023.
 have [_ V35021]:=node_legacy _ _ _ _ _ _ _ (equation (234,59) 35021%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref ?value_literal in V35021. cbn[LoFirrtl.type_of_fexpr] in V35021.
 rewrite (gate_type 35023%num Logic.eq_refl) (gate_type 35022%num Logic.eq_refl) Valid V35023 in V35021.
 change (Store.acc 35021%num s=[::false]) in V35021.
 have [_ V35020]:=node_legacy _ _ _ _ _ _ _ (equation (234,60) 35020%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_ref in V35020. cbn[LoFirrtl.type_of_fexpr] in V35020.
 rewrite (gate_type 35021%num Logic.eq_refl) V35021 in V35020.
 change (Store.acc 35020%num s=[::false]) in V35020.
 have [_ V35027]:=node_legacy _ _ _ _ _ _ _ (equation (234,53) 35027%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change (Store.acc 35027%num s=[::false]) in V35027.
 have [_ V35026]:=node_legacy _ _ _ _ _ _ _ (equation (234,54) 35026%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_ref in V35026. cbn[LoFirrtl.type_of_fexpr] in V35026.
 rewrite (gate_type 35027%num Logic.eq_refl) V35027 in V35026.
 change (Store.acc 35026%num s=[::false]) in V35026.
 have [_ V35031]:=node_legacy _ _ _ _ _ _ _ (equation (234,16) 35031%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 change (Store.acc 35031%num s=[::false]) in V35031.
 have [_ V35032]:=node_legacy _ _ _ _ _ _ _ (equation (234,49) 35032%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref ?value_literal in V35032. cbn[LoFirrtl.type_of_fexpr] in V35032.
 rewrite (gate_type 35033%num Logic.eq_refl) Default  in V35032.
 change (Store.acc 35032%num s=[::true]) in V35032.
 have [_ V35030]:=node_legacy _ _ _ _ _ _ _ (equation (234,50) 35030%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref ?value_literal in V35030. cbn[LoFirrtl.type_of_fexpr] in V35030.
 rewrite (gate_type 35032%num Logic.eq_refl) (gate_type 35031%num Logic.eq_refl) Valid V35032 in V35030.
 change (Store.acc 35030%num s=[::true]) in V35030.
 have [_ V35029]:=node_legacy _ _ _ _ _ _ _ (equation (234,51) 35029%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_ref in V35029. cbn[LoFirrtl.type_of_fexpr] in V35029.
 rewrite (gate_type 35030%num Logic.eq_refl) V35030 in V35029.
 change (Store.acc 35029%num s=[::true]) in V35029.
 exact (conj V35015 (conj V35020 (conj V35026 V35029))).
Qed.
Theorem illegal_cause :
 Store.acc 9626%num s=[::true;true] ->
 is_zero (Store.acc 9772%num s)=false ->
 is_zero (Store.acc 22229%num s)=false ->
 Store.acc 14917%num s=from_nat 6 2.
Proof.
 move=>Machine Valid Default.
 have Ordinary:=proj1 (active_default view Valid) Default 30289%num (listed 30289%num guards Logic.eq_refl).
 have [B [F [A I]]]:=illegal_guards Valid Ordinary (no_fetch_page_fault Machine) Default.
 have [_ V35025]:=node_legacy _ _ _ _ _ _ _ (equation (234,52) 35025%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in V35025. cbn[LoFirrtl.type_of_fexpr] in V35025.
 rewrite (typed view _ _ width_35028) I in V35025.
 change (Store.acc 35025%num s=from_nat 6 2) in V35025.
 have [_ V35019]:=node_legacy _ _ _ _ _ _ _ (equation (234,55) 35019%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in V35019. cbn[LoFirrtl.type_of_fexpr] in V35019.
 rewrite (typed view _ _ width_35025) A V35025 in V35019.
 change (Store.acc 35019%num s=from_nat 6 2) in V35019.
 have [_ V35014]:=node_legacy _ _ _ _ _ _ _ (equation (234,61) 35014%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in V35014. cbn[LoFirrtl.type_of_fexpr] in V35014.
 rewrite (typed view _ _ width_35019) F V35019 in V35014.
 change (Store.acc 35014%num s=from_nat 6 2) in V35014.
 have [_ V14917]:=node_legacy _ _ _ _ _ _ _ (equation (234,66) 14917%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in V14917. cbn[LoFirrtl.type_of_fexpr] in V14917.
 rewrite (typed view _ _ width_35014) B V35014 in V14917.
 change (Store.acc 14917%num s=from_nat 6 2) in V14917.
 exact V14917.
Qed.
Theorem compressed_break_cause :
 Store.acc 9626%num s=[::true;true] ->
 is_zero (Store.acc 9772%num s)=false ->
 low 16 (Store.acc 14936%num s)=c_ebreak ->
 Store.acc 14810%num s=[::true] /\ Store.acc 14917%num s=from_nat 6 2.
Proof.
 move=>M V B. have [D E]:=break_event view V B.
 exact (conj E (illegal_cause M V D)).
Qed.
End Actual.
Print Assumptions no_fetch_page_fault.
Print Assumptions illegal_cause.
Print Assumptions compressed_break_cause.
End IMCExceptionReferenceOriginIllegal.
