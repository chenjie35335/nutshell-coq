From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 ScoreboardAdmissionCone ScoreboardAdmissionBindings DUTOperandSelectorView
 ParameterizedRFTransitionCone ValueFlowCertificates.
Module ScoreboardAdmission.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply NutProof.ScoreboardAdmissionBindings.ScoreboardAdmissionBindings.statement_pending; unfold NutProof.ScoreboardAdmissionBindings.ScoreboardAdmissionBindings.statements, NutProof.ScoreboardAdmissionBindings.ScoreboardAdmissionBindings.extra, NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.cone;
 simpl; tauto.
Ltac flag_type := apply selector_flag_types_in_view;
 cbn [selector_flag_targets List.In]; tauto.
Lemma width_one_bit (word : bits) : size word = 1 -> exists bit, word = [::bit].
Proof.
 destruct word as [|b [|c rest]]; cbn; move=> Width; try discriminate.
 exists b. reflexivity.
Qed.
Lemma node_bit {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink body :
 List.In (@Snode VarOrder.T sink body) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp sink (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 ->
 exists bit, Store.acc sink (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::bit].
Proof.
 move=> Member Typ.
 have [NodeType [word [Value Sink]]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink body Member.
 apply width_one_bit. by rewrite Sink -NodeType Typ NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma extract_bit {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source :
 List.In (@Snode VarOrder.T sink (@Eprim_unop VarOrder.T (Uextr 0 0)
 (@Eref VarOrder.T source))) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) ->
 TE.vtyp sink (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1 /\
 exists bit, Store.acc sink (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::bit].
Proof.
 move=> Member. have [Typ _] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ Member.
 change (TE.vtyp sink (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1) in Typ.
 split; first exact Typ. exact (node_bit view sink _ Member Typ).
Qed.
Lemma input_bit {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 exists bit, Store.acc (8143%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::bit].
Proof.
 have Pending : List.In (@Sfcnct VarOrder.T (8143%num) (@Eref VarOrder.T (1296%num)))
 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) by member.
 have [word [Value Sink]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view _ _ Pending.
 have Typ : TE.vtyp (8143%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 { apply (NutProof.ScoreboardAdmissionBindings.ScoreboardAdmissionBindings.wire_type view). cbn [NutProof.ScoreboardAdmissionBindings.ScoreboardAdmissionBindings.wire_fields List.In]; tauto. }
 apply width_one_bit. by rewrite Sink Typ NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
Qed.
Lemma observed_frontier {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 exists input busy1 busy2 ex1 wb1 ex2 wb2,
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.frontier input busy1 busy2 ex1 wb1 ex2 wb2).
Proof.
 have [input Input] := input_bit view.
 have [T1 [busy1 Busy1]] := extract_bit view (46197%num) (46198%num) ltac:(member).
 have [T2 [busy2 Busy2]] := extract_bit view (46193%num) (46194%num) ltac:(member).
 have [ex1 EX1] := node_bit view (46007%num)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46207%num)) (@Eref VarOrder.T (46209%num)))
 ltac:(member) ltac:(flag_type).
 have [wb1 WB1] := node_bit view (46181%num)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46205%num)) (@Eref VarOrder.T (46204%num)))
 ltac:(member) ltac:(flag_type).
 have [ex2 EX2] := node_bit view (46006%num)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46203%num)) (@Eref VarOrder.T (46208%num)))
 ltac:(member) ltac:(flag_type).
 have [wb2 WB2] := node_bit view (46130%num)
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (46200%num)) (@Eref VarOrder.T (46199%num)))
 ltac:(member) ltac:(flag_type).
 exists input,busy1,busy2,ex1,wb1,ex2,wb2.
 apply List.Forall_forall. move=> [id [typ word]] Member.
 cbn [NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.frontier List.In] in Member.
 repeat destruct Member as [Equal|Member]; try contradiction;
 inversion Equal; subst; cbn; split; try assumption; try flag_type.
 apply (NutProof.ScoreboardAdmissionBindings.ScoreboardAdmissionBindings.wire_type view). cbn [NutProof.ScoreboardAdmissionBindings.ScoreboardAdmissionBindings.wire_fields List.In]; tauto.
Qed.
Lemma observed_output {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) input busy1 busy2 ex1 wb1 ex2 wb2 :
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.frontier input busy1 busy2 ex1 wb1 ex2 wb2) ->
 Store.acc (8379%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.output input busy1 busy2 ex1 wb1 ex2 wb2].
Proof.
 move=> Front.
 have Output := NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.output_value choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)
 input busy1 busy2 ex1 wb1 ex2 wb2 Front (NutProof.ScoreboardAdmissionBindings.ScoreboardAdmissionBindings.cone_equations view).
 have Pending : List.In (@Sfcnct VarOrder.T (8379%num) (@Eref VarOrder.T (46008%num)))
 (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts) by member.
 have [word [Value Sink]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view _ _ Pending.
 change (Some (Store.acc (46008%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = Some word) in Value.
 have Word := Some_inj Value.
 have Typ : TE.vtyp (8379%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
 { apply (NutProof.ScoreboardAdmissionBindings.ScoreboardAdmissionBindings.wire_type view). cbn [NutProof.ScoreboardAdmissionBindings.ScoreboardAdmissionBindings.wire_fields List.In]; tauto. }
 rewrite Sink Typ -Word Output.
 by case: (NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.output input busy1 busy2 ex1 wb1 ex2 wb2).
Qed.
(* These conclusions concern the actual extracted busy bits only. No claim
   about outstanding writers, instruction meaning, or a reference RF is made. *)
Theorem src1_admission {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8379%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true] ->
 Store.acc (46007%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 Store.acc (46181%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 Store.acc (46197%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false].
Proof.
 move=> Valid NoEX NoWB.
 have [input [busy1 [busy2 [ex1 [wb1 [ex2 [wb2 Front]]]]]]] := observed_frontier view.
 have Output := observed_output view input busy1 busy2 ex1 wb1 ex2 wb2 Front.
 have Values id typ word : List.In (id,(typ,word)) (NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.frontier input busy1 busy2 ex1 wb1 ex2 wb2) ->
 Store.acc id (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = word.
 { move=> Member. exact (proj2 (proj1 (List.Forall_forall _ _) Front _ Member)). }
 have Busy := Values (46197%num) (Fuint 1) [::busy1] ltac:(cbn [NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.frontier List.In]; tauto).
 have EX := Values (46007%num) (Fuint 1) [::ex1] ltac:(cbn [NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.frontier List.In]; tauto).
 have WB := Values (46181%num) (Fuint 1) [::wb1] ltac:(cbn [NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.frontier List.In]; tauto).
 rewrite Valid in Output. rewrite NoEX in EX. rewrite NoWB in WB.
 destruct input,busy1,busy2,ex1,wb1,ex2,wb2;
 cbn [NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.output andb orb negb] in Output,Busy,EX,WB; congruence.
Qed.
Theorem src2_admission {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (8379%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::true] ->
 Store.acc (46006%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 Store.acc (46130%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 Store.acc (46193%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false].
Proof.
 move=> Valid NoEX NoWB.
 have [input [busy1 [busy2 [ex1 [wb1 [ex2 [wb2 Front]]]]]]] := observed_frontier view.
 have Output := observed_output view input busy1 busy2 ex1 wb1 ex2 wb2 Front.
 have Values id typ word : List.In (id,(typ,word)) (NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.frontier input busy1 busy2 ex1 wb1 ex2 wb2) ->
 Store.acc id (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = word.
 { move=> Member. exact (proj2 (proj1 (List.Forall_forall _ _) Front _ Member)). }
 have Busy := Values (46193%num) (Fuint 1) [::busy2] ltac:(cbn [NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.frontier List.In]; tauto).
 have EX := Values (46006%num) (Fuint 1) [::ex2] ltac:(cbn [NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.frontier List.In]; tauto).
 have WB := Values (46130%num) (Fuint 1) [::wb2] ltac:(cbn [NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.frontier List.In]; tauto).
 rewrite Valid in Output. rewrite NoEX in EX. rewrite NoWB in WB.
 destruct input,busy1,busy2,ex1,wb1,ex2,wb2;
 cbn [NutProof.ScoreboardAdmissionCone.ScoreboardAdmissionCone.output andb orb negb] in Output,Busy,EX,WB; congruence.
Qed.
Print Assumptions src1_admission.
Print Assumptions src2_admission.
End ScoreboardAdmission.
