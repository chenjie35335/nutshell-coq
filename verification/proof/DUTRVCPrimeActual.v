From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTRVCPrimeLookup DUTRawRegisterIndexSemantics.
Module DUTRVCPrimeActual.
Lemma row_member which : which<4 -> List.In (DUTRVCPrimeLookup.DUTRVCPrimeLookup.row which) DUTRVCPrimeLookup.DUTRVCPrimeLookup.rows.
Proof. intro Bound. destruct which as [|[|[|[|which]]]]; try discriminate Bound; cbn [DUTRVCPrimeLookup.DUTRVCPrimeLookup.row DUTRVCPrimeLookup.DUTRVCPrimeLookup.rows nth]; repeat (first [left; reflexivity|right]). Qed.
Lemma flattened : DUTRVCPrimeLookup.DUTRVCPrimeLookup.all_nodes = take 4 DUTRVCPrimeLookup.DUTRVCPrimeLookup.all_nodes ++ flatten DUTRVCPrimeLookup.DUTRVCPrimeLookup.rows.
Proof. vm_compute. reflexivity. Qed.
Lemma only_nodes which : which<4 -> all (fun st=>match st with Snode _ _=>true|_=>false end) (DUTRVCPrimeLookup.DUTRVCPrimeLookup.row which)=true.
Proof. intro Bound. destruct which as [|[|[|[|which]]]]; try discriminate Bound; vm_compute; reflexivity. Qed.
Lemma row_equations {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) which : which<4 ->
 List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view)) (DUTRVCPrimeLookup.DUTRVCPrimeLookup.row which).
Proof.
 intro Bound. apply List.Forall_forall. intros st Member.
 have Only:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (only_nodes which Bound) Member.
 have Full:List.In st DUTRVCPrimeLookup.DUTRVCPrimeLookup.all_nodes.
 { rewrite flattened. apply List.in_or_app. right. exact (DUTDecoderTableBindings.DUTDecoderTableBindings.flatten_member _ _ _ _ (row_member which Bound) Member). }
 destruct st; try discriminate Only. exact (DUTRVCPrimeLookup.DUTRVCPrimeLookup.node_equation view _ _ Full).
Qed.
Lemma key_0 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50412%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size (Store.acc (50412%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
Proof.
 have Equation:=DUTRVCPrimeLookup.DUTRVCPrimeLookup.node_equation view (50412%num) (@Eprim_unop VarOrder.T (Uextr 9 7) (@Eref VarOrder.T (48390%num))) ltac:(unfold DUTRVCPrimeLookup.DUTRVCPrimeLookup.all_nodes; do 0 right; left; reflexivity).
 split; [exact (proj1 Equation)|].
 have Value:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50412%num) (48390%num) 9 7 Equation.
 rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Lemma key_1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (50389%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size (Store.acc (50389%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
Proof.
 have Equation:=DUTRVCPrimeLookup.DUTRVCPrimeLookup.node_equation view (50389%num) (@Eprim_unop VarOrder.T (Uextr 4 2) (@Eref VarOrder.T (48390%num))) ltac:(unfold DUTRVCPrimeLookup.DUTRVCPrimeLookup.all_nodes; do 1 right; left; reflexivity).
 split; [exact (proj1 Equation)|].
 have Value:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50389%num) (48390%num) 4 2 Equation.
 rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Lemma key_2 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49027%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size (Store.acc (49027%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
Proof.
 have Equation:=DUTRVCPrimeLookup.DUTRVCPrimeLookup.node_equation view (49027%num) (@Eprim_unop VarOrder.T (Uextr 9 7) (@Eref VarOrder.T (48345%num))) ltac:(unfold DUTRVCPrimeLookup.DUTRVCPrimeLookup.all_nodes; do 2 right; left; reflexivity).
 split; [exact (proj1 Equation)|].
 have Value:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (49027%num) (48345%num) 9 7 Equation.
 rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Lemma key_3 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 TE.vtyp (49004%num) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size (Store.acc (49004%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
Proof.
 have Equation:=DUTRVCPrimeLookup.DUTRVCPrimeLookup.node_equation view (49004%num) (@Eprim_unop VarOrder.T (Uextr 4 2) (@Eref VarOrder.T (48345%num))) ltac:(unfold DUTRVCPrimeLookup.DUTRVCPrimeLookup.all_nodes; do 3 right; left; reflexivity).
 split; [exact (proj1 Equation)|].
 have Value:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (49004%num) (48345%num) 4 2 Equation.
 rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
Qed.
Theorem actual_prime {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) which : which<4 ->
 Store.acc (nth (0%num) DUTRVCPrimeLookup.DUTRVCPrimeLookup.outputs which) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 from_nat 4 (8+to_nat (Store.acc (nth (0%num) DUTRVCPrimeLookup.DUTRVCPrimeLookup.keys which) (ActualRegisterLane.ActualRegisterLane.lane_store view))).
Proof.
 intro Which.
 have Key:TE.vtyp (nth (0%num) DUTRVCPrimeLookup.DUTRVCPrimeLookup.keys which) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size (Store.acc (nth (0%num) DUTRVCPrimeLookup.DUTRVCPrimeLookup.keys which) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 3.
 { destruct which as [|[|[|[|which]]]]; try discriminate Which; first [exact (key_0 view)|exact (key_1 view)|exact (key_2 view)|exact (key_3 view)]. }
 destruct Key as [Typ Width]. have [Bound Encoding]:=DUTDecoderFieldViews.DUTDecoderFieldViews.encoded_word _ _ Width.
 have Frontier:ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view)
 (DUTRVCPrimeLookup.DUTRVCPrimeLookup.frontier which (to_nat (Store.acc (nth (0%num) DUTRVCPrimeLookup.DUTRVCPrimeLookup.keys which) (ActualRegisterLane.ActualRegisterLane.lane_store view)))).
 { constructor; [split; assumption|constructor]. }
 exact (proj2 (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Frontier (row_equations view which Which) (DUTRVCPrimeLookup.DUTRVCPrimeLookup.certificate which _ Which Bound))).
Qed.
Print Assumptions actual_prime.
End DUTRVCPrimeActual.
