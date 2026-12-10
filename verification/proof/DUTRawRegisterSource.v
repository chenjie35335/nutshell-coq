From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTRawRegisterIndex DUTRawRegisterComparison.
Module DUTRawRegisterSource.
Definition instruction second : VarOrder.T := if second then (2999%num) else (3388%num).
Definition index1 second : VarOrder.T := if second then (2913%num) else (3345%num).
Definition index2 second : VarOrder.T := if second then (2911%num) else (3344%num).
Definition gate1 second : VarOrder.T := if second then (48875%num) else (50260%num).
Definition gate2 second : VarOrder.T := if second then (48873%num) else (50258%num).
Definition compressed1 second : VarOrder.T := if second then (48884%num) else (50269%num).
Definition compressed2 second : VarOrder.T := if second then (48881%num) else (50266%num).
Definition instruction_word second store := MscratchInstructionFields.MscratchInstructionFields.checker_expression (Store.acc (instruction second) store).
Definition is_compressed second store := ~~(extract 1 0 (instruction_word second store) == [::true;true]).
Definition selected1 second store := LoCircuit.LoCircuit.fit (Fuint 5)
 (if is_zero (Store.acc (gate1 second) store) then
  if is_compressed second store then Store.acc (compressed1 second) store else extract 19 15 (instruction_word second store)
 else zeros 5).
Definition selected2 second store := LoCircuit.LoCircuit.fit (Fuint 5)
 (if is_zero (Store.acc (gate2 second) store) then zeros 5 else
  if is_compressed second store then Store.acc (compressed2 second) store else extract 24 20 (instruction_word second store)).
Definition read_contract second store := Store.acc (index1 second) store=selected1 second store /\ Store.acc (index2 second) store=selected2 second store.
Lemma actual_compressed_flag_0 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (50011%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_compressed false (ActualRegisterLane.ActualRegisterLane.lane_store view)].
Proof.
 have Low:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50651%num) (48390%num) 1 0 (DUTRawRegisterIndex.DUTRawRegisterIndex.node_equation view (50651%num) (@Eprim_unop VarOrder.T (Uextr 1 0) (@Eref VarOrder.T (48390%num))) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.nodes; do 232 right; left; reflexivity)).
 have Width : size (Store.acc (50651%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 2.
 { rewrite Low ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have Fit:LoCircuit.LoCircuit.fit (Fuint 2) (extract 1 0 (Store.acc (48390%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))=extract 1 0 (Store.acc (48390%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract. }
 have Flag:=DUTRawRegisterComparison.DUTRawRegisterComparison.neq_two_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (50011%num) (50651%num)
 (DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.node_type2 view (50651%num) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.targets2; do 0 right; left; reflexivity)) Width (DUTRawRegisterIndex.DUTRawRegisterIndex.node_equation view (50011%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (50651%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.nodes; do 162 right; left; reflexivity)).
 rewrite Low Fit in Flag.
 unfold is_compressed,instruction_word,instruction.
 rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 1 0 (erefl true)).
 exact Flag.
Qed.
Lemma actual_compressed_flag_1 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (48626%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::is_compressed true (ActualRegisterLane.ActualRegisterLane.lane_store view)].
Proof.
 have Low:=DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (49266%num) (48345%num) 1 0 (DUTRawRegisterIndex.DUTRawRegisterIndex.node_equation view (49266%num) (@Eprim_unop VarOrder.T (Uextr 1 0) (@Eref VarOrder.T (48345%num))) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.nodes; do 233 right; left; reflexivity)).
 have Width : size (Store.acc (49266%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = 2.
 { rewrite Low ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have Fit:LoCircuit.LoCircuit.fit (Fuint 2) (extract 1 0 (Store.acc (48345%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))=extract 1 0 (Store.acc (48345%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width. by rewrite size_extract. }
 have Flag:=DUTRawRegisterComparison.DUTRawRegisterComparison.neq_two_node choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) (48626%num) (49266%num)
 (DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.node_type2 view (49266%num) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.targets2; do 1 right; left; reflexivity)) Width (DUTRawRegisterIndex.DUTRawRegisterIndex.node_equation view (48626%num) (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (49266%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true])) ltac:(unfold DUTRawRegisterIndexBindings.DUTRawRegisterIndexBindings.nodes; do 163 right; left; reflexivity)).
 rewrite Low Fit in Flag.
 unfold is_compressed,instruction_word,instruction.
 rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_1 view) (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.checker_field_of_fitted _ 1 0 (erefl true)).
 exact Flag.
Qed.
Theorem actual_read_contract {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) second : read_contract second (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 destruct second; unfold read_contract,selected1,selected2,index1,index2,gate1,gate2,compressed1,compressed2.
 - split.
   + rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.actual_raw_rs1_1 view) (actual_compressed_flag_1 view).
     unfold instruction_word,instruction.
     destruct (is_compressed true (ActualRegisterLane.ActualRegisterLane.lane_store view)); reflexivity.
   + rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.actual_raw_rs2_1 view) (actual_compressed_flag_1 view).
     unfold instruction_word,instruction.
     destruct (is_compressed true (ActualRegisterLane.ActualRegisterLane.lane_store view)); reflexivity.
 - split.
   + rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.actual_raw_rs1_0 view) (actual_compressed_flag_0 view).
     unfold instruction_word,instruction.
     destruct (is_compressed false (ActualRegisterLane.ActualRegisterLane.lane_store view)); reflexivity.
   + rewrite (DUTRawRegisterIndex.DUTRawRegisterIndex.actual_raw_rs2_0 view) (actual_compressed_flag_0 view).
     unfold instruction_word,instruction.
     destruct (is_compressed false (ActualRegisterLane.ActualRegisterLane.lane_store view)); reflexivity.
Qed.
Print Assumptions actual_compressed_flag_0.
Print Assumptions actual_compressed_flag_1.
Print Assumptions actual_read_contract.
End DUTRawRegisterSource.
