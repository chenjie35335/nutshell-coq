From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MscratchWriteDataMath MscratchWDataSelectors MscratchWDataReferenceMath ReferenceMscratchBranches ReferenceMscratchReadValues ReferenceMscratchReadMath MscratchMaskedData.
Module CSRProofSupportMscratchSimulation.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Definition operations : seq nat := [::1;2;3;5;6;7].
Definition reference_leaf op : VarOrder.T := match op with
 |1=>20416%num |2=>19514%num |3=>18588%num |5=>17629%num |6=>16729%num |7=>15800%num |_=>14660%num end.
Definition reference_formula (store:Store.t) op : bits := match op with
 |1=>Store.acc 20102%num store
 |2=>orB (Store.acc 14660%num store) (Store.acc 20102%num store)
 |3=>andB (Store.acc 14660%num store) (invB (Store.acc 20102%num store))
 |5=>zext 59 (Store.acc 21679%num store)
 |6=>orB (Store.acc 14660%num store) (zext 59 (Store.acc 21679%num store))
 |7=>andB (Store.acc 14660%num store) (invB (zext 59 (Store.acc 21679%num store)))
 |_=>zeros 64 end.
(* This relation is the OLD-state induction obligation, deliberately separate
   from every support predicate. It is not an extra assumption on original runs.
   Overwrite operations1/5 do not need an old-state correspondence at all. *)
Definition old_relation op (dut reference:Store.t) : Prop := match op with
 |2|3|6|7=>LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 41899%num dut)=Store.acc 14660%num reference
 |_=>True end.
Definition operand_compatible op (dut reference:Store.t) : Prop := match op with
 |1|2|3=>Store.acc 41541%num dut=Store.acc 20102%num reference
 |5|6|7=>Store.acc 44069%num dut=zext 59 (Store.acc 21679%num reference)
 |_=>True end.
(* Only RMW operations need read semantics. Initial zero is supported even
   before a reset capture; overwrite operations impose no XLEN restriction. *)
Definition read_support op (reference:Store.t) : Prop := match op with
 |2|3|6|7=>Store.acc 15513%num reference=from_nat 12 832 /\
 (Store.acc 14551%num reference=from_nat 8 64 \/ Store.acc 14660%num reference=zeros 64)
 |_=>True end.
(* An intermediate event/decode/source contract for actual two-edge views.
   Its derivation from ONE global joint history is a separate remaining bridge;
   this module does not assume or manufacture a corresponding history/map. *)
Definition normal_write_support op (dut reference:Store.t) : Prop :=
 List.In op operations /\ is_zero (Store.acc 43834%num dut)=false /\
 Store.acc 41539%num dut=from_nat 7 op /\
 ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice reference=reference_leaf op /\
 operand_compatible op dut reference /\ read_support op reference.
Lemma operation_class op : List.In op operations -> List.In op MscratchWDataSelectors.MscratchWDataSelectors.classes.
Proof.
 unfold operations. intros [E|[E|[E|[E|[E|[E|False]]]]]]; try contradiction; subst op;
 unfold MscratchWDataSelectors.MscratchWDataSelectors.classes; cbn [iota List.In]; tauto.
Qed.
Lemma read_zero mode : ReferenceMscratchReadMath.ReferenceMscratchReadMath.read_value mode (zeros 64)=zeros 64.
Proof. unfold ReferenceMscratchReadMath.ReferenceMscratchReadMath.read_value. case: (mode==from_nat 8 32); first reflexivity. case: (mode==from_nat 8 64); reflexivity. Qed.
Lemma compatible_read mode word : mode=from_nat 8 64 \/ word=zeros 64 -> ReferenceMscratchReadMath.ReferenceMscratchReadMath.read_value mode word=word.
Proof. intros [Mode|Zero]; [subst mode;reflexivity|subst word;exact (read_zero mode)]. Qed.
Lemma actual_reads_compatible {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 let store:=ActualRegisterLane.ActualRegisterLane.lane_store view in
 Store.acc 15513%num store=from_nat 12 832 ->
 (Store.acc 14551%num store=from_nat 8 64 \/ Store.acc 14660%num store=zeros 64) ->
 Store.acc 21956%num store=Store.acc 14660%num store /\
 Store.acc 21686%num store=Store.acc 14660%num store /\
 Store.acc 21409%num store=Store.acc 14660%num store /\
 Store.acc 21139%num store=Store.acc 14660%num store.
Proof.
 cbn zeta. intros Address ReadMode. have Values:=ReferenceMscratchReadValues.ReferenceMscratchReadValues.actual_read_values view Address.
 rewrite (compatible_read _ _ ReadMode) in Values. exact Values.
Qed.
Lemma formulas_agree op dut reference :
 List.In op operations -> old_relation op dut reference -> operand_compatible op dut reference ->
 MscratchWriteDataMath.MscratchWriteDataMath.operation dut op=reference_formula reference op.
Proof.
 unfold operations. intros [E|[E|[E|[E|[E|[E|False]]]]]]; try contradiction; subst op;
 unfold old_relation,operand_compatible,MscratchWriteDataMath.MscratchWriteDataMath.operation,reference_formula;
 intros Old Source; rewrite ?Old Source; reflexivity.
Qed.
Theorem reference_selected_update {choices phase previous inputs states} (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) op :
 List.In op operations ->
 ReferenceMscratchBranches.ReferenceMscratchBranches.reference_choice (ActualRegisterLane.ActualRegisterLane.lane_store view)=reference_leaf op ->
 read_support op (ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 Store.acc 9834%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=reference_formula (ActualRegisterLane.ActualRegisterLane.lane_store view) op.
Proof.
 unfold operations. intros Class Selected Read.
 rewrite (MscratchWDataReferenceMath.MscratchWDataReferenceMath.actual_reference_math view).
 unfold MscratchWDataReferenceMath.MscratchWDataReferenceMath.reference_math_value. rewrite Selected.
 destruct Class as [E|[E|[E|[E|[E|[E|False]]]]]]; try contradiction; subst op;
 cbn [reference_leaf reference_formula] in *.
 - reflexivity.
 - destruct Read as [Address Mode]. have [A [B [D E]]]:=actual_reads_compatible view Address Mode.
   rewrite E. reflexivity.
 - destruct Read as [Address Mode]. have [A [B [D E]]]:=actual_reads_compatible view Address Mode.
   rewrite D. reflexivity.
 - reflexivity.
 - destruct Read as [Address Mode]. have [A [B [D E]]]:=actual_reads_compatible view Address Mode.
   rewrite B. reflexivity.
 - destruct Read as [Address Mode]. have [A [B [D E]]]:=actual_reads_compatible view Address Mode.
   rewrite A. reflexivity.
Qed.
Theorem actual_cross_edge_write_data {choices dut_phase dut_previous dut_inputs dut_states reference_phase reference_previous reference_inputs reference_states}
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices dut_phase dut_previous dut_inputs dut_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices reference_phase reference_previous reference_inputs reference_states) op :
 normal_write_support op (ActualRegisterLane.ActualRegisterLane.lane_store dut) (ActualRegisterLane.ActualRegisterLane.lane_store reference) ->
 old_relation op (ActualRegisterLane.ActualRegisterLane.lane_store dut) (ActualRegisterLane.ActualRegisterLane.lane_store reference) ->
 Store.acc 43706%num (ActualRegisterLane.ActualRegisterLane.lane_store dut)=Store.acc 9834%num (ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 intros [Class [Active [Operation [Selected [Source Read]]]]] Old.
 rewrite (MscratchWriteDataMath.MscratchWriteDataMath.actual_write_operation dut op Active (operation_class op Class) Operation).
 rewrite (reference_selected_update reference op Class Selected Read).
 exact (formulas_agree op _ _ Class Old Source).
Qed.
Theorem actual_cross_edge_register_write {choices inputs dut_result dut_phase dut_previous dut_inputs reference_phase reference_previous reference_inputs reference_states}
 (dut:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices dut_phase dut_previous dut_inputs (LoCircuit.LoCircuit.final_state dut_result))
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices reference_phase reference_previous reference_inputs reference_states) op :
 generated_lo_run choices inputs=Some dut_result ->
 is_zero (Store.acc 41544%num (ActualRegisterLane.ActualRegisterLane.lane_store dut))=true ->
 normal_write_support op (ActualRegisterLane.ActualRegisterLane.lane_store dut) (ActualRegisterLane.ActualRegisterLane.lane_store reference) ->
 old_relation op (ActualRegisterLane.ActualRegisterLane.lane_store dut) (ActualRegisterLane.ActualRegisterLane.lane_store reference) ->
 Store.acc 41899%num (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state dut))=Store.acc 9834%num (ActualRegisterLane.ActualRegisterLane.lane_store reference).
Proof.
 intros Run Reset Support Old. have [Class [Active Rest]]:=Support.
 rewrite (MscratchMaskedData.MscratchMaskedData.write_from_run dut Run Reset Active).
 exact (actual_cross_edge_write_data dut reference op Support Old).
Qed.
Print Assumptions actual_cross_edge_write_data.
Print Assumptions actual_cross_edge_register_write.
End CSRProofSupportMscratchSimulation.
