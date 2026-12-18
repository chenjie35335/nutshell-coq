From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets.
From NutFixed Require Import CheckerRows CheckerSnapshot CheckerWiring ActualEdgeSnapshot MemoryDataCapture MemoryDataSizes.
Module MemoryWidthCode.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane MemoryDataCapture.MemoryDataCapture MemoryDataCapture.MemoryDataCapture.Map.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma size_path:chain S.table S.base regs 3 101%num 8572%num [::93896].
Proof. vm_compute;reflexivity. Qed.
(* Extra values 4..7 select the default of both original 4-entry size
   decoders. Keep them in the trace, without imposing a legality premise. *)
Definition high_inputs a b:seq (VarOrder.T*(fgtyp*bits)):=[::(101%num,(Fuint 3,[::a;b;true]))].
Lemma high_1851 a b : ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target
 (1851%num) (Fuint 7) (zeros 7)
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (high_inputs a b) nodes)=true.
Proof. destruct a,b;vm_compute;reflexivity. Qed.
Lemma high_1834 a b : ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target
 (1834%num) (Fuint 7) (zeros 7)
 (ValueFlowCertificates.ValueFlowCertificates.run_value_flow (high_inputs a b) nodes)=true.
Proof. destruct a,b;vm_compute;reflexivity. Qed.
Theorem actual_high {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) a b :
 Store.acc (101%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view))=[::a;b;true] ->
 Store.acc (1851%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view))=zeros 7 /\
 Store.acc (1834%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view))=zeros 7.
Proof.
 move=> Size.
 have Frontiers:ValueFlowCertificates.ValueFlowCertificates.frontier_facts
 (ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) (high_inputs a b).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,high_inputs.
   constructor; last constructor. split; last exact Size.
   apply Cone.wire_type;
   cbn [Cone.wires List.In];tauto. }
 have Equations:List.Forall (ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::]
 (ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view))) nodes.
 { apply List.Forall_forall. move=> st Member.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags Member.
   have Included:=(proj1 (List.Forall_forall _ _) included) st Member.
   have Pending:=Cone.member_pending _ Included.
   destruct st; try discriminate Tag. exact (ActualFlatEdgeView.view_nodes view _ _ Pending). }
 split.
 - exact (proj2 (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::]
 (ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) Frontiers Equations (high_1851 a b))).
 - exact (proj2 (ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::]
 (ActualFlatEdgeView.view_types view)
 (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.view_state view)) Frontiers Equations (high_1834 a b))).
Qed.
Definition extract_size (bs:bits):=match bs with
 | [::a;b;false]=>MemoryDataSizes.MemoryDataSizes.encoded a b
 | _=>zeros 7 end.
Theorem actual {choices phase previous inputs states}
 (v:edge_view choices phase previous inputs states) (load:bool):
 let s:=lane_store v in
 C.fit (Fuint 7) (Store.acc (if load then 1834%num else 1851%num) s)=extract_size (Store.acc 101%num s).
Proof.
 move=> s.
 have W:size (Store.acc 101%num s)=3.
 { rewrite /s (path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) _ _ _ _ size_path) fit_uint_low size_low.
   reflexivity. }
 have [a [b [c Word]]]:exists a b c,Store.acc 101%num s=[::a;b;c].
 { move:W. case:(Store.acc 101%num s)=>[|a [|b [|c [|d z]]]];try discriminate.
   move=> _. by exists a,b,c. }
 rewrite Word. destruct c.
 - have [St Ld]:=actual_high v a b Word.
   destruct load;[rewrite /s /lane_store Ld|rewrite /s /lane_store St];reflexivity.
 have [St Ld]:=actual_width_maps v a b Word.
 destruct load;[rewrite /s /lane_store Ld|rewrite /s /lane_store St];by destruct a,b.
Qed.
Print Assumptions actual.
End MemoryWidthCode.
