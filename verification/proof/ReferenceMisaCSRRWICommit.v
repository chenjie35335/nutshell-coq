From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MisaReferenceNext ReferenceMisaCSRRWIZimm ReferenceMisaCSRRWIAddress MscratchWDataReferenceMath ActualSelectedNodeEquations TypeFlowCertificates ReferenceInstructionNormalization MisaReferenceOutputBindings MisaRegisterBindings MisaRegisterStep NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone.
Module ReferenceMisaCSRRWICommit.





Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Definition instruction : bits := [::true;true;false;false;true;true;true;false;false;false;false;false;true;false;true;true;false;false;false;false;true;false;false;false;false;false;false;false;true;true;false;false].
Lemma output_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : TE.vtyp (9848%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.canonical_wire. unfold NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.checked_wire in Check. rewrite Run in Check. move/eqP:Check=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run (9848%num) (Fuint 64) Found).
Qed.
Lemma init_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : TE.vtyp (9849%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.nodes NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.source_nodes NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.node_pending.
 have Equations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.nodes Facts.
 have Front:TypeFlowCertificates.frontier_type_facts te [::] by constructor.
 have Types:=TypeFlowCertificates.checked_type_targets_sound [::] NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.nodes [::(9849%num)] (Fuint 64) te Front Equations NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.cert64.
 exact (Types (9849%num) (or_introl Logic.eq_refl)).
Qed.
Theorem actual_write_one {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (9772%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 Store.acc (14936%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=instruction ->
 Store.acc (9848%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 64 1.
Proof.
 move=>Valid Instruction.
 have Address:=ReferenceMisaCSRRWIAddress.ReferenceMisaCSRRWIAddress.actual_csrrwi_address view Valid Instruction.
 have Select:=MisaReferenceNext.MisaReferenceNext.actual_csrrwi_select view Valid Instruction Address.
 have Source:=ReferenceMisaCSRRWIZimm.ReferenceMisaCSRRWIZimm.actual_csrrwi_zimm_one view Valid Instruction.
 have Wire:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9848%num) (10205%num) 64
 ltac:(apply NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.pending;unfold NutProof.MisaReferenceOutputBindings.MisaReferenceOutputBindings.statements;do 16 right;left;reflexivity) (output_type view).
 rewrite Wire Select (MscratchWDataReferenceMath.MscratchWDataReferenceMath.reference_csrrwi view) Source.
 reflexivity.
Qed.
Theorem actual_register_next_one {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (8902%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=true ->
 is_zero (Store.acc (9772%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 Store.acc (14936%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=instruction ->
 Store.acc (9697%num) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 64 1.
Proof.
 move=>Reset Valid Instruction.
 have Write:=actual_write_one view Valid Instruction.
 rewrite MisaRegisterStep.MisaRegisterStep.misa_reference_next.
 unfold MisaRegisterBindings.MisaRegisterBindings.misa_reference_driver_body.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]. rewrite (init_type view) (output_type view) !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Reset /= zext0 Write.
 reflexivity.
Qed.
Theorem actual_raw_guarded_write {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (9772%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 Store.acc (9773%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=instruction ->
 ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=false ->
 Store.acc (9848%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 64 1.
Proof.
 move=>Valid Raw Guard. apply (actual_write_one view Valid).
 by rewrite (ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view) Valid Guard Raw.
Qed.
Print Assumptions actual_write_one.
Print Assumptions actual_register_next_one.
Print Assumptions actual_raw_guarded_write.
End ReferenceMisaCSRRWICommit.
