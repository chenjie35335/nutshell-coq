From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MisaReferenceNext ReferenceMisaCSRRWIZimm ReferenceMisaCSRRWIAddress MscratchWDataReferenceMath ActualSelectedNodeEquations TypeFlowCertificates ReferenceInstructionNormalization MisaReferenceOutputBindings MisaRegisterBindings MisaRegisterStep NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes ParameterizedRFTransitionCone.
Module ReferenceMisaCSRRWICommit.
Module C:=LoCircuit.LoCircuit.
Module L:=LoFirrtl.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module B:=MisaReferenceOutputBindings.MisaReferenceOutputBindings.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Definition instruction : bits := [::true;true;false;false;true;true;true;false;false;false;false;false;true;false;true;true;false;false;false;false;true;false;false;false;false;false;false;false;true;true;false;false].
Lemma output_type {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) : TE.vtyp (9848%num) (V.view_types view)=Fuint 64.
Proof.
 destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=B.canonical_wire. unfold B.checked_wire in Check. rewrite Run in Check. move/eqP:Check=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run (9848%num) (Fuint 64) Found).
Qed.
Lemma init_type {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) : TE.vtyp (9849%num) (V.view_types view)=Fuint 64.
Proof.
 pose te:=V.view_types view. pose store:=C.current_values (V.view_state view).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view B.nodes B.source_nodes B.node_pending.
 have Equations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store B.nodes Facts.
 have Front:TypeFlowCertificates.frontier_type_facts te [::] by constructor.
 have Types:=TypeFlowCertificates.checked_type_targets_sound [::] B.nodes [::(9849%num)] (Fuint 64) te Front Equations B.cert64.
 exact (Types (9849%num) (or_introl Logic.eq_refl)).
Qed.
Theorem actual_write_one {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (9772%num) (C.current_values (V.view_state view)))=false ->
 Store.acc (14936%num) (C.current_values (V.view_state view))=instruction ->
 Store.acc (9848%num) (C.current_values (V.view_state view))=from_nat 64 1.
Proof.
 move=>Valid Instruction.
 have Address:=ReferenceMisaCSRRWIAddress.ReferenceMisaCSRRWIAddress.actual_csrrwi_address view Valid Instruction.
 have Select:=MisaReferenceNext.MisaReferenceNext.actual_csrrwi_select view Valid Instruction Address.
 have Source:=ReferenceMisaCSRRWIZimm.ReferenceMisaCSRRWIZimm.actual_csrrwi_zimm_one view Valid Instruction.
 have Wire:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view (9848%num) (10205%num) 64
 ltac:(apply B.pending;unfold B.statements;do 16 right;left;reflexivity) (output_type view).
 rewrite Wire Select (MscratchWDataReferenceMath.MscratchWDataReferenceMath.reference_csrrwi view) Source.
 reflexivity.
Qed.
Theorem actual_register_next_one {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (8902%num) (C.current_values (V.view_state view)))=true ->
 is_zero (Store.acc (9772%num) (C.current_values (V.view_state view)))=false ->
 Store.acc (14936%num) (C.current_values (V.view_state view))=instruction ->
 Store.acc (9697%num) (C.next_registers (V.view_state view))=from_nat 64 1.
Proof.
 move=>Reset Valid Instruction.
 have Write:=actual_write_one view Valid Instruction.
 rewrite MisaRegisterStep.MisaRegisterStep.misa_reference_next.
 unfold MisaRegisterBindings.MisaRegisterBindings.misa_reference_driver_body.
 rewrite P.value_mux. cbn [L.type_of_fexpr]. rewrite (init_type view) (output_type view) !P.value_ref Reset /= zext0 Write.
 reflexivity.
Qed.
Theorem actual_raw_guarded_write {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (9772%num) (C.current_values (V.view_state view)))=false ->
 Store.acc (9773%num) (C.current_values (V.view_state view))=instruction ->
 ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked (C.current_values (V.view_state view))=false ->
 Store.acc (9848%num) (C.current_values (V.view_state view))=from_nat 64 1.
Proof.
 move=>Valid Raw Guard. apply (actual_write_one view Valid).
 by rewrite (ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view) Valid Guard Raw.
Qed.
Print Assumptions actual_write_one.
Print Assumptions actual_register_next_one.
Print Assumptions actual_raw_guarded_write.
End ReferenceMisaCSRRWICommit.
