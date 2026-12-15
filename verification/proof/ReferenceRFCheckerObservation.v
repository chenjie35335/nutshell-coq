From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualFlatEdgeView ActualRegisterLane ReferenceRFSharedMetadata ReferenceRFSharedASTCertificates.
Module ReferenceRFCheckerObservation.



Definition fields := map (fun p=>(NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.checker_next_output p,Fuint 64)) NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes.
Lemma initial_types : all OX_T.wire_initial_check fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (OX_X.type_node_outside kv.1) lo_module_0_stmts) fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma pending_filter : all (fun p=>x0_pending_filter
 (@Sfcnct VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.checker_next_output p) (@Eref VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_output p)))) NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids OX_C.type_env TE.vtyp NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes.
Lemma port_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) p :
 List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes -> TE.vtyp (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.checker_next_output p) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=> Member.
 have Field : List.In (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.checker_next_output p,Fuint 64) fields.
 { exact (List.in_map _ _ _ Member). }
 have Initial:=OX_N.all_list_member _ _ _ _ initial_types Field.
 have Outside:=OX_N.all_list_member _ _ _ _ type_frames Field.
 cbn [OX_T.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view _ _ Initial Outside).
Qed.
Lemma port_pending p : List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 List.In (@Sfcnct VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.checker_next_output p) (@Eref VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_output p)))
 (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold OX_C.pending. apply List.filter_In. split.
 - apply (NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_statement_member p _ Member).
   unfold NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_statements. do 3 right. left. reflexivity.
 - exact (OX_N.all_list_member _ _ _ _ pending_filter Member).
Qed.
Local Opaque OX_C.pending.
Theorem checker_from_reference_next {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) p : List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.checker_next_output p) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.fit (Fuint 64) (Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_output p) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Member.
 exact (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view
 (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.checker_next_output p) (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_output p) 64 (port_pending p Member) (port_type view p Member)).
Qed.
Print Assumptions checker_from_reference_next.
End ReferenceRFCheckerObservation.
