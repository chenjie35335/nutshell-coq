From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualFlatEdgeView ActualRegisterLane DUTRFCheckerObservationBindings.
Module DUTRFCheckerObservationTypes.
Definition fields : seq (VarOrder.T * fgtyp) := flatten
 (map (fun i => [::(DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.checker i,Fuint 64);
 (N.of_nat (7846-2*i),Fuint 64);(N.of_nat (8209-i),Fuint 64);
 (DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.bank i,Fuint 64)])
 DUTRFCheckerObservationBindings.DUTRFCheckerObservationBindings.indices).
Lemma initial_types : all OX_T.wire_initial_check fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (OX_X.type_node_outside kv.1) lo_module_0_stmts) fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.pending OX_C.reg_ids OX_C.type_env TE.vtyp.
Theorem field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In (identifier,Fuint 64) fields ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=> Member.
 have Initial:=OX_N.all_list_member _ _ _ _ initial_types Member.
 have Outside:=OX_N.all_list_member _ _ _ _ type_frames Member.
 cbn [OX_T.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier (Fuint 64) Initial Outside).
Qed.
Print Assumptions initial_types.
Print Assumptions type_frames.
Print Assumptions field_type.
End DUTRFCheckerObservationTypes.
