From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IBFExtraOffsetTwoAdvance IBFCarryAbsenceControl DUTIBFIdleSelection DUTIBFAlignedWords DUTIBFInputTypes DUTIBFControlFields ReferenceImmediateMuxSemantics TypeFlowCertificates.
Module IBFWaitingOffsetTypes.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module G:=IBFExtraOffsetTwoAdvance.IBFExtraOffsetTwoAdvance.
Module Types:=IBFCarryAbsenceControl.IBFCarryAbsenceControl.
Module Fields:=DUTIBFControlFields.DUTIBFControlFields.
Definition frontier:seq(VarOrder.T*fgtyp):=(51292%num,Fuint 3)::Types.frontier.
Definition targets:seq VarOrder.T:=[::51353%num;51368%num].
Lemma certificate:TypeFlowCertificates.check_type_targets targets(Fuint 3)
 (TypeFlowCertificates.propagate_node_types G.nodes(TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma actual_type{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)id:
 List.In id targets ->TE.vtyp id(V.view_types view)=Fuint 3.
Proof.
 move=>Member.
 have[Encoding _]:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view(76,7)51324%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 51527%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))(erefl _)(erefl true).
 change(TE.vtyp 51324%num(V.view_types view)=Fuint 1)in Encoding.
 have Front:TypeFlowCertificates.frontier_type_facts(V.view_types view)frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,frontier,Types.frontier.
   constructor;first exact(DUTIBFInputTypes.DUTIBFInputTypes.field_type view 51292%num(Fuint 3)ltac:(cbn[DUTIBFInputTypes.DUTIBFInputTypes.typed_fields List.In];tauto)).
   constructor;first exact(DUTIBFIdleSelection.DUTIBFIdleSelection.state_type view).
   constructor;first exact(DUTIBFAlignedWords.DUTIBFAlignedWords.field_type view 51406%num(Fuint 3)ltac:(cbn[DUTIBFAlignedWords.DUTIBFAlignedWords.fields List.In];tauto)).
   constructor;first exact Encoding.
   constructor;first exact(Fields.field_type view 46500%num(Fuint 4)ltac:(cbn[Fields.typed_fields List.In];tauto)).
   constructor;first exact(Fields.field_type view 46570%num(Fuint 1)ltac:(cbn[Fields.typed_fields List.In];tauto)).
   constructor;first exact(Fields.field_type view 46226%num(Fuint 1)ltac:(cbn[Fields.typed_fields List.In];tauto)).
   constructor;first exact(Fields.field_type view 46490%num(Fuint 1)ltac:(cbn[Fields.typed_fields List.In];tauto)).
   constructor;first exact(Fields.field_type view 46488%num(Fuint 1)ltac:(cbn[Fields.typed_fields List.In];tauto)). constructor. }
 have Equations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](V.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)G.nodes(G.equations view).
 exact(TypeFlowCertificates.checked_type_targets_sound frontier G.nodes targets(Fuint 3) _ Front Equations certificate id Member).
Qed.
Print Assumptions actual_type.
End IBFWaitingOffsetTypes.
