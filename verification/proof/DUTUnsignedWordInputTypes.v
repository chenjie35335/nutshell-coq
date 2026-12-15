From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require DUTDivideControl MDUDividerPortTransport TypeFlowCertificates ParameterizedRFTransitionCone MDUDividerAbsoluteValue MDUDividerDividendAbsoluteValue DUTDivideInputFacts.
Module DUTUnsignedWordInputTypes.





Definition frontier:seq(VarOrder.T*fgtyp):=[::(41547%num,Fuint 7);(41549%num,Fuint 64);(41548%num,Fuint 64)].
Definition types:=TypeFlowCertificates.propagate_node_types NutProof.MDUDividerPortBindings.MDUDividerPortBindings.nodes(TypeFlowCertificates.frontier_type_table frontier).
Lemma checked:TypeFlowCertificates.check_type_targets[::44454%num;44453%num;44452%num;44446%num;44445%num;44444%num;44389%num;44387%num](Fuint 64)types=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutProof.MDUDividerPortBindings.MDUDividerPortBindings.nodes.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem field_type id:
 List.In id[::44454%num;44453%num;44452%num;44446%num;44445%num;44444%num;44389%num;44387%num] ->
 TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have Check:=checked. unfold types in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound frontier NutProof.MDUDividerPortBindings.MDUDividerPortBindings.nodes
 [::44454%num;44453%num;44452%num;44446%num;44445%num;44444%num;44389%num;44387%num]
 (Fuint 64)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view));[| |exact Check|exact Member].
 - repeat(apply List.Forall_cons;[apply MDUInputPorts.MDUInputPorts.field_type;cbn[MDUInputPorts.MDUInputPorts.fields List.In];tauto|]). constructor.
 - apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   exact(MDUDividerPortTransport.MDUDividerPortTransport.actual_nodes view).
Qed.
End Actual.
Print Assumptions field_type.
End DUTUnsignedWordInputTypes.
