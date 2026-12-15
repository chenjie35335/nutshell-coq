From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTDivideControlBindings MDUInputPortFacts ValueFlowTypedTargets.
Module DUTDivideControl.




Definition tags:seq nat:=[::4;5;6;7;12;13;14;15].
Definition quotient_tags:seq nat:=[::4;5;12;13].
Definition remainder tag:=(tag==6)||(tag==7)||(tag==14)||(tag==15).
Definition signed tag:=(tag==4)||(tag==6)||(tag==12)||(tag==14).
Definition word tag:=8<=tag.
Definition frontier tag:seq(VarOrder.T*(fgtyp*bits)):=[::(41547%num,(Fuint 7,from_nat 7 tag))].
Definition fields tag:seq(VarOrder.T*bool):=[::(44382%num,true);(44427%num,word tag);(44436%num,remainder tag);(44385%num,signed tag)].
Lemma certificate tag:List.In tag tags ->all(fun field=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target field.1(Fuint 1)[::field.2](NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier tag)NutProof.DUTDivideControlBindings.DUTDivideControlBindings.statements))(fields tag)=true.
Proof.
 move=>Member. unfold tags in Member.
 repeat(destruct Member as[Same|Member];[subst tag;vm_compute;reflexivity|]). contradiction.
Qed.
Lemma quotient_tag tag:List.In tag quotient_tags ->List.In tag tags /\remainder tag=false.
Proof.
 move=>Member. unfold quotient_tags in Member.
 repeat(destruct Member as[Same|Member];[subst tag;split;[cbn[tags List.In];tauto|reflexivity]|]). contradiction.
Qed.
Lemma node_tags:all(fun st=>match st with Snode _ _=>true|_=>false end)NutProof.DUTDivideControlBindings.DUTDivideControlBindings.statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque NutProof.DUTDivideControlBindings.DUTDivideControlBindings.statements NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow.
Theorem control_value {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)tag id bit:
 List.In tag tags ->Store.acc 41547%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 List.In(id,bit)(fields tag) ->Store.acc id(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=>Selected Function Member.
 have Frontiers:NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)(frontier tag).
 { constructor;last constructor. split;last exact Function.
   apply MDUInputPortFacts.MDUInputPortFacts.field_type. cbn[MDUInputPortFacts.MDUInputPortFacts.fields List.In];tauto. }
 have Equations:List.Forall(NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))NutProof.DUTDivideControlBindings.DUTDivideControlBindings.statements.
 { apply List.Forall_forall. move=>st In.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags In.
   have Pending:=NutProof.DUTDivideControlBindings.DUTDivideControlBindings.pending st In. destruct st;try discriminate Tag. exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending). }
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _(certificate tag Selected)Member.
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)Frontiers Equations Check)).
Qed.
Print Assumptions control_value.
End DUTDivideControl.
