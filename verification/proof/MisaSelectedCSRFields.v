From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MisaReferenceActualChoice MisaSelectedRegisterControl MisaSelectedImmediateControl MisaSelectedImmediateMore CSRRegisterSourceKindDecode.
Module MisaSelectedCSRFields.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module D:=CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.
Definition code op:=match op with S.RW=>1|S.RS=>2|S.RC=>3|S.RWI=>5|S.RSI=>6|S.RCI=>7 end.
Lemma code_class op:List.In(code op)D.operations.
Proof. destruct op;cbn[code D.operations List.In];tauto. Qed.
Theorem selected_fields {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)op:
 S.choice_10205(A.lane_store view)=Some op ->
 D.pattern(code op)(Store.acc 14936%num(A.lane_store view)) /\
 is_zero(Store.acc 9772%num(A.lane_store view))=false /\
 Store.acc 14936%num(A.lane_store view)=Store.acc 9773%num(A.lane_store view) /\
 Store.acc 15513%num(A.lane_store view)=from_nat 12 769 /\
 Store.acc 21679%num(A.lane_store view)=extract 19 15(Store.acc 14936%num(A.lane_store view)).
Proof.
 destruct op.
 - exact(MisaSelectedRegisterControl.MisaSelectedRegisterControl.selected_rw_fields view).
 - exact(MisaSelectedRegisterControl.MisaSelectedRegisterControl.selected_rs_fields view).
 - exact(MisaSelectedRegisterControl.MisaSelectedRegisterControl.selected_rc_fields view).
 - exact(MisaSelectedImmediateControl.MisaSelectedImmediateControl.selected_csrrwi_fields view).
 - exact(MisaSelectedImmediateMore.MisaSelectedImmediateMore.selected_rsi_fields view).
 - exact(MisaSelectedImmediateMore.MisaSelectedImmediateMore.selected_rci_fields view).
Qed.
Corollary selected_address {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)op:
 S.choice_10205(A.lane_store view)=Some op ->Store.acc 15513%num(A.lane_store view)=from_nat 12 769.
Proof. move=>Selected. exact(proj1(proj2(proj2(proj2(selected_fields view op Selected))))). Qed.
Print Assumptions selected_address.
End MisaSelectedCSRFields.
