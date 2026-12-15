From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MisaReferenceActualChoice MisaSelectedRegisterControl MisaSelectedImmediateControl MisaSelectedImmediateMore CSRRegisterSourceKindDecode.
Module MisaSelectedCSRFields.




Definition code op:=match op with NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.RW=>1|NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.RS=>2|NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.RC=>3|NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.RWI=>5|NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.RSI=>6|NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.RCI=>7 end.
Lemma code_class op:List.In(code op)NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations.
Proof. destruct op;cbn[code NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations List.In];tauto. Qed.
Theorem selected_fields {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_10205(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Some op ->
 NutProof.CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern(code op)(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) /\
 Store.acc 15513%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 12 769 /\
 Store.acc 21679%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 destruct op.
 - exact(MisaSelectedRegisterControl.MisaSelectedRegisterControl.selected_rw_fields view).
 - exact(MisaSelectedRegisterControl.MisaSelectedRegisterControl.selected_rs_fields view).
 - exact(MisaSelectedRegisterControl.MisaSelectedRegisterControl.selected_rc_fields view).
 - exact(MisaSelectedImmediateControl.MisaSelectedImmediateControl.selected_csrrwi_fields view).
 - exact(MisaSelectedImmediateMore.MisaSelectedImmediateMore.selected_rsi_fields view).
 - exact(MisaSelectedImmediateMore.MisaSelectedImmediateMore.selected_rci_fields view).
Qed.
Corollary selected_address {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_10205(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Some op ->Store.acc 15513%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 12 769.
Proof. move=>Selected. exact(proj1(proj2(proj2(proj2(selected_fields view op Selected))))). Qed.
Print Assumptions selected_address.
End MisaSelectedCSRFields.
