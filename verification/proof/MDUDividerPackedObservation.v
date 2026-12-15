From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoFormalExpr.
From NutProof Require MDUDividerDatapathActual MDUDividerShiftWidth MDUDividerPackedInvariantMath.
Module MDUDividerPackedObservation.





Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma high_width:size(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 65.
Proof. by rewrite(proj1(NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.shift_parts view))size_extract. Qed.
Lemma low_width:size(Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 64.
Proof. by rewrite(proj2(NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.shift_parts view))size_extract. Qed.
Theorem remainder_value:
 to_Zpos(Store.acc 44515%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=(to_Zpos(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))/2)%Z.
Proof.
 have Rem:=NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.extract_value view 44515%num 44521%num 64 1 ltac:(cbn[NutProof.MDUDividerDatapathBindings.MDUDividerDatapathBindings.statements List.In];tauto).
 change(Store.acc 44515%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=high 64(low 65(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Rem.
 have Keep:low 65(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
 { by rewrite -{1}high_width low_size. }
 rewrite Keep in Rem.
 have Divide:=@to_Zpos_div_pow2(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))1.
 rewrite high_width in Divide.
 change((to_Zpos(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))/2)%Z=to_Zpos(high 64(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))))in Divide.
 rewrite Rem. exact(Logic.eq_sym Divide).
Qed.
End Actual.
Theorem actual_parts choices k states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 to_Zpos(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=(to_Zpos(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))/NutProof.MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.radix)%Z /\
 to_Zpos(Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=(to_Zpos(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))mod NutProof.MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.radix)%Z /\
 to_Zpos(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=
 (to_Zpos(Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))*NutProof.MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.radix+to_Zpos(Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))%Z.
Proof.
 move=>History.
 have Width:=MDUDividerShiftWidth.MDUDividerShiftWidth.history_width choices k states tokens stores History previous inputs view.
 have Keep:low 129(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
 { by rewrite -{1}Width low_size. }
 have High:Store.acc 44521%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=high 65(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite(proj1(NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.shift_parts view)). change(high 65(low 129(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=high 65(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))). by rewrite Keep. }
 have Low:Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=low 64(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite(proj2(NutProof.MDUDividerDatapathActual.MDUDividerDatapathActual.shift_parts view)). exact(Logic.eq_sym(@low_as_extract 64 _ Logic.eq_refl)). }
 have Divide:=@to_Zpos_div_pow2(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))64.
 rewrite Width in Divide.
 have Modulo:=@to_Zpos_mod_pow2(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))64.
 have Split:=@to_Zpos_low_high(Store.acc 44507%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))64 65 ltac:(by rewrite Width).
 split.
 - rewrite High. exact(Logic.eq_sym Divide).
 - split.
   + rewrite Low. exact(Logic.eq_sym Modulo).
   + rewrite High Low. exact(Logic.eq_trans Split(Z.add_comm _ _)).
Qed.
Print Assumptions remainder_value.
Print Assumptions actual_parts.
End MDUDividerPackedObservation.
