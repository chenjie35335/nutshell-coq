From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceNarrowRowEffect ReferenceNarrowLoadOperandSum ReferenceMemoryOrdinaryLoadsAddress ReferenceMemoryForwardValidAlignment.
Module ReferenceNarrowReadReady.





Theorem actual_read_ready {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)kind:
 is_zero(Store.acc(ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.guard kind)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->ReferenceNarrowRowEffect.ReferenceNarrowRowEffect.ready kind(ActualRegisterLane.ActualRegisterLane.lane_store view)=true.
Proof.
 destruct kind;move=>ActiveInput Valid.
 - rewrite /ReferenceNarrowRowEffect.ReferenceNarrowRowEffect.ready(ReferenceMemoryForwardValidAlignment.ReferenceMemoryForwardValidAlignment.aligned_32486 view). reflexivity.
 - have Pattern:=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.selected_pattern view DUTLoadFormatGuards.DUTLoadFormatGuards.SignedHalf ActiveInput.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_valid_characterization view. rewrite Valid in Character.
 have /andP[Checker Selected]:=esym Character. move/negPf:Checker=>Checker.
 have Match:andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.lh_row)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.lh_row by rewrite ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.lh_mask ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.lh_literal.
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.lh_row ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.lh_member Match.
 change(Store.acc 32041%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Class.
 have Active:is_zero(Store.acc 32041%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have Z24204:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 24204%num Active Logic.eq_refl Logic.eq_refl.
 have Z24778:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 24778%num Active Logic.eq_refl Logic.eq_refl.
 have Z27167:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 27167%num Active Logic.eq_refl Logic.eq_refl.
 have Z27790:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 27790%num Active Logic.eq_refl Logic.eq_refl.
 have Z28347:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 28347%num Active Logic.eq_refl Logic.eq_refl.
 have Z28704:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 28704%num Active Logic.eq_refl Logic.eq_refl.
 have Z31021:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 31021%num Active Logic.eq_refl Logic.eq_refl.
 have Z31377:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 31377%num Active Logic.eq_refl Logic.eq_refl.
 have Z31682:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 31682%num Active Logic.eq_refl Logic.eq_refl.
 have Z32400:=ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.excluded_zero view 32400%num Active Logic.eq_refl Logic.eq_refl.
unfold ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_selected, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14715, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24298, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24872, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27261, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27884, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28443, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28442, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28800, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28799, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31117, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31116, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31469, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31778, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31777, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32137, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32136, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32480, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14714 in Selected.
 rewrite Z24204 Z24778 Z27167 Z27790 Z28347 Z28704 Z31021 Z31377 Z31682 Active Z32400 in Selected.
 have Aligned:is_zero(Store.acc 32143%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case E:(is_zero(Store.acc 32143%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Selected;first discriminate Selected. exact E. }
   by rewrite /ReferenceNarrowRowEffect.ReferenceNarrowRowEffect.ready Aligned.
 - have Pattern:=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.selected_pattern view DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord ActiveInput.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_valid_characterization view. rewrite Valid in Character.
 have /andP[Checker Selected]:=esym Character. move/negPf:Checker=>Checker.
 have Match:andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.lw_row)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.lw_row by rewrite ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.lw_mask ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.lw_literal.
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.lw_row ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.lw_member Match.
 change(Store.acc 31682%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Class.
 have Active:is_zero(Store.acc 31682%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have Z24204:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 24204%num Active Logic.eq_refl Logic.eq_refl.
 have Z24778:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 24778%num Active Logic.eq_refl Logic.eq_refl.
 have Z27167:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 27167%num Active Logic.eq_refl Logic.eq_refl.
 have Z27790:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 27790%num Active Logic.eq_refl Logic.eq_refl.
 have Z28347:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 28347%num Active Logic.eq_refl Logic.eq_refl.
 have Z28704:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 28704%num Active Logic.eq_refl Logic.eq_refl.
 have Z31021:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 31021%num Active Logic.eq_refl Logic.eq_refl.
 have Z31377:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 31377%num Active Logic.eq_refl Logic.eq_refl.
 have Z32041:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 32041%num Active Logic.eq_refl Logic.eq_refl.
 have Z32400:=ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.excluded_zero view 32400%num Active Logic.eq_refl Logic.eq_refl.
unfold ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_selected, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14715, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24298, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24872, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27261, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27884, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28443, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28442, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28800, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28799, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31117, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31116, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31469, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31778, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31777, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32137, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32136, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32480, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14714 in Selected.
 rewrite Z24204 Z24778 Z27167 Z27790 Z28347 Z28704 Z31021 Z31377 Active Z32041 Z32400 in Selected.
 have Aligned:is_zero(Store.acc 31784%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case E:(is_zero(Store.acc 31784%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Selected;first discriminate Selected. exact E. }
   by rewrite /ReferenceNarrowRowEffect.ReferenceNarrowRowEffect.ready Aligned.
 - reflexivity.
 - have Pattern:=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.selected_pattern view DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedHalf ActiveInput.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_valid_characterization view. rewrite Valid in Character.
 have /andP[Checker Selected]:=esym Character. move/negPf:Checker=>Checker.
 have Match:andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.lhu_row)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.lhu_row by rewrite ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.lhu_mask ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.lhu_literal.
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.lhu_row ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.lhu_member Match.
 change(Store.acc 31021%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Class.
 have Active:is_zero(Store.acc 31021%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have Z24204:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 24204%num Active Logic.eq_refl Logic.eq_refl.
 have Z24778:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 24778%num Active Logic.eq_refl Logic.eq_refl.
 have Z27167:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 27167%num Active Logic.eq_refl Logic.eq_refl.
 have Z27790:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 27790%num Active Logic.eq_refl Logic.eq_refl.
 have Z28347:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 28347%num Active Logic.eq_refl Logic.eq_refl.
 have Z28704:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 28704%num Active Logic.eq_refl Logic.eq_refl.
 have Z31377:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 31377%num Active Logic.eq_refl Logic.eq_refl.
 have Z31682:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 31682%num Active Logic.eq_refl Logic.eq_refl.
 have Z32041:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 32041%num Active Logic.eq_refl Logic.eq_refl.
 have Z32400:=ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.excluded_zero view 32400%num Active Logic.eq_refl Logic.eq_refl.
unfold ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_selected, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14715, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24298, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24872, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27261, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27884, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28443, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28442, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28800, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28799, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31117, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31116, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31469, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31778, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31777, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32137, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32136, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32480, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14714 in Selected.
 rewrite Z24204 Z24778 Z27167 Z27790 Z28347 Z28704 Active Z31377 Z31682 Z32041 Z32400 in Selected.
 have Aligned:is_zero(Store.acc 31123%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case E:(is_zero(Store.acc 31123%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Selected;first discriminate Selected. exact E. }
   by rewrite /ReferenceNarrowRowEffect.ReferenceNarrowRowEffect.ready Aligned.
 - have Pattern:=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.selected_pattern view DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedWord ActiveInput.
 have Character:=ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_valid_characterization view. rewrite Valid in Character.
 have /andP[Checker Selected]:=esym Character. move/negPf:Checker=>Checker.
 have Match:andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.lwu_row)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.lwu_row by rewrite ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.lwu_mask ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.lwu_literal.
 have Class:=ReferenceMemoryForwardValidMask.ReferenceMemoryForwardValidMask.actual_mask_guard view ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.lwu_row ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.lwu_member Match.
 change(Store.acc 28704%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Class.
 have Active:is_zero(Store.acc 28704%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite Class.
 have Z24204:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 24204%num Active Logic.eq_refl Logic.eq_refl.
 have Z24778:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 24778%num Active Logic.eq_refl Logic.eq_refl.
 have Z27167:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 27167%num Active Logic.eq_refl Logic.eq_refl.
 have Z27790:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 27790%num Active Logic.eq_refl Logic.eq_refl.
 have Z28347:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 28347%num Active Logic.eq_refl Logic.eq_refl.
 have Z31021:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 31021%num Active Logic.eq_refl Logic.eq_refl.
 have Z31377:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 31377%num Active Logic.eq_refl Logic.eq_refl.
 have Z31682:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 31682%num Active Logic.eq_refl Logic.eq_refl.
 have Z32041:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 32041%num Active Logic.eq_refl Logic.eq_refl.
 have Z32400:=ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.excluded_zero view 32400%num Active Logic.eq_refl Logic.eq_refl.
unfold ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.load_selected, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14715, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24298, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_24872, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27261, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_27884, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28443, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28442, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28800, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_28799, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31117, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31116, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31469, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31778, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_31777, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32137, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32136, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_32480, ReferenceMemoryValidBoolean.ReferenceMemoryValidBoolean.LoadBits.bit_14714 in Selected.
 rewrite Z24204 Z24778 Z27167 Z27790 Z28347 Active Z31021 Z31377 Z31682 Z32041 Z32400 in Selected.
 have Aligned:is_zero(Store.acc 28806%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case E:(is_zero(Store.acc 28806%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Selected;first discriminate Selected. exact E. }
   by rewrite /ReferenceNarrowRowEffect.ReferenceNarrowRowEffect.ready Aligned.
Qed.
End ReferenceNarrowReadReady.
Print Assumptions ReferenceNarrowReadReady.actual_read_ready.
