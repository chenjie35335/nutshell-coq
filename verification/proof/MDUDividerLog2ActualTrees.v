From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerLog2ActualLeaves MDUDividerLog2ActualCombine MDUDividerLog2ActualSplit MDUDividerLog2BranchesBindings.
Module MDUDividerLog2ActualTrees.







Ltac member:=apply NutProof.MDUDividerLog2BranchesBindings.MDUDividerLog2BranchesBindings.pending;cbn[NutProof.MDUDividerLog2BranchesBindings.MDUDividerLog2BranchesBindings.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem branch_44839:
 TE.vtyp 44839%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 44839%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 44839%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 3(Store.acc 44869%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 2 44869%num 44868%num 44863%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_0 view.
 have[LoType[LoWidth LoValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_1 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 2(Store.acc 44869%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 2(Store.acc 44869%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44868%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 2)44858%num 44857%num 44856%num 44855%num 44839%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44838:
 TE.vtyp 44838%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 44838%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 44838%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 3(Store.acc 44854%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 2 44854%num 44853%num 44848%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_2 view.
 have[LoType[LoWidth LoValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_3 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44853%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 2(Store.acc 44854%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 2(Store.acc 44854%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44853%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 2)44843%num 44842%num 44841%num 44840%num 44838%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44800:
 TE.vtyp 44800%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\
 size(Store.acc 44800%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 4 /\
 to_Zpos(Store.acc 44800%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 4(Store.acc 44870%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 3 44870%num 44869%num 44854%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44839.
 have[LoType[LoWidth LoValue]]:=branch_44838.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44869%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 3(Store.acc 44870%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 3(Store.acc 44870%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44869%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 3)44839%num 44838%num 44837%num 44836%num 44800%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44804:
 TE.vtyp 44804%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 44804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 44804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 3(Store.acc 44834%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 2 44834%num 44833%num 44828%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_4 view.
 have[LoType[LoWidth LoValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_5 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44833%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 2(Store.acc 44834%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 2(Store.acc 44834%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44833%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 2)44823%num 44822%num 44821%num 44820%num 44804%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44803:
 TE.vtyp 44803%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 44803%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 44803%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 3(Store.acc 44819%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 2 44819%num 44818%num 44813%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_6 view.
 have[LoType[LoWidth LoValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_7 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44818%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 2(Store.acc 44819%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 2(Store.acc 44819%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44818%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 2)44808%num 44807%num 44806%num 44805%num 44803%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44799:
 TE.vtyp 44799%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\
 size(Store.acc 44799%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 4 /\
 to_Zpos(Store.acc 44799%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 4(Store.acc 44835%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 3 44835%num 44834%num 44819%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44804.
 have[LoType[LoWidth LoValue]]:=branch_44803.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44834%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 3(Store.acc 44835%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 3(Store.acc 44835%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44834%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 3)44804%num 44803%num 44802%num 44801%num 44799%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44721:
 TE.vtyp 44721%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\
 size(Store.acc 44721%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 5 /\
 to_Zpos(Store.acc 44721%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 5(Store.acc 44871%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 4 44871%num 44870%num 44835%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44800.
 have[LoType[LoWidth LoValue]]:=branch_44799.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44870%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 4(Store.acc 44871%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 4(Store.acc 44871%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44870%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 4)44800%num 44799%num 44798%num 44797%num 44721%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44764:
 TE.vtyp 44764%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 44764%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 44764%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 3(Store.acc 44794%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 2 44794%num 44793%num 44788%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_8 view.
 have[LoType[LoWidth LoValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_9 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44793%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 2(Store.acc 44794%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 2(Store.acc 44794%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44793%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 2)44783%num 44782%num 44781%num 44780%num 44764%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44763:
 TE.vtyp 44763%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 44763%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 44763%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 3(Store.acc 44779%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 2 44779%num 44778%num 44773%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_10 view.
 have[LoType[LoWidth LoValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_11 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44778%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 2(Store.acc 44779%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 2(Store.acc 44779%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44778%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 2)44768%num 44767%num 44766%num 44765%num 44763%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44725:
 TE.vtyp 44725%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\
 size(Store.acc 44725%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 4 /\
 to_Zpos(Store.acc 44725%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 4(Store.acc 44795%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 3 44795%num 44794%num 44779%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44764.
 have[LoType[LoWidth LoValue]]:=branch_44763.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44794%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 3(Store.acc 44795%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 3(Store.acc 44795%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44794%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 3)44764%num 44763%num 44762%num 44761%num 44725%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44729:
 TE.vtyp 44729%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 44729%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 44729%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 3(Store.acc 44759%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 2 44759%num 44758%num 44753%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_12 view.
 have[LoType[LoWidth LoValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_13 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44758%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 2(Store.acc 44759%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 2(Store.acc 44759%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44758%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 2)44748%num 44747%num 44746%num 44745%num 44729%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44728:
 TE.vtyp 44728%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 44728%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 44728%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 3(Store.acc 44744%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 2 44744%num 44743%num 44738%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_14 view.
 have[LoType[LoWidth LoValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_15 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44743%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 2(Store.acc 44744%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 2(Store.acc 44744%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44743%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 2)44733%num 44732%num 44731%num 44730%num 44728%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44724:
 TE.vtyp 44724%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\
 size(Store.acc 44724%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 4 /\
 to_Zpos(Store.acc 44724%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 4(Store.acc 44760%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 3 44760%num 44759%num 44744%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44729.
 have[LoType[LoWidth LoValue]]:=branch_44728.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44759%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 3(Store.acc 44760%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 3(Store.acc 44760%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44759%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 3)44729%num 44728%num 44727%num 44726%num 44724%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44720:
 TE.vtyp 44720%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\
 size(Store.acc 44720%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 5 /\
 to_Zpos(Store.acc 44720%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 5(Store.acc 44796%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 4 44796%num 44795%num 44760%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44725.
 have[LoType[LoWidth LoValue]]:=branch_44724.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44795%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 4(Store.acc 44796%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 4(Store.acc 44796%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44795%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 4)44725%num 44724%num 44723%num 44722%num 44720%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44717:
 TE.vtyp 44717%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 /\
 size(Store.acc 44717%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 6 /\
 to_Zpos(Store.acc 44717%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 6(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 5 44501%num 44871%num 44796%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44721.
 have[LoType[LoWidth LoValue]]:=branch_44720.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44871%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 5(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 5(Store.acc 44501%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44871%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 5)44721%num 44720%num 44719%num 44718%num 44717%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44682:
 TE.vtyp 44682%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 44682%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 44682%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 3(Store.acc 44712%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 2 44712%num 44711%num 44706%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_16 view.
 have[LoType[LoWidth LoValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_17 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44711%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 2(Store.acc 44712%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 2(Store.acc 44712%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44711%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 2)44701%num 44700%num 44699%num 44698%num 44682%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44681:
 TE.vtyp 44681%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 44681%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 44681%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 3(Store.acc 44697%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 2 44697%num 44696%num 44691%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_18 view.
 have[LoType[LoWidth LoValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_19 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44696%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 2(Store.acc 44697%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 2(Store.acc 44697%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44696%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 2)44686%num 44685%num 44684%num 44683%num 44681%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44643:
 TE.vtyp 44643%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\
 size(Store.acc 44643%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 4 /\
 to_Zpos(Store.acc 44643%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 4(Store.acc 44713%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 3 44713%num 44712%num 44697%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44682.
 have[LoType[LoWidth LoValue]]:=branch_44681.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44712%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 3(Store.acc 44713%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 3(Store.acc 44713%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44712%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 3)44682%num 44681%num 44680%num 44679%num 44643%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44647:
 TE.vtyp 44647%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 44647%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 44647%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 3(Store.acc 44677%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 2 44677%num 44676%num 44671%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_20 view.
 have[LoType[LoWidth LoValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_21 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44676%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 2(Store.acc 44677%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 2(Store.acc 44677%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44676%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 2)44666%num 44665%num 44664%num 44663%num 44647%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44646:
 TE.vtyp 44646%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 44646%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 44646%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 3(Store.acc 44662%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 2 44662%num 44661%num 44656%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_22 view.
 have[LoType[LoWidth LoValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_23 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44661%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 2(Store.acc 44662%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 2(Store.acc 44662%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44661%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 2)44651%num 44650%num 44649%num 44648%num 44646%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44642:
 TE.vtyp 44642%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\
 size(Store.acc 44642%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 4 /\
 to_Zpos(Store.acc 44642%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 4(Store.acc 44678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 3 44678%num 44677%num 44662%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44647.
 have[LoType[LoWidth LoValue]]:=branch_44646.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44677%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 3(Store.acc 44678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 3(Store.acc 44678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44677%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 3)44647%num 44646%num 44645%num 44644%num 44642%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44564:
 TE.vtyp 44564%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\
 size(Store.acc 44564%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 5 /\
 to_Zpos(Store.acc 44564%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 5(Store.acc 44714%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 4 44714%num 44713%num 44678%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44643.
 have[LoType[LoWidth LoValue]]:=branch_44642.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44713%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 4(Store.acc 44714%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 4(Store.acc 44714%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44713%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 4)44643%num 44642%num 44641%num 44640%num 44564%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44607:
 TE.vtyp 44607%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 44607%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 44607%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 3(Store.acc 44637%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 2 44637%num 44636%num 44631%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_24 view.
 have[LoType[LoWidth LoValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_25 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44636%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 2(Store.acc 44637%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 2(Store.acc 44637%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44636%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 2)44626%num 44625%num 44624%num 44623%num 44607%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44606:
 TE.vtyp 44606%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 44606%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 44606%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 3(Store.acc 44622%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 2 44622%num 44621%num 44616%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_26 view.
 have[LoType[LoWidth LoValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_27 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44621%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 2(Store.acc 44622%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 2(Store.acc 44622%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44621%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 2)44611%num 44610%num 44609%num 44608%num 44606%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44568:
 TE.vtyp 44568%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\
 size(Store.acc 44568%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 4 /\
 to_Zpos(Store.acc 44568%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 4(Store.acc 44638%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 3 44638%num 44637%num 44622%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44607.
 have[LoType[LoWidth LoValue]]:=branch_44606.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44637%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 3(Store.acc 44638%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 3(Store.acc 44638%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44637%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 3)44607%num 44606%num 44605%num 44604%num 44568%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44572:
 TE.vtyp 44572%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 44572%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 44572%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 3(Store.acc 44602%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 2 44602%num 44601%num 44596%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_28 view.
 have[LoType[LoWidth LoValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_29 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44601%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 2(Store.acc 44602%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 2(Store.acc 44602%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44601%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 2)44591%num 44590%num 44589%num 44588%num 44572%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44571:
 TE.vtyp 44571%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 44571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 44571%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 3(Store.acc 44587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 2 44587%num 44586%num 44581%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_30 view.
 have[LoType[LoWidth LoValue]]:=NutProof.MDUDividerLog2ActualLeaves.MDUDividerLog2ActualLeaves.leaf_31 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44586%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 2(Store.acc 44587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 2(Store.acc 44587%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44586%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 2)44576%num 44575%num 44574%num 44573%num 44571%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44567:
 TE.vtyp 44567%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4 /\
 size(Store.acc 44567%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 4 /\
 to_Zpos(Store.acc 44567%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 4(Store.acc 44603%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 3 44603%num 44602%num 44587%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44572.
 have[LoType[LoWidth LoValue]]:=branch_44571.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44602%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 3(Store.acc 44603%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 3(Store.acc 44603%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44602%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 3)44572%num 44571%num 44570%num 44569%num 44567%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44563:
 TE.vtyp 44563%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\
 size(Store.acc 44563%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 5 /\
 to_Zpos(Store.acc 44563%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 5(Store.acc 44639%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 4 44639%num 44638%num 44603%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44568.
 have[LoType[LoWidth LoValue]]:=branch_44567.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44638%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 4(Store.acc 44639%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 4(Store.acc 44639%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44638%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 4)44568%num 44567%num 44566%num 44565%num 44563%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44560:
 TE.vtyp 44560%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 6 /\
 size(Store.acc 44560%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 6 /\
 to_Zpos(Store.acc 44560%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=NutProof.MDUDividerLog2Math.MDUDividerLog2Math.index 6(Store.acc 44715%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutProof.MDUDividerLog2ActualSplit.MDUDividerLog2ActualSplit.actual_split view 5 44715%num 44714%num 44639%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44564.
 have[LoType[LoWidth LoValue]]:=branch_44563.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 44714%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=is_zero(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.upper 5(Store.acc 44715%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutProof.MDUDividerLog2ActualCombine.MDUDividerLog2ActualCombine.actual_combine view 5(Store.acc 44715%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))44714%num(NutProof.MDUDividerLog2Math.MDUDividerLog2Math.width 5)44564%num 44563%num 44562%num 44561%num 44560%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
End Actual.
Print Assumptions branch_44717.
Print Assumptions branch_44560.
End MDUDividerLog2ActualTrees.
