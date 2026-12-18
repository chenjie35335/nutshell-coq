From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutFixed Require RFPortJointDivLog2ActualLeaves RFPortJointDivLog2ActualCombine RFPortJointDivLog2ActualSplit RFPortJointDivLog2BranchesBindings.
From NutFixed Require Import FixedNutCoreModel TLBExecution.
Module RFPortJointDivLog2ActualTrees.







Ltac member:=apply NutFixed.RFPortJointDivLog2BranchesBindings.RFPortJointDivLog2BranchesBindings.pending;cbn[NutFixed.RFPortJointDivLog2BranchesBindings.RFPortJointDivLog2BranchesBindings.statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:TLBExecution.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem branch_44839:
 TE.vtyp 80054%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 80054%num(TLBExecution.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 80054%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 3(Store.acc 80084%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 2 80084%num 80083%num 80078%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_0 view.
 have[LoType[LoWidth LoValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_1 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 80083%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 2(Store.acc 80084%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 2(Store.acc 80084%num(TLBExecution.ActualRegisterLane.lane_store view))80083%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 2)80073%num 80072%num 80071%num 80070%num 80054%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44838:
 TE.vtyp 80053%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 80053%num(TLBExecution.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 80053%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 3(Store.acc 80069%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 2 80069%num 80068%num 80063%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_2 view.
 have[LoType[LoWidth LoValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_3 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 80068%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 2(Store.acc 80069%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 2(Store.acc 80069%num(TLBExecution.ActualRegisterLane.lane_store view))80068%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 2)80058%num 80057%num 80056%num 80055%num 80053%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44800:
 TE.vtyp 80015%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 4 /\
 size(Store.acc 80015%num(TLBExecution.ActualRegisterLane.lane_store view))= 4 /\
 to_Zpos(Store.acc 80015%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 4(Store.acc 80085%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 3 80085%num 80084%num 80069%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44839.
 have[LoType[LoWidth LoValue]]:=branch_44838.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 80084%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 3(Store.acc 80085%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 3(Store.acc 80085%num(TLBExecution.ActualRegisterLane.lane_store view))80084%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 3)80054%num 80053%num 80052%num 80051%num 80015%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44804:
 TE.vtyp 80019%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 80019%num(TLBExecution.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 80019%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 3(Store.acc 80049%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 2 80049%num 80048%num 80043%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_4 view.
 have[LoType[LoWidth LoValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_5 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 80048%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 2(Store.acc 80049%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 2(Store.acc 80049%num(TLBExecution.ActualRegisterLane.lane_store view))80048%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 2)80038%num 80037%num 80036%num 80035%num 80019%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44803:
 TE.vtyp 80018%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 80018%num(TLBExecution.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 80018%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 3(Store.acc 80034%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 2 80034%num 80033%num 80028%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_6 view.
 have[LoType[LoWidth LoValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_7 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 80033%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 2(Store.acc 80034%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 2(Store.acc 80034%num(TLBExecution.ActualRegisterLane.lane_store view))80033%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 2)80023%num 80022%num 80021%num 80020%num 80018%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44799:
 TE.vtyp 80014%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 4 /\
 size(Store.acc 80014%num(TLBExecution.ActualRegisterLane.lane_store view))= 4 /\
 to_Zpos(Store.acc 80014%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 4(Store.acc 80050%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 3 80050%num 80049%num 80034%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44804.
 have[LoType[LoWidth LoValue]]:=branch_44803.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 80049%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 3(Store.acc 80050%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 3(Store.acc 80050%num(TLBExecution.ActualRegisterLane.lane_store view))80049%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 3)80019%num 80018%num 80017%num 80016%num 80014%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44721:
 TE.vtyp 79936%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 5 /\
 size(Store.acc 79936%num(TLBExecution.ActualRegisterLane.lane_store view))= 5 /\
 to_Zpos(Store.acc 79936%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 5(Store.acc 80086%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 4 80086%num 80085%num 80050%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44800.
 have[LoType[LoWidth LoValue]]:=branch_44799.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 80085%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 4(Store.acc 80086%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 4(Store.acc 80086%num(TLBExecution.ActualRegisterLane.lane_store view))80085%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 4)80015%num 80014%num 80013%num 80012%num 79936%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44764:
 TE.vtyp 79979%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 79979%num(TLBExecution.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 79979%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 3(Store.acc 80009%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 2 80009%num 80008%num 80003%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_8 view.
 have[LoType[LoWidth LoValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_9 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 80008%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 2(Store.acc 80009%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 2(Store.acc 80009%num(TLBExecution.ActualRegisterLane.lane_store view))80008%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 2)79998%num 79997%num 79996%num 79995%num 79979%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44763:
 TE.vtyp 79978%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 79978%num(TLBExecution.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 79978%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 3(Store.acc 79994%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 2 79994%num 79993%num 79988%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_10 view.
 have[LoType[LoWidth LoValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_11 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79993%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 2(Store.acc 79994%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 2(Store.acc 79994%num(TLBExecution.ActualRegisterLane.lane_store view))79993%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 2)79983%num 79982%num 79981%num 79980%num 79978%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44725:
 TE.vtyp 79940%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 4 /\
 size(Store.acc 79940%num(TLBExecution.ActualRegisterLane.lane_store view))= 4 /\
 to_Zpos(Store.acc 79940%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 4(Store.acc 80010%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 3 80010%num 80009%num 79994%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44764.
 have[LoType[LoWidth LoValue]]:=branch_44763.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 80009%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 3(Store.acc 80010%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 3(Store.acc 80010%num(TLBExecution.ActualRegisterLane.lane_store view))80009%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 3)79979%num 79978%num 79977%num 79976%num 79940%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44729:
 TE.vtyp 79944%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 79944%num(TLBExecution.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 79944%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 3(Store.acc 79974%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 2 79974%num 79973%num 79968%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_12 view.
 have[LoType[LoWidth LoValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_13 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79973%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 2(Store.acc 79974%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 2(Store.acc 79974%num(TLBExecution.ActualRegisterLane.lane_store view))79973%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 2)79963%num 79962%num 79961%num 79960%num 79944%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44728:
 TE.vtyp 79943%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 79943%num(TLBExecution.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 79943%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 3(Store.acc 79959%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 2 79959%num 79958%num 79953%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_14 view.
 have[LoType[LoWidth LoValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_15 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79958%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 2(Store.acc 79959%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 2(Store.acc 79959%num(TLBExecution.ActualRegisterLane.lane_store view))79958%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 2)79948%num 79947%num 79946%num 79945%num 79943%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44724:
 TE.vtyp 79939%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 4 /\
 size(Store.acc 79939%num(TLBExecution.ActualRegisterLane.lane_store view))= 4 /\
 to_Zpos(Store.acc 79939%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 4(Store.acc 79975%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 3 79975%num 79974%num 79959%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44729.
 have[LoType[LoWidth LoValue]]:=branch_44728.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79974%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 3(Store.acc 79975%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 3(Store.acc 79975%num(TLBExecution.ActualRegisterLane.lane_store view))79974%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 3)79944%num 79943%num 79942%num 79941%num 79939%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44720:
 TE.vtyp 79935%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 5 /\
 size(Store.acc 79935%num(TLBExecution.ActualRegisterLane.lane_store view))= 5 /\
 to_Zpos(Store.acc 79935%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 5(Store.acc 80011%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 4 80011%num 80010%num 79975%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44725.
 have[LoType[LoWidth LoValue]]:=branch_44724.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 80010%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 4(Store.acc 80011%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 4(Store.acc 80011%num(TLBExecution.ActualRegisterLane.lane_store view))80010%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 4)79940%num 79939%num 79938%num 79937%num 79935%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44717:
 TE.vtyp 79932%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 6 /\
 size(Store.acc 79932%num(TLBExecution.ActualRegisterLane.lane_store view))= 6 /\
 to_Zpos(Store.acc 79932%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 6(Store.acc 79716%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 5 79716%num 80086%num 80011%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44721.
 have[LoType[LoWidth LoValue]]:=branch_44720.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 80086%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 5(Store.acc 79716%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 5(Store.acc 79716%num(TLBExecution.ActualRegisterLane.lane_store view))80086%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 5)79936%num 79935%num 79934%num 79933%num 79932%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44682:
 TE.vtyp 79897%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 79897%num(TLBExecution.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 79897%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 3(Store.acc 79927%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 2 79927%num 79926%num 79921%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_16 view.
 have[LoType[LoWidth LoValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_17 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79926%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 2(Store.acc 79927%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 2(Store.acc 79927%num(TLBExecution.ActualRegisterLane.lane_store view))79926%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 2)79916%num 79915%num 79914%num 79913%num 79897%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44681:
 TE.vtyp 79896%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 79896%num(TLBExecution.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 79896%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 3(Store.acc 79912%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 2 79912%num 79911%num 79906%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_18 view.
 have[LoType[LoWidth LoValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_19 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79911%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 2(Store.acc 79912%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 2(Store.acc 79912%num(TLBExecution.ActualRegisterLane.lane_store view))79911%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 2)79901%num 79900%num 79899%num 79898%num 79896%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44643:
 TE.vtyp 79858%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 4 /\
 size(Store.acc 79858%num(TLBExecution.ActualRegisterLane.lane_store view))= 4 /\
 to_Zpos(Store.acc 79858%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 4(Store.acc 79928%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 3 79928%num 79927%num 79912%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44682.
 have[LoType[LoWidth LoValue]]:=branch_44681.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79927%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 3(Store.acc 79928%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 3(Store.acc 79928%num(TLBExecution.ActualRegisterLane.lane_store view))79927%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 3)79897%num 79896%num 79895%num 79894%num 79858%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44647:
 TE.vtyp 79862%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 79862%num(TLBExecution.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 79862%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 3(Store.acc 79892%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 2 79892%num 79891%num 79886%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_20 view.
 have[LoType[LoWidth LoValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_21 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79891%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 2(Store.acc 79892%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 2(Store.acc 79892%num(TLBExecution.ActualRegisterLane.lane_store view))79891%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 2)79881%num 79880%num 79879%num 79878%num 79862%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44646:
 TE.vtyp 79861%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 79861%num(TLBExecution.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 79861%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 3(Store.acc 79877%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 2 79877%num 79876%num 79871%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_22 view.
 have[LoType[LoWidth LoValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_23 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79876%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 2(Store.acc 79877%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 2(Store.acc 79877%num(TLBExecution.ActualRegisterLane.lane_store view))79876%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 2)79866%num 79865%num 79864%num 79863%num 79861%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44642:
 TE.vtyp 79857%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 4 /\
 size(Store.acc 79857%num(TLBExecution.ActualRegisterLane.lane_store view))= 4 /\
 to_Zpos(Store.acc 79857%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 4(Store.acc 79893%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 3 79893%num 79892%num 79877%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44647.
 have[LoType[LoWidth LoValue]]:=branch_44646.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79892%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 3(Store.acc 79893%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 3(Store.acc 79893%num(TLBExecution.ActualRegisterLane.lane_store view))79892%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 3)79862%num 79861%num 79860%num 79859%num 79857%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44564:
 TE.vtyp 79779%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 5 /\
 size(Store.acc 79779%num(TLBExecution.ActualRegisterLane.lane_store view))= 5 /\
 to_Zpos(Store.acc 79779%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 5(Store.acc 79929%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 4 79929%num 79928%num 79893%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44643.
 have[LoType[LoWidth LoValue]]:=branch_44642.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79928%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 4(Store.acc 79929%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 4(Store.acc 79929%num(TLBExecution.ActualRegisterLane.lane_store view))79928%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 4)79858%num 79857%num 79856%num 79855%num 79779%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44607:
 TE.vtyp 79822%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 79822%num(TLBExecution.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 79822%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 3(Store.acc 79852%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 2 79852%num 79851%num 79846%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_24 view.
 have[LoType[LoWidth LoValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_25 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79851%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 2(Store.acc 79852%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 2(Store.acc 79852%num(TLBExecution.ActualRegisterLane.lane_store view))79851%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 2)79841%num 79840%num 79839%num 79838%num 79822%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44606:
 TE.vtyp 79821%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 79821%num(TLBExecution.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 79821%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 3(Store.acc 79837%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 2 79837%num 79836%num 79831%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_26 view.
 have[LoType[LoWidth LoValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_27 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79836%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 2(Store.acc 79837%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 2(Store.acc 79837%num(TLBExecution.ActualRegisterLane.lane_store view))79836%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 2)79826%num 79825%num 79824%num 79823%num 79821%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44568:
 TE.vtyp 79783%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 4 /\
 size(Store.acc 79783%num(TLBExecution.ActualRegisterLane.lane_store view))= 4 /\
 to_Zpos(Store.acc 79783%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 4(Store.acc 79853%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 3 79853%num 79852%num 79837%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44607.
 have[LoType[LoWidth LoValue]]:=branch_44606.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79852%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 3(Store.acc 79853%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 3(Store.acc 79853%num(TLBExecution.ActualRegisterLane.lane_store view))79852%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 3)79822%num 79821%num 79820%num 79819%num 79783%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44572:
 TE.vtyp 79787%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 79787%num(TLBExecution.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 79787%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 3(Store.acc 79817%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 2 79817%num 79816%num 79811%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_28 view.
 have[LoType[LoWidth LoValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_29 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79816%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 2(Store.acc 79817%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 2(Store.acc 79817%num(TLBExecution.ActualRegisterLane.lane_store view))79816%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 2)79806%num 79805%num 79804%num 79803%num 79787%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44571:
 TE.vtyp 79786%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 3 /\
 size(Store.acc 79786%num(TLBExecution.ActualRegisterLane.lane_store view))= 3 /\
 to_Zpos(Store.acc 79786%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 3(Store.acc 79802%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 2 79802%num 79801%num 79796%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_30 view.
 have[LoType[LoWidth LoValue]]:=NutFixed.RFPortJointDivLog2ActualLeaves.RFPortJointDivLog2ActualLeaves.leaf_31 view.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79801%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 2(Store.acc 79802%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 2(Store.acc 79802%num(TLBExecution.ActualRegisterLane.lane_store view))79801%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 2)79791%num 79790%num 79789%num 79788%num 79786%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44567:
 TE.vtyp 79782%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 4 /\
 size(Store.acc 79782%num(TLBExecution.ActualRegisterLane.lane_store view))= 4 /\
 to_Zpos(Store.acc 79782%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 4(Store.acc 79818%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 3 79818%num 79817%num 79802%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44572.
 have[LoType[LoWidth LoValue]]:=branch_44571.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79817%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 3(Store.acc 79818%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 3(Store.acc 79818%num(TLBExecution.ActualRegisterLane.lane_store view))79817%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 3)79787%num 79786%num 79785%num 79784%num 79782%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44563:
 TE.vtyp 79778%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 5 /\
 size(Store.acc 79778%num(TLBExecution.ActualRegisterLane.lane_store view))= 5 /\
 to_Zpos(Store.acc 79778%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 5(Store.acc 79854%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 4 79854%num 79853%num 79818%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44568.
 have[LoType[LoWidth LoValue]]:=branch_44567.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79853%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 4(Store.acc 79854%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 4(Store.acc 79854%num(TLBExecution.ActualRegisterLane.lane_store view))79853%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 4)79783%num 79782%num 79781%num 79780%num 79778%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
Theorem branch_44560:
 TE.vtyp 79775%num(TLBExecution.ActualFlatEdgeView.view_types view)=Fuint 6 /\
 size(Store.acc 79775%num(TLBExecution.ActualRegisterLane.lane_store view))= 6 /\
 to_Zpos(Store.acc 79775%num(TLBExecution.ActualRegisterLane.lane_store view))=NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.index 6(Store.acc 79930%num(TLBExecution.ActualRegisterLane.lane_store view)).
Proof.
 have[UpperType[LowerType[Upper Lower]]]:=NutFixed.RFPortJointDivLog2ActualSplit.RFPortJointDivLog2ActualSplit.actual_split view 5 79930%num 79929%num 79854%num ltac:(member)ltac:(member).
 have[HiType[HiWidth HiValue]]:=branch_44564.
 have[LoType[LoWidth LoValue]]:=branch_44563.
 rewrite Upper in HiValue. rewrite Lower in LoValue.
 have UpperZero:is_zero(Store.acc 79929%num(TLBExecution.ActualRegisterLane.lane_store view))=is_zero(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.upper 5(Store.acc 79930%num(TLBExecution.ActualRegisterLane.lane_store view)))by rewrite Upper.
 exact(NutFixed.RFPortJointDivLog2ActualCombine.RFPortJointDivLog2ActualCombine.actual_combine view 5(Store.acc 79930%num(TLBExecution.ActualRegisterLane.lane_store view))79929%num(NutFixed.RFPortJointDivLog2Math.RFPortJointDivLog2Math.width 5)79779%num 79778%num 79777%num 79776%num 79775%num UpperType HiType LoType HiWidth LoWidth UpperZero HiValue LoValue ltac:(member)ltac:(member)ltac:(member)).
Qed.
End Actual.
Print Assumptions branch_44717.
Print Assumptions branch_44560.
End RFPortJointDivLog2ActualTrees.
