From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import TypeFlowCertificates ReferenceAddPathTypeMembers.
From NutProof Require ReferenceBitwiseDestination ReferenceRFStandardSourceGuards ReferenceRFStandardSourceLeaves.
Module ReferencePlainZeroDestination.
Import ReferenceRFStandardSources.ReferenceRFStandardSources.
Import ReferenceBitwiseDestination.ReferenceBitwiseDestination.
Lemma leaf_34690 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34690%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34690%num 15272%num 11 7(235,90)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 15272%num 15273%num 11 0(235,89)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 15273%num 34913%num 14 0(235,88)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34913%num 14936%num 19 0(185,108)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34692 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34692%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34692%num 16203%num 11 7(235,93)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 16203%num 16204%num 11 0(235,92)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 16204%num 34912%num 14 0(235,91)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34912%num 14936%num 19 0(185,112)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34694 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34694%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34694%num 17129%num 11 7(235,96)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 17129%num 17130%num 11 0(235,95)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 17130%num 34911%num 14 0(235,94)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34911%num 14936%num 19 0(185,116)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34696 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34696%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34696%num 18062%num 11 7(235,99)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 18062%num 18063%num 11 0(235,98)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 18063%num 34910%num 14 0(235,97)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34910%num 14936%num 19 0(185,120)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34698 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34698%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34698%num 18988%num 11 7(235,102)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 18988%num 18989%num 11 0(235,101)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 18989%num 34909%num 14 0(235,100)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34909%num 14936%num 19 0(185,124)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34700 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34700%num 19914%num 11 7(235,105)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 19914%num 19915%num 11 0(235,104)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 19915%num 34908%num 14 0(235,103)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34908%num 14936%num 19 0(186,0)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34702 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34702%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34702%num 20852%num 11 7(235,108)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 20852%num 20853%num 11 0(235,107)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 20853%num 34907%num 14 0(235,106)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34907%num 14936%num 19 0(186,4)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34704 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34704%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34704%num 20859%num 11 7(235,111)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 20859%num 20860%num 11 0(235,110)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 20860%num 34906%num 14 0(235,109)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34906%num 14936%num 19 0(186,8)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34706 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34706%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34706%num 20866%num 11 7(235,114)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 20866%num 20867%num 11 0(235,113)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 20867%num 34905%num 14 0(235,112)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34905%num 14936%num 19 0(186,12)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34708 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34708%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34708%num 21066%num 11 7(235,117)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 21066%num 21067%num 11 0(235,116)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 21067%num 34904%num 14 0(235,115)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34904%num 14936%num 19 0(186,16)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34710 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34710%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34710%num 22382%num 11 7(235,120)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 22382%num 22383%num 11 0(235,119)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 22383%num 34903%num 14 0(235,118)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34903%num 14936%num 19 0(186,20)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34712 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34712%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34712%num 22468%num 11 7(235,123)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 22468%num 22469%num 11 0(235,122)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 22469%num 34902%num 14 0(235,121)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34902%num 36492%num 19 0(186,25)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36492%num 14936%num 24 0(186,24)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34714 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34714%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34714%num 22564%num 11 7(235,126)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 22564%num 22565%num 11 0(235,125)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 22565%num 34901%num 14 0(235,124)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34901%num 36491%num 19 0(186,30)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36491%num 14936%num 24 0(186,29)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34716 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34716%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34716%num 22650%num 11 7(236,1)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 22650%num 22651%num 11 0(236,0)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 22651%num 34900%num 14 0(235,127)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34900%num 36490%num 19 0(186,35)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36490%num 14936%num 24 0(186,34)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34718 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34718%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34718%num 22750%num 11 7(236,4)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 22750%num 22751%num 11 0(236,3)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 22751%num 34899%num 14 0(236,2)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34899%num 36489%num 19 0(186,40)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36489%num 14936%num 24 0(186,39)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34720 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34720%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34720%num 22834%num 11 7(236,7)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 22834%num 22835%num 11 0(236,6)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 22835%num 34898%num 14 0(236,5)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34898%num 36488%num 19 0(186,45)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36488%num 14936%num 24 0(186,44)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34722 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34722%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34722%num 22915%num 11 7(236,10)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 22915%num 22916%num 11 0(236,9)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 22916%num 34897%num 14 0(236,8)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34897%num 36487%num 19 0(186,50)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36487%num 14936%num 24 0(186,49)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34724 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34724%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34724%num 23009%num 11 7(236,13)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23009%num 23010%num 11 0(236,12)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23010%num 34896%num 14 0(236,11)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34896%num 36486%num 19 0(186,55)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36486%num 14936%num 24 0(186,54)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34726 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34726%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34726%num 23090%num 11 7(236,16)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23090%num 23091%num 11 0(236,15)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23091%num 34895%num 14 0(236,14)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34895%num 36485%num 19 0(186,60)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36485%num 14936%num 24 0(186,59)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34728 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34728%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34728%num 23187%num 11 7(236,19)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23187%num 23188%num 11 0(236,18)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23188%num 34894%num 14 0(236,17)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34894%num 36484%num 19 0(186,65)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36484%num 14936%num 24 0(186,64)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34730 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34730%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34730%num 23265%num 11 7(236,22)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23265%num 23266%num 11 0(236,21)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23266%num 34893%num 14 0(236,20)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34893%num 36483%num 19 0(186,70)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36483%num 14936%num 24 0(186,69)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34732 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34732%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34732%num 23348%num 11 7(236,25)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23348%num 23349%num 11 0(236,24)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23349%num 34892%num 14 0(236,23)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34892%num 36482%num 19 0(186,75)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36482%num 14936%num 24 0(186,74)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34734 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34734%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34734%num 23429%num 11 7(236,28)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23429%num 23430%num 11 0(236,27)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23430%num 34891%num 14 0(236,26)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34891%num 36481%num 19 0(186,80)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36481%num 14936%num 24 0(186,79)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34736 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34736%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34736%num 23507%num 11 7(236,31)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23507%num 23508%num 11 0(236,30)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 23508%num 34890%num 14 0(236,29)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34890%num 36480%num 19 0(186,85)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36480%num 14936%num 24 0(186,84)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34751 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34751%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34751%num 28700%num 11 7(236,34)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 28700%num 28701%num 11 0(236,33)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 28701%num 34889%num 14 0(236,32)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34889%num 14936%num 19 0(187,91)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34753 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34753%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34753%num 29056%num 11 7(236,37)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29056%num 29057%num 11 0(236,36)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29057%num 34888%num 14 0(236,35)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34888%num 14936%num 19 0(187,95)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34755 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34755%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34755%num 29141%num 11 7(236,40)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29141%num 29142%num 11 0(236,39)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29142%num 34887%num 14 0(236,38)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34887%num 36474%num 19 0(187,100)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36474%num 14936%num 24 0(187,99)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34757 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34757%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34757%num 29226%num 11 7(236,43)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29226%num 29227%num 11 0(236,42)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29227%num 34886%num 14 0(236,41)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34886%num 36473%num 19 0(187,105)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36473%num 14936%num 24 0(187,104)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34759 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34759%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34759%num 29310%num 11 7(236,46)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29310%num 29311%num 11 0(236,45)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29311%num 34885%num 14 0(236,44)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34885%num 36472%num 19 0(187,110)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36472%num 14936%num 24 0(187,109)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34761 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34761%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34761%num 29394%num 11 7(236,49)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29394%num 29395%num 11 0(236,48)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29395%num 34884%num 14 0(236,47)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34884%num 36471%num 19 0(187,115)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36471%num 14936%num 24 0(187,114)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34763 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34763%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34763%num 29479%num 11 7(236,52)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29479%num 29480%num 11 0(236,51)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29480%num 34883%num 14 0(236,50)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34883%num 36470%num 19 0(187,120)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36470%num 14936%num 24 0(187,119)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34765 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34765%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34765%num 29559%num 11 7(236,55)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29559%num 29560%num 11 0(236,54)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29560%num 34882%num 14 0(236,53)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34882%num 36469%num 19 0(187,125)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36469%num 14936%num 24 0(187,124)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34767 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34767%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34767%num 29637%num 11 7(236,58)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29637%num 29638%num 11 0(236,57)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29638%num 34881%num 14 0(236,56)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34881%num 36468%num 19 0(188,2)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36468%num 14936%num 24 0(188,1)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34769 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34769%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34769%num 29715%num 11 7(236,61)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29715%num 29716%num 11 0(236,60)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29716%num 34880%num 14 0(236,59)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34880%num 36467%num 19 0(188,7)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36467%num 14936%num 24 0(188,6)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34771 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34771%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34771%num 29797%num 11 7(236,64)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29797%num 29798%num 11 0(236,63)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29798%num 34879%num 14 0(236,62)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34879%num 14936%num 19 0(188,11)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34773 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34773%num 29877%num 11 7(236,67)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29877%num 29878%num 11 0(236,66)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29878%num 34878%num 14 0(236,65)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34878%num 14936%num 19 0(188,15)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34775 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34775%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34775%num 29958%num 11 7(236,70)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29958%num 29959%num 11 0(236,69)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 29959%num 34877%num 14 0(236,68)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34877%num 14936%num 19 0(188,19)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34777 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34777%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34777%num 30035%num 11 7(236,73)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 30035%num 30036%num 11 0(236,72)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 30036%num 34876%num 14 0(236,71)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34876%num 14936%num 19 0(188,23)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34779 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34779%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34779%num 30110%num 11 7(236,76)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 30110%num 30111%num 11 0(236,75)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 30111%num 34875%num 14 0(236,74)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34875%num 14936%num 19 0(188,27)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34781 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34781%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34781%num 30185%num 11 7(236,79)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 30185%num 30186%num 11 0(236,78)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 30186%num 34874%num 14 0(236,77)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34874%num 14936%num 19 0(188,31)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34783 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34783%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34783%num 30265%num 11 7(236,82)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 30265%num 30266%num 11 0(236,81)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 30266%num 34873%num 14 0(236,80)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34873%num 14936%num 19 0(188,35)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34785 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34785%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34785%num 30272%num 11 7(236,85)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 30272%num 30273%num 11 0(236,84)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 30273%num 34872%num 14 0(236,83)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34872%num 14936%num 19 0(188,39)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34787 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34787%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34787%num 30286%num 11 7(236,88)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 30286%num 30287%num 11 0(236,87)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 30287%num 34871%num 14 0(236,86)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34871%num 14936%num 19 0(188,43)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34789 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34789%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34789%num 30294%num 11 7(236,91)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 30294%num 30295%num 11 0(236,90)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 30295%num 34870%num 14 0(236,89)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34870%num 14936%num 19 0(188,47)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34791 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34791%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34791%num 31373%num 11 7(236,94)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 31373%num 31374%num 11 0(236,93)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 31374%num 34869%num 14 0(236,92)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34869%num 14936%num 19 0(188,66)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34793 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34793%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34793%num 31678%num 11 7(236,97)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 31678%num 31679%num 11 0(236,96)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 31679%num 34868%num 14 0(236,95)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34868%num 14936%num 19 0(188,70)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34795 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34795%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34795%num 32037%num 11 7(236,100)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32037%num 32038%num 11 0(236,99)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32038%num 34867%num 14 0(236,98)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34867%num 14936%num 19 0(188,74)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34797 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34797%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34797%num 32396%num 11 7(236,103)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32396%num 32397%num 11 0(236,102)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32397%num 34866%num 14 0(236,101)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34866%num 14936%num 19 0(188,78)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34799 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34799%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34799%num 32739%num 11 7(236,106)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32739%num 32740%num 11 0(236,105)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 32740%num 34865%num 14 0(236,104)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34865%num 14936%num 19 0(188,82)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34801 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34801%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34801%num 33014%num 11 7(236,109)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33014%num 33015%num 11 0(236,108)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33015%num 34864%num 14 0(236,107)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34864%num 14936%num 19 0(188,122)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34803 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34803%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34803%num 33128%num 11 7(236,111)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33128%num 34863%num 11 0(236,110)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34863%num 39552%num 19 0(196,20)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39552%num 39544%num 20 0(195,53)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 39544%num 14936%num 30 0(195,52)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 21 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 31 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34805 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34805%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34805%num 33207%num 11 7(236,114)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33207%num 33208%num 11 0(236,113)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33208%num 34862%num 14 0(236,112)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34862%num 36457%num 19 0(188,127)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36457%num 14936%num 24 0(188,126)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34807 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34807%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34807%num 33285%num 11 7(236,117)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33285%num 33286%num 11 0(236,116)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33286%num 34861%num 14 0(236,115)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34861%num 36456%num 19 0(189,4)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36456%num 14936%num 24 0(189,3)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34809 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34809%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34809%num 33363%num 11 7(236,120)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33363%num 33364%num 11 0(236,119)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33364%num 34860%num 14 0(236,118)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34860%num 36455%num 19 0(189,9)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36455%num 14936%num 24 0(189,8)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34811 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34811%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34811%num 33441%num 11 7(236,123)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33441%num 33442%num 11 0(236,122)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33442%num 34859%num 14 0(236,121)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34859%num 36454%num 19 0(189,14)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36454%num 14936%num 24 0(189,13)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34813 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34813%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34813%num 33518%num 11 7(236,126)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33518%num 33519%num 11 0(236,125)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33519%num 34858%num 14 0(236,124)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34858%num 36453%num 19 0(189,19)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36453%num 14936%num 24 0(189,18)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34815 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34815%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34815%num 33595%num 11 7(237,1)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33595%num 33596%num 11 0(237,0)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33596%num 34857%num 14 0(236,127)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34857%num 36452%num 19 0(189,24)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36452%num 14936%num 24 0(189,23)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34817 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34817%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34817%num 33672%num 11 7(237,4)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33672%num 33673%num 11 0(237,3)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33673%num 34856%num 14 0(237,2)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34856%num 36451%num 19 0(189,29)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36451%num 14936%num 24 0(189,28)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34819 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34819%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34819%num 33750%num 11 7(237,7)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33750%num 33751%num 11 0(237,6)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33751%num 34855%num 14 0(237,5)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34855%num 36450%num 19 0(189,34)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36450%num 14936%num 24 0(189,33)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34821 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34821%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34821%num 33830%num 11 7(237,10)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33830%num 33831%num 11 0(237,9)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33831%num 34854%num 14 0(237,8)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34854%num 36449%num 19 0(189,39)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36449%num 14936%num 24 0(189,38)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34823 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34823%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34823%num 33907%num 11 7(237,13)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33907%num 33908%num 11 0(237,12)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33908%num 34853%num 14 0(237,11)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34853%num 36448%num 19 0(189,44)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 36448%num 14936%num 24 0(189,43)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 25 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34825 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34825%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34825%num 33979%num 11 7(237,15)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 33979%num 14936%num 11 0(237,14)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34827 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34827%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34827%num 34048%num 11 7(237,17)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34048%num 14936%num 11 0(237,16)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34829 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34829%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34829%num 34124%num 11 7(237,20)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34124%num 34125%num 11 0(237,19)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34125%num 34852%num 14 0(237,18)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34852%num 14936%num 19 0(189,48)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34831 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34831%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34831%num 34199%num 11 7(237,23)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34199%num 34200%num 11 0(237,22)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34200%num 34851%num 14 0(237,21)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34851%num 14936%num 19 0(189,52)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34833 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34833%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34833%num 34274%num 11 7(237,26)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34274%num 34275%num 11 0(237,25)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34275%num 34850%num 14 0(237,24)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34850%num 14936%num 19 0(189,56)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34835 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34835%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34835%num 34348%num 11 7(237,29)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34348%num 34349%num 11 0(237,28)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34349%num 34849%num 14 0(237,27)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34849%num 14936%num 19 0(189,60)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34837 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34837%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34837%num 34422%num 11 7(237,32)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34422%num 34423%num 11 0(237,31)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34423%num 34848%num 14 0(237,30)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34848%num 14936%num 19 0(189,64)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34839 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34839%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34839%num 34496%num 11 7(237,35)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34496%num 34497%num 11 0(237,34)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34497%num 34847%num 14 0(237,33)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34847%num 14936%num 19 0(189,68)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34841 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34841%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34841%num 34571%num 11 7(237,38)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34571%num 34572%num 11 0(237,37)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34572%num 34846%num 14 0(237,36)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34846%num 14936%num 19 0(189,72)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34843 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34843%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34843%num 34648%num 11 7(237,41)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34648%num 34649%num 11 0(237,40)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34649%num 34845%num 14 0(237,39)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34845%num 14936%num 19 0(189,76)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Lemma leaf_34844 {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 34844%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34844%num 34916%num 11 7(235,83)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34916%num 34917%num 11 0(235,82)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34917%num 34918%num 14 0(235,80)Logic.eq_refl Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.actual_extract view 34918%num 14936%num 19 0(189,80)Logic.eq_refl Logic.eq_refl).
 rewrite !ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 12 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 15 _ Logic.eq_refl).
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 20 _ Logic.eq_refl).
 reflexivity.
Qed.
Definition standard_leaves:seq VarOrder.T:=[::34690%num;34692%num;34694%num;34696%num;34698%num;34700%num;34702%num;34704%num;34706%num;34708%num;34710%num;34712%num;34714%num;34716%num;34718%num;34720%num;34722%num;34724%num;34726%num;34728%num;34730%num;34732%num;34734%num;34736%num;34751%num;34753%num;34755%num;34757%num;34759%num;34761%num;34763%num;34765%num;34767%num;34769%num;34771%num;34773%num;34775%num;34777%num;34779%num;34781%num;34783%num;34785%num;34787%num;34789%num;34791%num;34793%num;34795%num;34797%num;34799%num;34801%num;34803%num;34805%num;34807%num;34809%num;34811%num;34813%num;34815%num;34817%num;34819%num;34821%num;34823%num;34825%num;34827%num;34829%num;34831%num;34833%num;34835%num;34837%num;34839%num;34841%num;34843%num;34844%num].
Lemma leaf_or_compressed:all(fun r=>(leaf r \in standard_leaves)||(control r \in map ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.class_id ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.compressed_rows))rows=true.
Proof. vm_compute. reflexivity. Qed.
Lemma leaves_actual {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 List.Forall(fun id=>Store.acc id(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))standard_leaves.
Proof. unfold standard_leaves.
 apply List.Forall_cons;first exact(leaf_34690 view).
 apply List.Forall_cons;first exact(leaf_34692 view).
 apply List.Forall_cons;first exact(leaf_34694 view).
 apply List.Forall_cons;first exact(leaf_34696 view).
 apply List.Forall_cons;first exact(leaf_34698 view).
 apply List.Forall_cons;first exact(leaf_34700 view).
 apply List.Forall_cons;first exact(leaf_34702 view).
 apply List.Forall_cons;first exact(leaf_34704 view).
 apply List.Forall_cons;first exact(leaf_34706 view).
 apply List.Forall_cons;first exact(leaf_34708 view).
 apply List.Forall_cons;first exact(leaf_34710 view).
 apply List.Forall_cons;first exact(leaf_34712 view).
 apply List.Forall_cons;first exact(leaf_34714 view).
 apply List.Forall_cons;first exact(leaf_34716 view).
 apply List.Forall_cons;first exact(leaf_34718 view).
 apply List.Forall_cons;first exact(leaf_34720 view).
 apply List.Forall_cons;first exact(leaf_34722 view).
 apply List.Forall_cons;first exact(leaf_34724 view).
 apply List.Forall_cons;first exact(leaf_34726 view).
 apply List.Forall_cons;first exact(leaf_34728 view).
 apply List.Forall_cons;first exact(leaf_34730 view).
 apply List.Forall_cons;first exact(leaf_34732 view).
 apply List.Forall_cons;first exact(leaf_34734 view).
 apply List.Forall_cons;first exact(leaf_34736 view).
 apply List.Forall_cons;first exact(leaf_34751 view).
 apply List.Forall_cons;first exact(leaf_34753 view).
 apply List.Forall_cons;first exact(leaf_34755 view).
 apply List.Forall_cons;first exact(leaf_34757 view).
 apply List.Forall_cons;first exact(leaf_34759 view).
 apply List.Forall_cons;first exact(leaf_34761 view).
 apply List.Forall_cons;first exact(leaf_34763 view).
 apply List.Forall_cons;first exact(leaf_34765 view).
 apply List.Forall_cons;first exact(leaf_34767 view).
 apply List.Forall_cons;first exact(leaf_34769 view).
 apply List.Forall_cons;first exact(leaf_34771 view).
 apply List.Forall_cons;first exact(leaf_34773 view).
 apply List.Forall_cons;first exact(leaf_34775 view).
 apply List.Forall_cons;first exact(leaf_34777 view).
 apply List.Forall_cons;first exact(leaf_34779 view).
 apply List.Forall_cons;first exact(leaf_34781 view).
 apply List.Forall_cons;first exact(leaf_34783 view).
 apply List.Forall_cons;first exact(leaf_34785 view).
 apply List.Forall_cons;first exact(leaf_34787 view).
 apply List.Forall_cons;first exact(leaf_34789 view).
 apply List.Forall_cons;first exact(leaf_34791 view).
 apply List.Forall_cons;first exact(leaf_34793 view).
 apply List.Forall_cons;first exact(leaf_34795 view).
 apply List.Forall_cons;first exact(leaf_34797 view).
 apply List.Forall_cons;first exact(leaf_34799 view).
 apply List.Forall_cons;first exact(leaf_34801 view).
 apply List.Forall_cons;first exact(leaf_34803 view).
 apply List.Forall_cons;first exact(leaf_34805 view).
 apply List.Forall_cons;first exact(leaf_34807 view).
 apply List.Forall_cons;first exact(leaf_34809 view).
 apply List.Forall_cons;first exact(leaf_34811 view).
 apply List.Forall_cons;first exact(leaf_34813 view).
 apply List.Forall_cons;first exact(leaf_34815 view).
 apply List.Forall_cons;first exact(leaf_34817 view).
 apply List.Forall_cons;first exact(leaf_34819 view).
 apply List.Forall_cons;first exact(leaf_34821 view).
 apply List.Forall_cons;first exact(leaf_34823 view).
 apply List.Forall_cons;first exact(leaf_34825 view).
 apply List.Forall_cons;first exact(leaf_34827 view).
 apply List.Forall_cons;first exact(leaf_34829 view).
 apply List.Forall_cons;first exact(leaf_34831 view).
 apply List.Forall_cons;first exact(leaf_34833 view).
 apply List.Forall_cons;first exact(leaf_34835 view).
 apply List.Forall_cons;first exact(leaf_34837 view).
 apply List.Forall_cons;first exact(leaf_34839 view).
 apply List.Forall_cons;first exact(leaf_34841 view).
 apply List.Forall_cons;first exact(leaf_34843 view).
 apply List.Forall_cons;first exact(leaf_34844 view).
constructor. Qed.
Lemma active_leaf_zero {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) r:
 List.In r rows ->low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5 ->
 is_zero(Store.acc(control r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(leaf r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
Proof.
 move=>Member Low Zero Active.
 have /orP[Standard|Compressed]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ leaf_or_compressed Member.
 - have LM:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Standard.
   by rewrite(proj1(List.Forall_forall _ _)(leaves_actual view)_ LM)Zero.
 - have CM:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ Compressed.
   apply List.in_map_iff in CM as[row[Same CM]].
   have Off:=ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.compressed_guard_false row view CM Low.
   rewrite Same in Off. rewrite Off in Active. discriminate Active.
Qed.
Lemma evaluate_zero store rs:
 List.Forall(fun r=>is_zero(Store.acc(control r)store)=false ->Store.acc(leaf r)store=zeros 5)rs ->evaluate store rs=zeros 5.
Proof.
 move=>Ready. induction Ready as[|r rest Head Tail IH];first reflexivity.
 change(LoCircuit.LoCircuit.fit(Fuint 5)(if is_zero(Store.acc(control r)store)then evaluate store rest else Store.acc(leaf r)store)=zeros 5).
 case Active:(is_zero(Store.acc(control r)store)).
 - rewrite IH. vm_compute. reflexivity.
 - rewrite(Head Active). vm_compute. reflexivity.
Qed.
Theorem tree_zero {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5 ->
 Store.acc 34688%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
Proof.
 move=>Low Zero.
 have Ready:List.Forall(ready(ActualRegisterLane.ActualRegisterLane.lane_store view))rows.
 { apply List.Forall_forall. move=>r Member. exact(row_value view r Member). }
 have Tree:=tree_evaluate _ _ Ready connected_rows.
 change(Store.acc 34688%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=evaluate(ActualRegisterLane.ActualRegisterLane.lane_store view)rows)in Tree.
 rewrite Tree. apply evaluate_zero. apply List.Forall_forall. move=>r Member.
 exact(active_leaf_zero view r Member Low Zero).
Qed.
Theorem actual_zero {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true] ->
 extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5 ->
 Store.acc(15936%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
Proof.
 intros Low Zero.
 have Tree:=tree_zero view Low Zero.
 have RootType:=source_type view (34688%num)(or_introl Logic.eq_refl).
 have EnableType:=source_type view (34687%num)(or_intror(or_introl Logic.eq_refl)).
 have GateEq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (type_source_snode_pending _ _ _ (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (237,127) Logic.eq_refl)).
 have [_ Gate]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ GateEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr] in Gate. rewrite RootType in Gate.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Gate.
 cbn[LoFirrtl.type_of_fexpr] in Gate. rewrite RootType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Gate.
 rewrite zext0 Tree in Gate.
 have GateZero:Store.acc 34687%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5.
 { rewrite Gate. case:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));vm_compute;reflexivity. }
 have OutputEq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ (type_source_snode_pending _ _ _ (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.position_member (238,0) Logic.eq_refl)).
 have [_ Output]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ OutputEq Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr] in Output. rewrite EnableType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref GateZero in Output.
 rewrite Output. vm_compute. reflexivity.
Qed.
Print Assumptions tree_zero.
Print Assumptions actual_zero.
End ReferencePlainZeroDestination.
