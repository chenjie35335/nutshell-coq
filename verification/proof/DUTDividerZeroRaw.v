From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MDUDividerZeroQuotientHistory MDUDividerZeroSign DUTDividerOutputFacts.
Module DUTDividerZeroRaw.
Module G:=MDUDividerRequestGhost.MDUDividerRequestGhost.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Theorem actual_quotient choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->
 MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req=0%Z ->
 is_zero(Store.acc 44420%num(L.lane_store view))=false ->
 low 64(Store.acc 44437%num(L.lane_store view))=ones 64.
Proof.
 move=>Ghost Current Zero Output.
 have Sign:=MDUDividerZeroSign.MDUDividerZeroSign.same_receipt_zero_sign choices k states tokens stores current previous inputs view req Ghost Current Zero.
 rewrite(DUTDividerOutputFacts.DUTDividerOutputFacts.raw_quotient view Sign).
 exact(MDUDividerZeroQuotientHistory.MDUDividerZeroQuotientHistory.zero_output_quotient choices k states tokens stores current previous inputs view req Ghost Current Zero Output).
Qed.
Print Assumptions actual_quotient.
End DUTDividerZeroRaw.
