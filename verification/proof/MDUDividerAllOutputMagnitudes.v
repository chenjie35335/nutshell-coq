From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoFormalExpr.
From NutProof Require MDUDividerReceiptInvariant MDUDividerZeroReceiptInvariant.
Module MDUDividerAllOutputMagnitudes.
Module G:=MDUDividerRequestGhost.MDUDividerRequestGhost.
Module A:=MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.
Module P:=MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Definition quotient dividend divisor:=if Z.eqb divisor 0 then(P.radix-1)%Z else(dividend/divisor)%Z.
Definition remainder dividend divisor:=if Z.eqb divisor 0 then dividend else(dividend mod divisor)%Z.
Theorem actual_value choices k states tokens stores current previous inputs
 (view:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 G.history choices k states tokens stores current ->current=Some req ->
 is_zero(Store.acc 44420%num(L.lane_store view))=false ->
 to_Zpos(Store.acc 44518%num(L.lane_store view))=quotient(A.dividend req)(A.divisor req) /\
 to_Zpos(Store.acc 44515%num(L.lane_store view))=remainder(A.dividend req)(A.divisor req).
Proof.
 move=>Ghost Current Output.
 have[Born At]:=G.history_sources choices k states tokens stores current Ghost req Current.
 have[ABound BBound]:=A.born_bounds choices req Born.
 case Zero:(Z.eqb(A.divisor req)0).
 - have Exact:A.divisor req=0%Z by apply Z.eqb_eq;exact Zero.
   have Values:=MDUDividerZeroReceiptInvariant.MDUDividerZeroReceiptInvariant.output_magnitudes choices k states tokens stores current previous inputs view req Ghost Current Exact Output.
   unfold quotient,remainder. by rewrite Zero.
 - have Nonzero:A.divisor req<>0%Z by apply Z.eqb_neq;exact Zero.
   have Positive:(0<A.divisor req)%Z by lia.
   have Values:=MDUDividerReceiptInvariant.MDUDividerReceiptInvariant.output_magnitudes choices k states tokens stores current previous inputs view req Ghost Current Positive Output.
   unfold quotient,remainder. by rewrite Zero.
Qed.
Print Assumptions actual_value.
End MDUDividerAllOutputMagnitudes.
