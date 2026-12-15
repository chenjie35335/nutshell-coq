From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoFormalExpr.
From NutProof Require MDUDividerReceiptInvariant MDUDividerZeroReceiptInvariant.
Module MDUDividerAllOutputMagnitudes.





Definition quotient dividend divisor:=if Z.eqb divisor 0 then(NutProof.MDUDividerPackedInvariantMath.MDUDividerPackedInvariantMath.radix-1)%Z else(dividend/divisor)%Z.
Definition remainder dividend divisor:=if Z.eqb divisor 0 then dividend else(dividend mod divisor)%Z.
Theorem actual_value choices k states tokens stores current previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)req:
 NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.history choices k states tokens stores current ->current=Some req ->
 is_zero(Store.acc 44420%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 to_Zpos(Store.acc 44518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=quotient(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req)(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req) /\
 to_Zpos(Store.acc 44515%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=remainder(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.dividend req)(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req).
Proof.
 move=>Ghost Current Output.
 have[Born At]:=NutProof.MDUDividerRequestGhost.MDUDividerRequestGhost.history_sources choices k states tokens stores current Ghost req Current.
 have[ABound BBound]:=NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.born_bounds choices req Born.
 case Zero:(Z.eqb(NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)0).
 - have Exact:NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req=0%Z by apply Z.eqb_eq;exact Zero.
   have Values:=MDUDividerZeroReceiptInvariant.MDUDividerZeroReceiptInvariant.output_magnitudes choices k states tokens stores current previous inputs view req Ghost Current Exact Output.
   unfold quotient,remainder. by rewrite Zero.
 - have Nonzero:NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req<>0%Z by apply Z.eqb_neq;exact Zero.
   have Positive:(0<NutProof.MDUDividerRequestMagnitudes.MDUDividerRequestMagnitudes.divisor req)%Z by lia.
   have Values:=MDUDividerReceiptInvariant.MDUDividerReceiptInvariant.output_magnitudes choices k states tokens stores current previous inputs view req Ghost Current Positive Output.
   unfold quotient,remainder. by rewrite Zero.
Qed.
Print Assumptions actual_value.
End MDUDividerAllOutputMagnitudes.
