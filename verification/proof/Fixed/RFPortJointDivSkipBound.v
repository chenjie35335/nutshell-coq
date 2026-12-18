From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutFixed Require Import TLBExecution RFPortJointDivLedger RFPortJointDivSkipMux
 RFPortJointDivCount RFPortJointDivLog2HistoryBounds RFPortJointDivActualSkip RFPortJointDivSkipMath.
Module RFJointDivSkipBound.
Import ActualFlatEdgeView ActualRegisterLane RFPortJointDivLog2HistoryBounds.RFPortJointDivLog2HistoryBounds.
Definition bound a b n:Prop:=
 if Z.eqb b 0 then n=0%Z else (0<= (2*a*2^n)/2^64 <2*b)%Z.
Lemma abs_zero x:size x = 64 -> (to_Zpos (absB x)=0%Z <-> x=zeros 64).
Proof.
 move=> W. rewrite /absB. case:(msb x).
 - split.
   + move=> Z0. have N:negB x=zeros 64.
     { apply to_Zpos_inj_ss;first by rewrite size_negB W size_zeros. by rewrite Z0 to_Zpos_zeros. }
     have H:=f_equal negB N. by rewrite negB_involutive (elimT eqP (negB_zeros 64)) in H.
   + move=> ->. by rewrite (elimT eqP (negB_zeros 64)) to_Zpos_zeros.
 - split;last by move=> ->; rewrite to_Zpos_zeros.
   move=> E. apply to_Zpos_inj_ss;first by rewrite W size_zeros. by rewrite E to_Zpos_zeros.
Qed.
Lemma plain_zero x:size x = 64 -> (to_Zpos x=0%Z <-> x=zeros 64).
Proof.
 move=> W. split;last by move=> ->;rewrite to_Zpos_zeros.
 move=> E. apply to_Zpos_inj_ss;first by rewrite W size_zeros. by rewrite E to_Zpos_zeros.
Qed.
Theorem actual {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) shift a b:
 let s:=lane_store view in
 RFJointDivLedger.amount s shift ->
 size a=64 -> size b=64 ->
 Store.acc 79714%num s=[::false]++a ->
 Store.acc 79716%num s=b ->
 (to_Zpos b=0%Z <-> Store.acc 79603%num s=zeros 64) ->
 bound (to_Zpos a) (to_Zpos b) (RFJointDivCount.count shift).
Proof.
 move=> s Am WA WB X Y Same.
 have Width:size (Store.acc 79714%num s) = 65 /\ size (Store.acc 79716%num s) = 64.
 { rewrite X Y size_cat WA WB. by split. }
 have M:=RFJointDivSkipMux.actual view shift Am.
 unfold bound. case E:(Z.eqb (to_Zpos b) 0).
 - have Z0:=proj1 Same (proj1 (Z.eqb_eq _ _) E). unfold s in Z0. rewrite M.
   by rewrite Z0 eqxx.
 - have B:(0<to_Zpos b)%Z by have Q:=proj1 (Z.eqb_neq _ _) E;have H:=@to_Zpos_ge0 b;lia.
   have NZ:(Store.acc 79603%num s==zeros 64)=false.
   { apply/eqP. move=> Z0. have K:=proj2 Same Z0. lia. }
   have L:=actual_logs _ _ _ _ _ view Width.
   have K:=proj2 (RFPortJointDivActualSkip.RFPortJointDivActualSkip.actual_value _ _ _ _ _ view Width).
   unfold s in NZ,X,Y,L,M |- *. rewrite M NZ K.
   have [_ _ LA [LB _] Hi Lo]:=L.
   rewrite X to_Zpos_cat in Hi. rewrite Y in Lo.
   refine (RFPortJointDivSkipMath.RFPortJointDivSkipMath.initial_high_bound (to_Zpos a) (to_Zpos b) _ _ (@to_Zpos_ge0 a) B LA LB _ (Lo B)).
   change (0+to_Zpos a*2^1<2^(dividend_log (lane_store view)+1))%Z in Hi. lia.
Qed.
Print Assumptions actual.
End RFJointDivSkipBound.
