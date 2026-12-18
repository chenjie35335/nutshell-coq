From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import TLBExecution RFPortJointPCFetch DUTFrontendPipelineHistory CSRPortPCSpan CSRPortPCFIFO
 CSRPortPCIntake CSRPortPCResolved.
From NutFixed Require Import CSRPortPCIntakeSpan.
Module CSRPortPCSeat.
Import CheckerRows.CheckerRows CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCResolved.CSRPortPCResolved
 CSRPortPCSpan.CSRPortPCSpan CSRPortPCIntake.CSRPortPCIntake CSRPortPCIntakeSpan.CSRPortPCIntakeSpan.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Definition fresh s:=~~(cold s || clear s).
Definition stalled s:=fresh s && ~~take_in s && ~~push s.
Definition packet past src limit:=exists pre post,
 past=post++src::pre /\ all stalled post /\ fresh src /\ take_in src=true /\ limit=end_pc pre.
Definition pos past (item:option (nat*Store.t)):=match item with
 |Some (_,src)=>packet past src (tip past) /\ end_pc past=forecast src
 |None=>tip past=end_pc past end.
Definition holds past:=pos past (RFJointPCFetch.walk past).
Definition seen x past:=exists src,packet past src (tip past) /\ front x=address src.
Lemma arrive x past:holds past ->outputs x (RFJointPCFetch.walk past) ->push x=true ->seen x past.
Proof.
 unfold holds. case:(RFJointPCFetch.walk past)=>[[k src]|].
 - move=> [Origin _] [F _] _. by exists src.
 by move=> P Off;rewrite Off.
Qed.
Lemma advance x past:
 holds past ->outputs x (RFJointPCFetch.walk past) ->
 RFJointPCFetch.walk (x::past)=next x past (RFJointPCFetch.walk past) ->holds (x::past).
Proof.
 unfold holds. move=> Pos Out Update. rewrite Update /next.
 case R:(cold x);first by change (tip (x::past)=end_pc (x::past));cbn [tip end_pc];rewrite R.
 case C0:(clear x);first by change (tip (x::past)=end_pc (x::past));cbn [tip end_pc];rewrite R C0.
 have Clean:fresh x by rewrite /fresh R C0.
 have New:packet (x::past) x (end_pc past) \/ take_in x=false.
 { case T:(take_in x);last by right. left. exists past,[::].
   exact (conj Logic.eq_refl (conj Logic.eq_refl (conj Clean (conj T Logic.eq_refl)))). }
 move:Pos Out. case:(RFJointPCFetch.walk past)=>[[k src]|].
 - move=> [Old Last] [_ [B Imp]]. case T:(take_in x).
   + have P:=Imp T. split;cbn [tip end_pc];rewrite R C0.
     * rewrite P B -Last. case:New=>[Ok|Off];first exact Ok. by rewrite T in Off.
     by rewrite T.
   case P:(push x).
   + change (tip (x::past)=end_pc (x::past)). by cbn [tip end_pc];rewrite R C0 P T B Last.
   split;cbn [tip end_pc];rewrite R C0;last by rewrite T.
   rewrite P. move:Old=>[pre [post [Cut [All Rest]]]].
   exists pre,(x::post). split;first by rewrite Cut.
   split;last exact Rest. cbn [all]. by rewrite {1}/stalled Clean T P All.
 move=> Eq Off. rewrite Off. case T:(take_in x).
 - split;cbn [tip end_pc];rewrite R C0;last by rewrite T.
   rewrite Off Eq. case:New=>[Ok|No];first exact Ok. by rewrite T in No.
 change (tip (x::past)=end_pc (x::past)). by cbn [tip end_pc];rewrite R C0 Off T.
Qed.
Print Assumptions advance.
End CSRPortPCSeat.
