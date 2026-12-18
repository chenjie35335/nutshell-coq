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
Module CSRPortPCIntakeSpan.
Import CheckerRows.CheckerRows CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCResolved.CSRPortPCResolved
 CSRPortPCSpan.CSRPortPCSpan CSRPortPCIntake.CSRPortPCIntake.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Definition address x:=pc (C.fit (Fuint 39) (Store.acc 86767%num x)).
Definition forecast x:=pc (C.fit (Fuint 39) (Store.acc 86766%num x)).
Fixpoint end_pc (past:seq Store.t):bits :=
 if past is x::older then
  if cold x then boot
  else if clear x then pc (Store.acc 8561%num x)
  else if take_in x then forecast x else end_pc older
 else boot.
Definition active x past :=
 cold x=false -> clear x=false -> take_in x=true -> end_pc past=address x.
Definition relation past (entry:option (nat*Store.t)) :=
 match entry with
 | Some (_,src)=>tip past=address src /\ end_pc past=forecast src
 | None => tip past=end_pc past
 end.
Definition tied past := relation past (RFJointPCFetch.walk past).
Definition outputs x (entry:option (nat*Store.t)) :=
 match entry with
 | Some (_,src)=> front x=address src /\ predicted x=forecast src /\ (take_in x=true -> push x=true)
 | None=> push x=false
 end.
Definition next x (past:seq Store.t) (entry:option (nat*Store.t)):=
 if cold x || clear x then None
 else if take_in x then Some(size past,x)
 else if push x then None else entry.
Lemma before x past:
 tied past -> outputs x (RFJointPCFetch.walk past) -> push x=true -> tip past=front x.
Proof.
 unfold tied. case:(RFJointPCFetch.walk past)=>[[k src]|].
 - move=> [First _] [A _] _. by rewrite First A.
 - by move=> _ E;rewrite E.
Qed.
Lemma hold x past:
 tied past -> outputs x (RFJointPCFetch.walk past) ->
 RFJointPCFetch.walk (x::past)=next x past (RFJointPCFetch.walk past) ->
 active x past -> tied (x::past).
Proof.
 unfold tied. move=> Aligned Values E Take. rewrite E /next.
 case Cold:(cold x);first by change (tip (x::past)=end_pc (x::past));cbn [tip end_pc];rewrite Cold.
 case Clear:(clear x);first by change (tip (x::past)=end_pc (x::past));cbn [tip end_pc];rewrite Cold Clear.
 have Hit:=Take Cold Clear.
 move:Aligned Values. case:(RFJointPCFetch.walk past)=>[[k src]|].
 - move=> [First Last] [A [B Imp]]. case T:(take_in x).
   + have P:=Imp T. split;cbn [tip end_pc];rewrite Cold Clear.
     * by rewrite P B -Last (Hit T).
     * by rewrite T.
   + case P:(push x).
     * change (tip (x::past)=end_pc (x::past)). by cbn [tip end_pc];rewrite Cold Clear P T B Last.
     * split;cbn [tip end_pc];by rewrite Cold Clear ?P ?T.
 - move=> Mer P. rewrite P. case T:(take_in x).
   + split;cbn [tip end_pc];rewrite Cold Clear.
     * by rewrite P Mer (Hit T).
     * by rewrite T.
   + change (tip (x::past)=end_pc (x::past)). by cbn [tip end_pc];rewrite Cold Clear P T.
Qed.
Print Assumptions hold.
End CSRPortPCIntakeSpan.
