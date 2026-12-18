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
From NutFixed Require Import CSRPortPCIntakeSpan CSRPortPCResolved CSRPortPCIBFMode CSRPortPCIBFPorts CSRPortPCFIFO
 CSRPortPCIBFPhase CSRPortPCIBFPulse CSRPortPCIBFGo CSRPortPCIBFStep CSRPortPCIntake.
Module CSRPortPCIBFBridge.
Import CheckerRows.CheckerRows CSRPortPCResolved.CSRPortPCResolved CSRPortPCIntakeSpan.CSRPortPCIntakeSpan
 CSRPortPCIBFMode.CSRPortPCIBFMode CSRPortPCIBFPorts.CSRPortPCIBFPorts CSRPortPCIBFStep.CSRPortPCIBFStep
 CSRPortPCIBFPhase.CSRPortPCIBFPhase CSRPortPCIBFPulse.CSRPortPCIBFPulse CSRPortPCIBFGo.CSRPortPCIBFGo
 CSRPortPCFIFO.CSRPortPCFIFO CSRPortPCIntake.CSRPortPCIntake.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition tag_pc x:=pc (put (Store.acc 86756%num x)).
Definition later x past:=forall m,Store.acc 86762%num x=code m -> here m=false -> end_pc past=tag_pc x.
Definition need x:=fire x || (jumping x || special x).
Definition fresh x past:=forall m,Store.acc 86762%num x=code m -> here m=true ->
 cold x=false ->clear x=false ->need x=true ->end_pc past=pc (put (record_pc m x)).
Lemma distinguish m n:code m=code n -> m=n.
Proof. destruct m,n;intro Eq;first [reflexivity|discriminate Eq]. Qed.
Lemma reset x past:Store.acc 86762%num x=zeros 2 ->later x past.
Proof. move=> R0 m. rewrite R0. by destruct m. Qed.
Lemma new_trigger m x:here m=true ->here (evolve m x)=false ->jumping x || special x=true.
Proof.
 unfold evolve,ordinary. destruct m;try discriminate.
 all: move=> _;case:(jumping x);case:(special x);try reflexivity;case:(more x);case:(finish x);discriminate.
Qed.
Lemma held m x:here m=false ->here (evolve m x)=false -> fire x=false.
Proof. unfold evolve. destruct m;try discriminate;case:(fire x);by []. Qed.
Section Edge.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation x:=(C.current_values st).
Lemma delivery m past:
 Store.acc 86762%num x=code m ->later x past ->fresh x past ->
 cold x=false ->clear x=false ->need x=true ->end_pc past=address x.
Proof.
 move=> M Old New Warm Clean Need.
 have PC:=current_pc snap _ M Clean.
 unfold address. rewrite PC /put fitted_twice.
 case H:(here m);first exact (New m M H Warm Clean Need).
 have E:=Old m M H.
 unfold tag_pc in E. move:H. by destruct m.
Qed.
Theorem propagate m past y:
 Store.acc 86762%num x=code m ->later x past ->fresh x past ->
 cold x=false ->clear x=false ->transfer m x y ->later y (x::past).
Proof.
 move=> M Old New Warm Clean [State [_ [Saved _]]] n Code H.
 rewrite State in Code. have E:=distinguish _ _ Code. subst n.
 have R:end_pc (x::past)=(if fire x then forecast x else end_pc past).
 { cbn [end_pc]. by rewrite Warm Clean. }
 rewrite R /tag_pc Saved /put fitted_twice.
 case O:(here m).
 - have Cross:=new_trigger _ _ O H. have Off:=exclusive snap _ M O Clean Cross.
   have Need:need x=true by rewrite /need Cross orbT.
   have Eq:=delivery _ _ M Old New Warm Clean Need. rewrite Off Eq.
   have Save:save m x=Store.acc 86767%num x.
   { unfold save. move:O. destruct m;try discriminate;by rewrite Cross. }
   by rewrite Save.
 have Off:=held _ _ O H. rewrite Off.
 have Save:save m x=Store.acc 86756%num x by move:O;destruct m.
 rewrite Save. exact (Old m M O).
Qed.
End Edge.
Print Assumptions propagate.
End CSRPortPCIBFBridge.
