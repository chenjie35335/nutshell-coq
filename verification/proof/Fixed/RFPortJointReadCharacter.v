From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortJointReadRows RFPortLoadReference.
From NutFixed Require Import RFPortJointReadSource RFPortJointReadMask RFPortJointReadTree
 RFPortJointReady RFPortJointReadyCone FixedCSRCommon.
From NutFixed Require Import RFPortJointReadValid.
Module RFJointReadCharacter.
Import RFJointReadRows RFJointReadTree ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition request s:= is_zero (Store.acc 11610%num s)=false /\
  exists op, RFJointReadSource.active s op.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Edge.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma off:Store.acc 19186%num s=[::false].
Proof.
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ fallback) Logic.eq_refl.
 exact E.
Qed.
Lemma decision op :
 Store.acc (allow op) s=Store.acc (guard op) s /\
 size (Store.acc (guard op) s) = 1.
Proof.
 have A:=S.nodes snap _ _ (RFJointReadRows.member op (node (guard op) (invert (exc op))) ltac:(do 2 right;by left)).
 have B:=S.nodes snap _ _ (RFJointReadRows.member op (node (allow op) (invert (exc op))) ltac:(do 3 right;by left)).
 have [_ Eq]:=node_legacy _ _ _ _ _ _ _ A Logic.eq_refl.
 have [_ Alt]:=node_legacy _ _ _ _ _ _ _ B Logic.eq_refl.
 split;first by rewrite Alt Eq.
 have Ty:TE.vtyp (guard op) te=Fuint 1:=proj1 A.
 have [w [_ Norm]]:=proj2 A.
 by rewrite Norm -(proj1 A) Ty fit_uint_low size_low.
Qed.
Lemma none ks:links ks ->
 (forall k,List.In k ks -> ~RFJointReadSource.active s k) ->
 TE.vtyp (top ks) te=Fuint 1 /\ Store.acc (top ks) s=[::false].
Proof.
 elim:ks=>[|a ks IH].
 - move=> _ _. exact (conj (proj1 (S.nodes snap _ _ fallback)) off).
 move/andP=>[/eqP Path Rest] Never.
 have [T Low]:=IH Rest (fun op H=>Never op (or_intror H)).
 have E:=S.nodes snap _ _ (RFJointReadRows.member a (node (head a) (mux (gate a) (allow a) (tail a))) ltac:(do 4 right;by left)).
 rewrite Path in E. have [A _]:=allowed snap a. have [Width Value]:=RFJointReadTree.choose _ _ _ _ E A T.
 split;first exact Width. change (Store.acc (head a) s=[::false]).
 rewrite Value. case Hit:(is_zero (Store.acc (gate a) s));first by rewrite Low.
 have [Eq Len]:=decision a. rewrite Eq.
 case Check:(is_zero (Store.acc (guard a) s));last exact (False_ind _ (Never _ (or_introl Logic.eq_refl) (conj Hit Check))).
 move:Len Check. generalize (Store.acc (guard a) s). by case=>[|[] [|h t]].
Qed.
Lemma result :
 (request s -> Store.acc 10112%num s=[::true]) /\
 (~request s -> Store.acc 10112%num s=[::false]).
Proof.
 have Unique:@RFJointReadTree.onehot state.
 { move=> a b Left Right. exact (RFJointReadMask.disjoint a b _
     (RFJointReadMask.from_gate snap a Left) (RFJointReadMask.from_gate snap b Right)). }
 have [Ty Use]:=RFJointReadTree.tree snap _ Unique RFJointReadTree.connected.
 have Fallback:=S.nodes snap _ _ RFJointReadTree.fallback.
 have Driver:=S.nodes snap _ _ RFJointReadValid.final_driver.
 have [T U]:=RFJointReadTree.choose 19044%num 11610%num 19187%num 19186%num Driver Ty (proj1 Fallback).
 have [_ A]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ RFJointReadValid.alias) Logic.eq_refl.
 change (Store.acc 13841%num s=C.fit (TE.vtyp 19044%num te) (Store.acc 19044%num s)) in A.
 rewrite (path_value snap _ _ _ _ RFJointReadValid.route) A T U.
 split.
 - move=> [Live [k [Gate Permit]]].
   have Root:Store.acc 19187%num s=[::true]:=Use k (RFJointReadValid.listed k) Gate Permit.
   by rewrite Live Root.
 - move=> Denied. case Live:(is_zero (Store.acc 11610%num s));first by rewrite off.
   have Root:Store.acc 19187%num s=[::false]:=
     proj2 (none _ connected (fun k _ Active=>Denied (conj Live (ex_intro _ k Active)))).
   by rewrite Root.
Qed.
Lemma dec ks : (exists k,List.In k ks /\ RFJointReadSource.active s k) \/
 (forall k,List.In k ks -> ~RFJointReadSource.active s k).
Proof.
 elim:ks=>[|k ks IH];first by right;move=> op [].
 case:IH=>[[op [M H]]|No];first by left;exists op;split;[right|].
 case G:(is_zero (Store.acc (gate k) s));case P:(is_zero (Store.acc (guard k) s)).
 - right. move=> op [<-|M];[move=> [Q _];by rewrite G in Q|exact (No _ M)].
 - right. move=> op [<-|M];[move=> [Q _];by rewrite G in Q|exact (No _ M)].
 - right. move=> op [<-|M];[move=> [_ Q];by rewrite P in Q|exact (No _ M)].
 - left. exists k. split;first by left. exact (conj G P).
Qed.
Theorem actual : Store.acc 10112%num s=[::true] <-> request s.
Proof.
 split;last exact (proj1 result).
 move=> Eq. case Live:(is_zero (Store.acc 11610%num s)).
 - have Bad:~request s by move=>[H _];rewrite Live in H.
   by rewrite (proj2 result Bad) in Eq.
 case:(dec RFJointReadRows.lanes)=>[[k [_ H]]|Off];first exact (conj Live (ex_intro _ k H)).
 have Bad:~request s by move=>[_ [k H]]; exact (Off k (RFJointReadValid.listed k) H).
 by rewrite (proj2 result Bad) in Eq.
Qed.
End Edge.
Print Assumptions result.
Print Assumptions actual.
End RFJointReadCharacter.
