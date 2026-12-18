From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
From Coq Require Import PeanoNat.
From NutFixed Require Import RFPortJointBits.
From NutFixed Require Import RFPortJointImmRoutes RFPortJointFormatRef.
Module CSRPortPCBitsControl.
Import CSRRead RFJointImmediate RFJointFormatRef.
Definition ids:=[::74954%num;74956%num;74958%num;74960%num;74962%num;74964%num].
Definition branch (v:id):=v \in ids.
Definition eligible (v:id):=branch v || (v==74968%num).
Definition triggered s:=enabled s 64884%num || enabled s 64910%num || enabled s 64936%num || enabled s 64962%num || enabled s 64988%num || enabled s 65014%num.
Lemma cut s earlier later v:
 all (fun a=>~~eligible (payload a)) earlier ->
 eligible v ->selected s (earlier++later)=Some (64,v) ->selected s later=Some (64,v).
Proof.
 elim:earlier=>[|a earlier IH];first by [].
 move=> /andP [Off Tail] Good. cbn [cat selected].
 case:(enabled s (test a));last exact (IH Tail Good).
 move=> E. injection E as L Eq. subst v. by rewrite Good in Off.
Qed.
Lemma clean:all (fun a=>~~eligible (payload a)) (take 56 wide).
Proof. vm_compute;reflexivity. Qed.
Theorem controls s v:
 eligible v ->arm_at s 64 v ->enabled s 11610%num=true /\
 (triggered s=branch v /\ (branch v=false ->enabled s 65191%num=true)).
Proof.
 move=> Good [Live Pick]. split;first exact Live.
 have Chosen:selected s wide=Some (64,v).
 { unfold source in Pick. case E:(selected s wide)=>[[w x]|] in Pick.
   - by rewrite E Pick.
   injection Pick as Eq. subst v. discriminate Good. }
 rewrite -(cat_take_drop 56 wide) in Chosen.
 have H:=cut s _ _ _ clean Good Chosen.
 cbn [drop wide selected test payload width] in H.
 unfold triggered.
 case D64884:(enabled s 64884%num) in H |- *;first (injection H as E;subst v;split;[reflexivity|by discriminate]).
 case D64910:(enabled s 64910%num) in H |- *;first (injection H as E;subst v;split;[reflexivity|by discriminate]).
 case D64936:(enabled s 64936%num) in H |- *;first (injection H as E;subst v;split;[reflexivity|by discriminate]).
 case D64962:(enabled s 64962%num) in H |- *;first (injection H as E;subst v;split;[reflexivity|by discriminate]).
 case D64988:(enabled s 64988%num) in H |- *;first (injection H as E;subst v;split;[reflexivity|by discriminate]).
 case D65014:(enabled s 65014%num) in H |- *;first (injection H as E;subst v;split;[reflexivity|by discriminate]).
 case C:(enabled s 65038%num) in H;first (injection H as E;subst v;discriminate Good).
 case J:(enabled s 65191%num) in H |- *.
 - injection H as E. subst v. by split.
 case:(enabled s 65339%num) in H;last discriminate H.
 injection H as E. subst v. discriminate Good.
Qed.
Print Assumptions controls.
End CSRPortPCBitsControl.
