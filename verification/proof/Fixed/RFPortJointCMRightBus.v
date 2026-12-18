From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutFixed Require Import RFPortJointBits RFPortJointNoAGates.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates CSRRead.
From NutFixed Require Import RFPortJointCMRightSelector.
Module RFJointCMRightBus.
Definition joins:=[::lo_module_0_stmt_11315;lo_module_0_stmt_11316;lo_module_0_stmt_11317;lo_module_0_stmt_11318;lo_module_0_stmt_11319;lo_module_0_stmt_11320;lo_module_0_stmt_11321;lo_module_0_stmt_11322;lo_module_0_stmt_11323].
Lemma valid:all (check_node dictionary) joins.
Proof. vm_compute;reflexivity. Qed.
Definition seed (k:nat) (f h l j:bits):=[::(85789%num,(Fuint 1,zeros 1));
 (85788%num,(Fuint 5,zeros 5));
 (85786%num,(Fuint 5,zeros 5));
 (85784%num,(Fuint 5,if k==2 then f else zeros 5));
 (85782%num,(Fuint 5,if k==4 then f else zeros 5));
 (85780%num,(Fuint 5,if k==5 then j else zeros 5));
 (85778%num,(Fuint 4,if k==6 then h++[::true] else zeros 4));
 (85776%num,(Fuint 4,if k==7 then l++[::true] else zeros 4));
 (85774%num,(Fuint 1,[::k==8]));
 (85772%num,(Fuint 2,[::false;k==9]))].
Definition result (k:nat) (f h l j:bits):=match k with
 | 0=>zeros 5 | 5=>j | 2 | 4=>f
 | 6=>h++[::true;false]
 | 7=>l++[::true;false]
 | 8=>from_nat 5 1
 | _=>from_nat 5 2 end.
Definition ok k f h l j:= V.check_value_target 85735%num (result k f h l j)
 (V.run_value_flow (seed k f h l j) joins).
Lemma check2:all (fun x=>ok 2 x [::] [::] [::]) (words 5).
Proof. vm_compute;reflexivity. Qed.
Lemma check5:all (fun x=>ok 5 [::] [::] [::] x) (words 5).
Proof. vm_compute;reflexivity. Qed.
Lemma check0:ok 0 [::] [::] [::] [::]. Proof. vm_compute;reflexivity. Qed.
Local Opaque joins.
Lemma checked k (f h l j:bits) :
 List.In k RFJointCMRightSelector.allowed -> size f=5 -> size h=3 -> size l=3 -> size j=5 -> ok k f h l j.
Proof.
 move=> [<-|[<-|[<-|[]]]] F H L J.
 - exact check0.
 - exact (allP check2 _ (listed _ _ F)).
 - exact (allP check5 _ (listed _ _ J)).
Qed.
End RFJointCMRightBus.
