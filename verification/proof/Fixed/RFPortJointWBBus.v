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
From NutFixed Require Import RFPortJointWBSelector.
Module RFJointWBBus.
Definition joins:=[::lo_module_0_stmt_11344;lo_module_0_stmt_11345;lo_module_0_stmt_11346;lo_module_0_stmt_11347;lo_module_0_stmt_11348;lo_module_0_stmt_11349;lo_module_0_stmt_11350;lo_module_0_stmt_11351;lo_module_0_stmt_11352;lo_module_0_stmt_11357].
Lemma valid:all (check_node dictionary) joins.
Proof. vm_compute;reflexivity. Qed.
Definition seed (k:nat) (f h l:bits):=[::(85756%num,(Fuint 1,zeros 1));
 (85755%num,(Fuint 5,zeros 5));
 (85753%num,(Fuint 5,zeros 5));
 (85751%num,(Fuint 5,if k==2 then f else zeros 5));
 (85749%num,(Fuint 5,if k==4 then f else zeros 5));
 (85747%num,(Fuint 5,zeros 5));
 (85745%num,(Fuint 4,if k==6 then h++[::true] else zeros 4));
 (85743%num,(Fuint 4,if k==7 then l++[::true] else zeros 4));
 (85741%num,(Fuint 1,[::k==8]));
 (85739%num,(Fuint 2,[::false;k==9]))].
Definition result (k:nat) (f h l:bits):=match k with
 | 2 | 4=>f
 | 6=>h++[::true;false]
 | 7=>l++[::true;false]
 | 8=>from_nat 5 1
 | _=>from_nat 5 2 end.
Definition ok k f h l:= V.check_value_target 85731%num (result k f h l)
 (V.run_value_flow (seed k f h l) joins).
Lemma check2:all (fun x=>ok 2 x [::] [::]) (words 5).
Proof. vm_compute;reflexivity. Qed.
Lemma check4:all (fun x=>ok 4 x [::] [::]) (words 5).
Proof. vm_compute;reflexivity. Qed.
Lemma check6:all (fun x=>ok 6 [::] x [::]) (words 3).
Proof. vm_compute;reflexivity. Qed.
Lemma check7:all (fun x=>ok 7 [::] [::] x) (words 3).
Proof. vm_compute;reflexivity. Qed.
Lemma check8:ok 8 [::] [::] [::]. Proof. vm_compute;reflexivity. Qed.
Lemma check9:ok 9 [::] [::] [::]. Proof. vm_compute;reflexivity. Qed.
Local Opaque joins.
Lemma checked k (f h l:bits) :
 List.In k RFJointWBSelector.allowed -> size f=5 -> size h=3 -> size l=3 -> ok k f h l.
Proof.
 move=> [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]] F H L.
 - exact (allP check2 _ (listed _ _ F)).
 - exact (allP check4 _ (listed _ _ F)).
 - exact (allP check6 _ (listed _ _ H)).
 - exact (allP check7 _ (listed _ _ L)).
 - exact check8.
 - exact check9.
Qed.
Print Assumptions checked.
End RFJointWBBus.
