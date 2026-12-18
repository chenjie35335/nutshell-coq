From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortData.
Module CSRPortModeLogic.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData.
Definition three := [::true;true].
Definition destination (d:bool) := if d then [::true;false] else three.
Definition narrow := C.fit (Fuint 2).
Definition spp s := narrow (C.fit (Fuint 1) (extract 8 8 (norm s)) ++ [::false]).
Definition mpp s := narrow (extract 12 11 (norm s)).
Definition ms y := active y 45115%num && active y 45128%num.
Definition ss y := active y 45344%num && ~~active y 45354%num.
Definition dut x :=
 if active x 76042%num then three else
 if active x 77895%num then destination (active x 77999%num) else
 if active x 78033%num then [::false;false] else
 if active x 78131%num then spp (Store.acc 76599%num x) else
 if active x 78233%num then mpp (Store.acc 76599%num x) else narrow (Store.acc 76658%num x).
Definition normal y :=
 if ms y then mpp (Store.acc 21061%num y)
 else if ss y then spp (Store.acc 21061%num y)
 else narrow (Store.acc 19164%num y).
Definition reference y :=
 if active y 10444%num then three else
 if active y 11610%num then
    if active y 19315%num then destination (active y 19320%num)
    else normal y
 else narrow (Store.acc 19164%num y).
Definition links x y :=
 active x 77895%num=(active y 11610%num && active y 19315%num) /\
 (active x 77895%num=true -> active x 77999%num=active y 19320%num) /\
 (active x 77895%num=false ->
  active x 78033%num=false /\
  active x 78131%num=(active y 11610%num && ~~ms y && ss y) /\
  active x 78233%num=(active y 11610%num && ms y) /\
  (active x 78131%num=true -> spp (Store.acc 76599%num x)=spp (Store.acc 21061%num y)) /\
  (active x 78233%num=true -> mpp (Store.acc 76599%num x)=mpp (Store.acc 21061%num y))).
Lemma step x y :
 active y 10444%num=false -> active x 76042%num=false -> links x y ->
 Store.acc 76658%num x=Store.acc 19164%num y -> dut x=reference y.
Proof.
 move=> ResetY ResetX [Trap [Dest Ret]] Prior.
 rewrite /dut /reference ResetY ResetX Prior.
 case T:(active x 77895%num).
 - rewrite T in Trap. have /andP [L F]:=Logic.eq_sym Trap.
   by rewrite (Dest T) L F.
 have [U [S [M [OldS OldM]]]]:=Ret T.
 rewrite T in Trap. rewrite U S M. rewrite S in OldS. rewrite M in OldM.
 case L:(active y 11610%num) in Trap OldS OldM |- *;last reflexivity.
 have F:active y 19315%num=false:=Logic.eq_sym Trap. rewrite F /normal.
 case A:(ms y) in OldS OldM |- *;first exact (OldM Logic.eq_refl).
 case B:(ss y) in OldS |- *;last reflexivity. exact (OldS Logic.eq_refl).
Qed.
Lemma reset x y : active x 76042%num=true -> active y 10444%num=false ->
 active y 11610%num=false -> Store.acc 19164%num y=three -> dut x=reference y.
Proof. move=> X Y L R. by rewrite /dut /reference X Y L R. Qed.
Lemma repeat_narrow b : narrow (narrow b)=narrow b.
Proof. exact (fitted_twice 2 b). Qed.
Lemma normalized x : narrow (dut x)=dut x.
Proof.
 rewrite /dut /destination /mpp /spp.
 case:(active x 76042%num);first reflexivity.
 case:(active x 77895%num);first by case:(active x 77999%num).
 case:(active x 78033%num);first reflexivity.
 by case:(active x 78131%num);[|case:(active x 78233%num)];apply repeat_narrow.
Qed.
Print Assumptions step.
End CSRPortModeLogic.
