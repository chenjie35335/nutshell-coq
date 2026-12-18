From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations LoInputKeys LoEvalInputs LoRootInstances.
From NutFixed Require Import CSRZero CSRRegister CSRTypePath UpdatedStatic ResetExecution
 CSRPortPairs CSRPortData CSRPortTrapLogic CSRPortSilent CSRPortALU CSRPortArithmetic
 CSRPortDecode DUTAdd64Cone CSRIdPredicates.
From NutFixed Require Import CSRPortReserved CSRPortIRQMasks CSRPortWindow.
Import CSRPortArithmetic.CSRPortArithmetic CSRPortALU.CSRPortALU CSRPortData.CSRPortData
 CSRPortSilent.CSRPortSilent CSRPortReserved.CSRPortReserved CSRPortIRQMasks
 CSRPortWindow.CSRPortWindow.
From NutProof Require DecoderMaskProjection.
From NutFixed Require Import CSRPortIRQPolicy.
Module CSRPortIRQClosure.
Import CSRPortIRQPolicy.CSRPortIRQPolicy.
Lemma zero:machine (zeros 64).
Proof. by exists false,false,false,false,false,false. Qed.
Lemma stable x : machine x -> norm x=x.
Proof. move=> [a [b [c [d [e [f ->]]]]]]. reflexivity. Qed.
Lemma joined x y:machine x -> machine y -> machine (union x y).
Proof.
 move=> [a [b [c [d [e [f ->]]]]]] [g [h [i [j [k [l ->]]]]]].
 by exists (a||g),(b||h),(c||i),(d||j),(e||k),(f||l).
Qed.
Definition cut z m:=andB (low 64 z) m.
Lemma masked z m : size m=64 -> inter z m=cut z m.
Proof.
 move=> Sz. rewrite /inter /norm dut_fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have K:=low_size m. by rewrite Sz in K;rewrite K.
Qed.
Lemma source z m : (m=machine_mask \/ m=irq_mask) -> machine (inter z m).
Proof.
 move=> Either.
 have L:size m=64 by case:Either=> ->.
 rewrite masked;last exact L. unfold cut.
 have W:=size_low 64 z. move:W. generalize (low 64 z).
 move=> [|a0 xs];first discriminate.
 case:xs=>[|a1 xs];first discriminate.
 case:xs=>[|a2 xs];first discriminate.
 case:xs=>[|a3 xs];first discriminate.
 case:xs=>[|a4 xs];first discriminate.
 case:xs=>[|a5 xs];first discriminate.
 case:xs=>[|a6 xs];first discriminate.
 case:xs=>[|a7 xs];first discriminate.
 case:xs=>[|a8 xs];first discriminate.
 case:xs=>[|a9 xs];first discriminate.
 case:xs=>[|a10 xs];first discriminate.
 case:xs=>[|a11 xs];first discriminate.
 move=> W. have Size:size xs=52 by injection W.
 have Clear:=andB0 xs. rewrite Size in Clear.
 have Rest:andB xs (zeros 52)=zeros 52:=Clear.
 case:Either=> ->.
 - exists a1,a3,a5,a7,a9,a11.
   change (andB (a0::a1::a2::a3::a4::a5::a6::a7::a8::a9::a10::a11::xs) (false::true::false::true::false::true::false::true::false::true::false::true::zeros 52)=flags a1 a3 a5 a7 a9 a11).
   by rewrite !andB_cons Rest !andbF !andbT.
 - exists a1,false,a5,false,a9,false.
   change (andB (a0::a1::a2::a3::a4::a5::a6::a7::a8::a9::a10::a11::xs) (false::true::false::false::false::true::false::false::false::true::false::false::zeros 52)=flags a1 false a5 false a9 false).
   by rewrite !andB_cons Rest !andbF !andbT.
Qed.
Lemma preserved d m:machine d -> (m=machine_mask \/ m=irq_mask) -> machine (inter d (invert m)).
Proof.
 move=> [a [b [c [d0 [e [f ->]]]]]] [->|->].
 - by exists (a&&false),(b&&false),(c&&false),(d0&&false),(e&&false),(f&&false).
 by exists (a&&false),(b&&true),(c&&false),(d0&&true),(e&&false),(f&&true).
Qed.
Lemma merged d z m:machine d -> (m=machine_mask \/ m=irq_mask) -> machine (merge m d z).
Proof. move=> M Mask. exact (joined _ _ (preserved d m M Mask) (source z m Mask)). Qed.
Print Assumptions merged.
End CSRPortIRQClosure.
