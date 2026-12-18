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
From NutFixed Require Import RFPortJointNoAGates.
From NutFixed Require Import RFPortJointClockPins RFPortJointPageTypes RFPortJointBits.
From NutFixed Require Import RFPortJointPageFinish RFPortJointTokenQuietTypes RFPortJointTokenExitTypes
 RFPortJointTokenIdle RFPortJointTokenRelease.
From NutFixed Require Import RFPortJointTokenExitFacts RFPortJointTokenWBTypes
 RFPortJointTokenExitBits RFPortJointTokenExitValid RFPortJointTokenMiss.
Module RFJointTokenOutput.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointPageFinish RFJointTokenExitFacts.
Lemma decide (u w x y l j h q:bool):
 [::u && (if h && ~~(w && ~~((l || j) || (x || y))) then ~~(((x || y) || l) || j) else q)] = [::true] ->
 (l=false /\ j=false) \/ (h=false /\ q=true).
Proof.
 by destruct u,w,x,y,l,j,h,q;vm_compute;intros;try discriminate;auto.
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Theorem clean:Store.acc 3700%num s=[::true] ->
 Store.acc 4301%num s=[::false] /\ Store.acc 4299%num s=[::false].
Proof.
 move=> Out.
 have [W [w Val]]:=b5243 snap. have [H [h Hit]]:=b4936 snap.
 have [L [l Load]]:=b4301 snap. have [J [j St]]:=b4299 snap.
 have [Q [q Wait]]:=b4953 snap.
 have W1:size (Store.acc 3643%num s) = 1 by rewrite (path_value snap _ _ _ _ p3643) T.fit_uint_low size_low.
 have W2:size (Store.acc 3642%num s) = 1 by rewrite (path_value snap _ _ _ _ p3642) T.fit_uint_low size_low.
 have W3:size (Store.acc 3622%num s) = 1 by rewrite (path_value snap _ _ _ _ RFJointTokenIdle.p3622) T.fit_uint_low size_low.
 have [x X]:=bit _ W1. have [y Y]:=bit _ W2. have [u U]:=bit _ W3.
 have Bits:V.frontier_facts te s (RFJointTokenExitBits.seed w x y l j).
 { constructor;first exact (conj W Val).
   constructor;first exact (conj (wire snap _ _ t3643) X).
   constructor;first exact (conj (wire snap _ _ t3642) Y).
   constructor;first exact (conj L Load).
   constructor;first exact (conj J St). constructor. }
 have [Drive Flag]:=RFJointTokenExitBits.values snap _ _ _ _ _ Bits.
 have Ready:V.frontier_facts te s (RFJointTokenExitValid.seed
    (w && ~~((l || j) || (x || y))) h (~~(((x || y) || l) || j)) q u).
 { constructor;first exact (conj (RFJointTokenWBTypes.typed snap _ _ (or_introl Logic.eq_refl)) Drive).
   constructor;first exact (conj H Hit).
   constructor;first exact (conj (t4954 snap) Flag).
   constructor;first exact (conj Q Wait).
   constructor;first exact (conj (wire snap _ _ RFJointTokenIdle.t3622) U). constructor. }
 have Valid:=RFJointTokenExitValid.values snap _ _ _ _ _ Ready.
 rewrite (path_value snap _ _ _ _ RFJointTokenRelease.p3700) Valid single in Out.
 have [[A B]|[A B]]:=decide u w x y l j h q Out.
 - by rewrite Load St A B.
 - rewrite A in Hit. rewrite B in Wait.
   exact (RFJointTokenMiss.miss snap Hit (exclusive snap Wait)).
Qed.
End Run.
Print Assumptions clean.
End RFJointTokenOutput.
