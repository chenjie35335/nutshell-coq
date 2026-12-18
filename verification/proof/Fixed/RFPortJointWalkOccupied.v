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
From NutFixed Require Import RFPortJointPageFinish RFPortJointTokenFire RFPortJointTokenMark.
From NutFixed Require Import RFPortJointTokenRelease RFPortJointTokenTypes RFPortJointExitPage
 TLBExecution PCPortRegisters RFPortJointTokenUpdate RFPortJointPageToken.
Module RFJointWalkOccupied.
Import RFJointTokenRelease ActualFlatEdgeView ActualRegisterLane.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates RFJointClockPins RFJointBits RFJointPageFinish.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma quiet (a:bool):Store.acc 3542%num s=[::a] ->
 Store.acc 3731%num s=[::false] -> Store.acc 80464%num s=[::false].
Proof.
 move=> A.
 have W3616:size (Store.acc 3616%num s) = 1 by rewrite (path_value snap _ _ _ _ p3616) T.fit_uint_low size_low.
 have [r B3616]:=bit _ W3616.
 have W3700:size (Store.acc 3700%num s) = 1 by rewrite (path_value snap _ _ _ _ p3700) T.fit_uint_low size_low.
 have [v B3700]:=bit _ W3700.
 have W3643:size (Store.acc 3643%num s) = 1 by rewrite (path_value snap _ _ _ _ p3643) T.fit_uint_low size_low.
 have [l B3643]:=bit _ W3643.
 have W3642:size (Store.acc 3642%num s) = 1 by rewrite (path_value snap _ _ _ _ p3642) T.fit_uint_low size_low.
 have [t B3642]:=bit _ W3642.
 have F:V.frontier_facts te s (RFJointTokenFire.seed r v a l t).
 { constructor;first exact (conj (wire snap _ _ t3616) B3616).
   constructor;first exact (conj (wire snap _ _ t3700) B3700).
   constructor;first exact (conj (wire snap _ _ t3542) A).
   constructor;first exact (conj (wire snap _ _ t3643) B3643).
   constructor;first exact (conj (wire snap _ _ t3642) B3642). constructor. }
 have [Fire _]:=RFJointTokenFire.values snap _ _ _ _ _ F.
 rewrite (path_value snap _ _ _ _ p3731) Fire single.
 case:(r && v);first discriminate.
 destruct l,t;try discriminate. move=> _.
 exact (RFJointExitPage.off snap B3643 B3642).
Qed.
End Run.
Section Pair.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Context {next sample' states'} (w:edge_view choices next states sample' states').
Local Notation y:=(lane_store w).
Theorem clean (token mark:bool):
 Store.acc 3566%num x=[::token] -> Store.acc 3542%num x=[::mark] ->
 Store.acc 3729%num x=[::false] -> Store.acc 3566%num y=[::true] ->
 Store.acc 3566%num x=[::true] /\ Store.acc 80464%num x=[::false].
Proof.
 move=> Token M Push New. have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have [r [out [pf [Fire _]]]]:=RFJointTokenRelease.outputs Snap _ M.
 have Drive:=RFJointTokenUpdate.drive Snap _ _ _ Fire Token Push.
 have V:=RFJointTokenTypes.typed Snap 3565%num (Fuint 1) (or_intror (or_intror (or_introl Logic.eq_refl))).
 rewrite (RFJointPageToken.current_carry w _ (view_root v)) (RFJointPageToken.next_value v V) in New.
 case:(is_zero _) in New;last discriminate.
 rewrite Drive RFJointPageFinish.single in New.
 have Good:token=true /\ ((r && out) || pf)=false.
 { move: New. case:(is_zero _);destruct token,r,out,pf;cbn;intros;try discriminate;split;reflexivity. }
 have [B No]:=Good. rewrite B in Token. rewrite No in Fire.
 exact (conj Token (quiet Snap _ M Fire)).
Qed.
End Pair.
Print Assumptions clean.
End RFJointWalkOccupied.
