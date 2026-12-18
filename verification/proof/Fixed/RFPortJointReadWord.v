From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import FixedCSRSelect.
Module RFJointReadWord.
Import FixedCSRSelect.FixedCSRSelect.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma typed {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te) :
 TE.vtyp 19145%num te=Fuint 32.
Proof.
 pose f:=RW.
 have T:TE.vtyp 11611%num te=Fuint 32 by rewrite (CheckerSnapshot.CheckerSnapshot.frame snap _ (proj1 input)) (proj2 input).
 have E2:=CheckerSnapshot.CheckerSnapshot.nodes snap _ _ (member f (@Snode VarOrder.T 19145%num (ref 75728%num)) ltac:(do 2 right;by left)).
 have E3:=CheckerSnapshot.CheckerSnapshot.nodes snap _ _ (member f (@Snode VarOrder.T 75728%num (@Emux VarOrder.T (ref 11610%num) (ref 75729%num) (lit 1 0))) ltac:(do 3 right;by left)).
 have E4:=CheckerSnapshot.CheckerSnapshot.nodes snap _ _ (member f (@Snode VarOrder.T 75729%num (@Emux VarOrder.T (ref 75730%num) (ref 11611%num) (lit 5 19))) ltac:(do 4 right;by left)).
 have F4:=proj1 E4. cbn [L.type_of_fexpr ref lit] in F4.
 have T4:TE.vtyp 75729%num te=Fuint 32 by rewrite F4 T.
 have F3:=proj1 E3. cbn [L.type_of_fexpr ref lit] in F3.
 have T3:TE.vtyp 75728%num te=Fuint 32 by rewrite F3 T4.
 by rewrite (proj1 E2);exact T3.
Qed.
Print Assumptions typed.
End RFJointReadWord.
