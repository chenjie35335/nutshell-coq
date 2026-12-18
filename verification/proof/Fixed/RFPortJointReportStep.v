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

From NutFixed Require Import RFPortJointReportBit.
From NutFixed Require Import RFPortJointReportRows.
Module RFJointReportStep.
Import CSRRead RFJointReportBit RFJointReportRows.
Definition blocked s a:=is_zero (Store.acc (decode a) s)=false /\ is_zero (Store.acc (permit a) s)=true.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Lemma classify (d v t b x y:bool):
 (if ~~d then if ~~is_zero [::b] then true else x else x)=false ->
 (if ~~d then if ~~v then if ~~t then y else true else y else y)=false ->
 x=false /\ y=false /\
 ~ (d=false /\ is_zero [::~~(if ~~v then if ~~t then b else true else b)]=true).
Proof. destruct d,v,t,b,x,y;simpl;intuition discriminate. Qed.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Notation via:=(@RFJointReportBit.via state te).
Local Notation literal:=(@RFJointReportBit.literal state te).
Lemma wire x y z w b c:
 hit x (gate (ref y) (ref z) (ref w)) -> bit te s z b -> bit te s w c ->
 bit te s x (if enabled s y then b else c).
Proof. move=> H A B. exact (RFJointReportBit.mux snap _ _ _ _ _ _ H Logic.eq_refl (via _ _ A) (via _ _ B)). Qed.
Theorem step a m p x y:
 group a m p -> bit te s m x -> bit te s p y ->
 exists v w, bit te s (mhead a) v /\ bit te s (phead a) w /\
 (v=false -> w=false -> x=false /\ y=false /\ ~blocked s a).
Proof.
 move=> G M P.
 move/andP:G=>[G PH]. move/andP:G=>[G PB]. move/andP:G=>[G PC].
 move/andP:G=>[G MH]. move/andP:G=>[G MB]. move/andP:G=>[G OK].
 move/andP:G=>[G AL]. move/andP:G=>[G RT]. move/andP:G=>[G BR].
 move/andP:G=>[TP BD].
 have [b [Trip Bad]]:=twin snap _ _ _ TP BD.
 have A:=RFJointReportBit.mux snap _ _ _ _ _ _ BR Logic.eq_refl (via _ _ Bad) literal.
 have D:=wire _ _ _ _ _ _ RT A Bad.
 have E:=route snap _ _ _ AL D.
 have R:=invert snap _ _ _ OK E.
 have U:=RFJointReportBit.mux snap _ _ _ _ _ _ MB Logic.eq_refl literal (via _ _ M).
 have I:=wire _ _ _ _ _ _ MH U M.
 have Q:=RFJointReportBit.mux snap _ _ _ _ _ _ PC Logic.eq_refl (via _ _ P) literal.
 have W:=wire _ _ _ _ _ _ PB Q P.
 have J:=wire _ _ _ _ _ _ PH W P.
 eexists. eexists. split;first exact I. split;first exact J.
 
 rewrite /blocked (proj2 R) /enabled (proj2 Trip).
 exact (classify (is_zero (Store.acc (decode a) s)) (is_zero (Store.acc (vm a) s))
                  (is_zero (Store.acc (translated a) s)) b x y).
Qed.
End Actual.
Print Assumptions step.
End RFJointReportStep.
