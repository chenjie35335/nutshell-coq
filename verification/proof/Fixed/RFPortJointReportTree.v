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
From NutFixed Require Import RFPortJointReportStep.
Module RFJointReportTree.
Import CSRRead RFJointReportBit RFJointReportRows RFJointReportStep.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary rows.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma setup:
 bit te s 70651%num false /\ bit te s 72338%num false.
Proof.
 have /andP[_ /andP[/andP[/andP[/andP[/andP[M P] _] _] _] _]]:=table.
 exact (conj (source snap _ false M) (source snap _ false P)).
Qed.
Lemma chain rs: check rs ->
 exists x y, bit te s (mtop rs) x /\ bit te s (ptop rs) y /\
 (x=false -> y=false -> forall a,List.In a rs -> ~ blocked s a).
Proof.
 elim:rs=>[|a rs IH].
 - move=> _. exists false,false. split;first exact (proj1 setup).
   split;first exact (proj2 setup). by move=> _ _ b [].
 - move/andP=>[G R]. have [x [y [M [P Tail]]]]:=IH R.
   have [v [w [I [J Step]]]]:=step snap _ _ _ _ _ G M P.
   exists v,w. split;first exact I. split;first exact J.
   move=> V W. have [X [Y Safe]]:=Step V W.
   move=> b [<-|L];first exact Safe. exact (Tail X Y b L).
Qed.
Theorem effective :
 is_zero (Store.acc 11610%num s)=false ->
 is_zero (Store.acc 70649%num s)=true ->
 is_zero (Store.acc 72336%num s)=true ->
 forall a,List.In a rows -> ~blocked s a.
Proof.
 move=> Live AM PF.
 have /andP[OK /andP[/andP[/andP[/andP[_ A] B] D] E]]:=table.
 have [x [y [M [P Rest]]]]:=chain rows OK.
 have U:=wire snap _ _ _ _ _ _ A M (proj1 setup).
 have V:=wire snap _ _ _ _ _ _ B P (proj2 setup).
 have X:=proj2 (route snap _ _ _ D U).
 have Y:=proj2 (route snap _ _ _ E V).
 rewrite X /enabled Live in AM. rewrite Y /enabled Live in PF.
 apply Rest;[by destruct x|by destruct y].
Qed.
End Actual.
Print Assumptions effective.
End RFJointReportTree.
