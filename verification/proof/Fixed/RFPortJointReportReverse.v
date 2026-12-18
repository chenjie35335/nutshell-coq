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
From NutFixed Require Import RFPortJointReportStep RFPortJointReportTree.
Module RFJointReportReverse.
Import RFJointReportStep.
Import CSRRead RFJointReportBit RFJointReportRows.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary.
Lemma safe (d v t b:bool):
 ~ (d=false /\ is_zero [::~~(if ~~v then if ~~t then b else true else b)]=true) ->
 (if ~~d then if ~~is_zero [::b] then true else false else false)=false /\
 (if ~~d then if ~~v then if ~~t then false else true else false else false)=false.
Proof. destruct d,v,t,b;simpl;intuition discriminate. Qed.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Notation via:=(@RFJointReportBit.via state te).
Local Notation literal:=(@RFJointReportBit.literal state te).
Theorem current a m p:
 group a m p -> bit te s m false -> bit te s p false -> ~blocked s a ->
 bit te s (mhead a) false /\ bit te s (phead a) false.
Proof.
 move=> G M P Reject.
 move/andP:G=>[G PH]. move/andP:G=>[G PB]. move/andP:G=>[G PC].
 move/andP:G=>[G MH]. move/andP:G=>[G MB]. move/andP:G=>[G OK].
 move/andP:G=>[G AL]. move/andP:G=>[G RT]. move/andP:G=>[G BR].
 move/andP:G=>[TP BD].
 have [b [Trip Bad]]:=twin snap _ _ _ TP BD.
 have A:=RFJointReportBit.mux snap _ _ _ _ _ _ BR Logic.eq_refl (via _ _ Bad) literal.
 have D:=wire snap _ _ _ _ _ _ RT A Bad.
 have E:=route snap _ _ _ AL D.
 have R:=invert snap _ _ _ OK E.
 have U:=RFJointReportBit.mux snap _ _ _ _ _ _ MB Logic.eq_refl literal (via _ _ M).
 have I:=wire snap _ _ _ _ _ _ MH U M.
 have Q:=RFJointReportBit.mux snap _ _ _ _ _ _ PC Logic.eq_refl (via _ _ P) literal.
 have W:=wire snap _ _ _ _ _ _ PB Q P.
 have J:=wire snap _ _ _ _ _ _ PH W P.
 rewrite /blocked (proj2 R) /enabled in Reject.
 rewrite /enabled (proj2 Trip) in I. unfold enabled in J.
 have [OK1 OK2]:=safe (is_zero (Store.acc (decode a) s)) (is_zero (Store.acc (vm a) s))
             (is_zero (Store.acc (translated a) s)) b Reject.
 split;[rewrite -OK1; exact I|rewrite -OK2;exact J].
Qed.
Lemma follow rs:check rs -> (forall a,List.In a rs -> ~blocked s a) ->
 bit te s (mtop rs) false /\ bit te s (ptop rs) false.
Proof.
 elim:rs=>[|a rs IH] Good Allowed;first exact (RFJointReportTree.setup snap).
 have /andP [G Next]:=Good.
 have [L R]:=IH Next (fun z Z=>Allowed z (or_intror Z)).
 exact (current _ _ _ G L R (Allowed a (or_introl Logic.eq_refl))).
Qed.
Lemma off (b:bool) (a:bits) : a=[::if b then false else false] -> is_zero a=true.
Proof. move=> ->. by destruct b. Qed.
Theorem clear:
 (forall a,List.In a rows -> ~blocked s a) ->
 is_zero (Store.acc 70649%num s)=true /\
 is_zero (Store.acc 72336%num s)=true.
Proof.
 move=> Good. have /andP[OK /andP[/andP[/andP[/andP[_ A] B] D] E]]:=table.
 have [M P]:=follow rows OK Good.
 have U:=wire snap _ _ _ _ _ _ A M (proj1 (RFJointReportTree.setup snap)).
 have V:=wire snap _ _ _ _ _ _ B P (proj2 (RFJointReportTree.setup snap)).
 have X:=proj2 (route snap _ _ _ D U).
 have Y:=proj2 (route snap _ _ _ E V).
 split.
 - exact (off (enabled s 11610%num) _ X).
 - exact (off (enabled s 11610%num) _ Y).
Qed.
End Actual.
Print Assumptions clear.
End RFJointReportReverse.
