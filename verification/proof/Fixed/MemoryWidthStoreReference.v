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
From NutFixed Require Import MemoryLaneReports.
Module MemoryWidthStoreReference.
Import CSRRead RFJointReportRows RFJointReportBit RFJointReportStep MemoryLaneReports.
Lemma link: CheckerWiring.chain S.table S.base CheckerWiring.regs 1 10103%num 13838%num [::90175;88493].
Proof. vm_compute;reflexivity. Qed.
Lemma output:hit 13838%num (ref 19042%num).
Proof. vm_compute;reflexivity. Qed.
Lemma polarity (v t b:bool) : b=false -> (v && ~~t)=false ->
 (~~(if v then if t then b else true else b))=true.
Proof. by destruct v,t,b. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary loads stores.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Notation via:=(@RFJointReportBit.via state te).
Local Notation literal:=(@RFJointReportBit.literal state te).
Lemma permit_ok a m p:group a m p ->
 enabled s (trip a)=false ->
 (enabled s (vm a) && ~~enabled s (translated a))=false ->
 enabled s (permit a)=true.
Proof.
 move=> G.
 move/andP:G=>[G PH]. move/andP:G=>[G PB]. move/andP:G=>[G PC].
 move/andP:G=>[G MH]. move/andP:G=>[G MB]. move/andP:G=>[G OK].
 move/andP:G=>[G AL]. move/andP:G=>[G RT]. move/andP:G=>[G BR].
 move/andP:G=>[TP BD].
 have [b [Trip Bad]]:=twin snap _ _ _ TP BD.
 have A:=RFJointReportBit.mux snap _ _ _ _ _ _ BR Logic.eq_refl (via _ _ Bad) literal.
 have D:=wire snap _ _ _ _ _ _ RT A Bad.
 have E:=route snap _ _ _ AL D.
 have R:=invert snap _ _ _ OK E.
 have X:enabled s (trip a)=b by rewrite /enabled (proj2 Trip) onebit.
 have Y:enabled s (permit a)=(~~(if enabled s (vm a) then if enabled s (translated a) then b else true else b)).
 { rewrite /enabled (proj2 R) onebit. reflexivity. }
 rewrite X Y. exact (polarity _ _ _).
Qed.
Lemma present m p v l: checks m p v l ->
 has (mis s) (map fst l)=false -> has (page s) (map fst l)=false ->
 forall g,List.In g (map decode (map fst l)) ->
 enabled s g=true -> approved s (map fst l)=true.
Proof.
 elim:l=>[|[a b] t IH];first by move=> _ _ _ g [].
 move/and3P=>[G _ More].
 cbn [map has approved fst]. unfold mis,page.
 case A:(enabled s (decode a)).
 - move=> M P _ _ _. apply (permit_ok _ _ _ G).
   + case E:(enabled s (trip a));last reflexivity. rewrite E in M. discriminate M.
   + case E:(enabled s (vm a) && ~~enabled s (translated a));last reflexivity. rewrite E in P. discriminate P.
 move=> M P g [Eq|In] On.
 - subst g. by rewrite A in On.
 exact (IH More M P g In On).
Qed.
Theorem valid:Store.acc 10103%num s=[::enabled s 11610%num && approved s (bank false)].
Proof.
 have /andP[Check /andP[V _]]:=certificate false.
 have [_ [_ [VB [_ [_ [E _]]]]]]:=follow snap _ _ _ _ Check.
 have R:=wire snap _ _ _ _ _ _ V E VB.
 have T:=route snap _ _ _ output R.
 rewrite (CheckerWiring.path_value snap _ _ _ _ link) (proj2 T) pick.
 change (C.fit (Fuint 1) [::enabled s 11610%num && approved s (bank false)]=[::enabled s 11610%num && approved s (bank false)]).
 by case:(enabled s 11610%num && approved s (bank false)).
Qed.
Theorem permitted g: List.In g (map decode (bank false)) ->
 is_zero (Store.acc 11610%num s)=false -> is_zero (Store.acc g s)=false ->
 is_zero (Store.acc 70629%num s)=true -> is_zero (Store.acc 70675%num s)=true ->
 Store.acc 10103%num s=[::true].
Proof.
 move=> In Live Gate Mis Page.
 have [A [B _]]:=projection snap false.
 change (enabled s 70629%num=(enabled s 11610%num && has (mis s) (bank false))) in A.
 change (enabled s 70675%num=(enabled s 11610%num && has (page s) (bank false))) in B.
 unfold enabled in A,B. rewrite Mis Live in A. rewrite Page Live in B.
 have H:=present _ _ _ _ (proj1 (andP (certificate false))) (Logic.eq_sym A) (Logic.eq_sym B) g In (negbT Gate).
 rewrite valid. change (approved s (bank false)=true) in H. by rewrite /enabled Live H.
Qed.
End Actual.
Print Assumptions permitted.
Print Assumptions valid.
End MemoryWidthStoreReference.
