From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import LoRFRegisterFacts TLBRegisterProjection ValueFlowCertificates ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CSRRegister ActualEdgeSnapshot.
From NutProof Require Import LoExpressionFacts.
From NutFixed Require Import CheckerRows CheckerSnapshot CheckerWiring ForwardNodes
 RFPortJointDivTypes RFPortJointDivCounter RFPortJointDivTerminal.
From NutFixed Require Import RFPortJointDivDrive RFPortJointDivSignals RFPortJointDivControl
 RFPortJointDivRegister RFPortJointMulStages RFPortJointMulOutput RFPortJointMulSignals.
From NutFixed Require Import RFPortJointDivOutput RFPortJointDivLedger RFPortJointDivHold RFPortJointDivAdvance RFPortJointDivCount.
Module RFJointDivPhase.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane RFJointDivLedger RFJointDivAdvance
 RFJointDivControl RFJointDivSignals RFJointMulSignals.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition legal x past:=exists n m,n<5 /\ shape x n m /\ track n x past /\
 (n != 0 -> wants_div x=true /\ m=true).
Lemma cold s past: shape s 0 false -> legal s past.
Proof.
 move=> B. exists 0,false. split;first reflexivity. split;first exact B. split;first constructor. discriminate.
Qed.
Section Step.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Theorem gates n m:n<5 -> shape x n m ->
 Store.acc 79738%num x=[::(n==0)&&wants_div x] /\
 Store.acc 79742%num x=[::n==1] /\ Store.acc 79747%num x=[::n==2] /\
 Store.acc 79753%num x=[::n==3].
Proof.
 move=> N [A [B M]]. have H:=RFJointDivSignals.actual snap n N A B.
 split;first exact (proj2 (H 79738%num (Fuint 1) [::(n==0)&&wants_div x] ltac:(do 3 right;left;reflexivity))).
 split;first exact (proj2 (H 79742%num (Fuint 1) [::n==1] ltac:(do 4 right;left;reflexivity))).
 split;first exact (proj2 (H 79747%num (Fuint 1) [::n==2] ltac:(do 5 right;left;reflexivity))).
 exact (proj2 (H 79753%num (Fuint 1) [::n==3] ltac:(do 6 right;left;reflexivity))).
Qed.
Lemma schedule n m past:
 n<5 -> shape x n m -> track n x past ->
 wants_div x=true -> held x -> is_zero (Store.acc 1297%num x)=true ->
 track (next_state n (wants_div x) (terminal x)) y (x::past).
Proof.
 move=> Bound Pins Before W H R0. have [Start [L [S Q]]]:=gates _ _ Bound Pins.
 have Counter:=count_next v w n m Bound.
 have B:=proj1 (proj2 Pins).
 destruct n as [|[|[|[|[|n]]]]];try discriminate Bound.
 - rewrite W. apply accepted. split;last exact H. by rewrite W in Start.
 - have E:=Counter Logic.eq_refl Pins R0.
   inversion Before;subst. apply RFJointDivLedger.logged;[assumption|exact (conj Start H)|exact E].
 - have E:=Counter Logic.eq_refl Pins R0.
   have Eq:RFJointDivCount.count y=RFJointDivCount.count x.
   { rewrite /RFJointDivCount.count E.
     change (RFJointDivCount.total (low 6 (Store.acc 79712%num x))=RFJointDivCount.total (Store.acc 79712%num x)).
     by rewrite -{1}B low_size. }
   exact (start x y _ Before H (conj L (conj S (conj Q Start))) B Eq).
 - have E:=Counter Logic.eq_refl Pins R0.
   have Eq:Store.acc 79712%num y=RFJointDivCount.step (Store.acc 79712%num x).
   { change (Store.acc 79712%num y=low 6 (Store.acc 79754%num x)) in E.
     unfold lane_store in E |- *. rewrite E (RFJointDivCount.value snap) /RFJointDivCount.step.
     exact (low_low _ (leqnn 6)). }
   exact (step_count x y _ Before H (conj L (conj S (conj Q Start))) B Eq).
 - exact (idle _ _).
Qed.
Theorem advance past:legal x past ->
 (wants_div x=true -> is_zero (Store.acc 1297%num x)=true) ->
 legal y (x::past).
Proof.
 move=> [n [m [Bound [Pins [Before Active]]]]] Low.
 have [A [B M]]:=Pins.
 have F:(n != 0 -> m=true) by move=> N;exact (proj2 (Active N)).
 have Need:(next_state n (wants_div x) (terminal x) != 0 -> wants_div x=true).
 { case Z:(n==0);last by move=> _; exact (proj1 (Active (negbT Z))).
   rewrite (eqP Z). by case:(wants_div x). }
 have Next:=drive v w n m Bound Pins (fun P=>Low (Need P)).
 exists (next_state n (wants_div x) (terminal x)),(division x).
 split;first exact (next_bound _ _ _ Bound). split;first exact Next.
 case Zero:(next_state n (wants_div x) (terminal x)==0).
 - rewrite (eqP Zero). split;first exact (idle _ _). discriminate.
 - have W:=Need (negbT Zero).
   have Unfinished:n != 4.
   { apply/eqP. move=> Eq. by rewrite Eq in Zero. }
   have Stop:=RFJointDivOutput.stopped snap n m Bound A M F W B Unfinished.
   have [H Carry]:=RFJointDivHold.stable v w W Stop (Low W).
   split;first exact (schedule n m _ Bound Pins Before W H (Low W)).
   move=> _. have /andP[_ D]:=W. exact (conj Carry D).
Qed.
End Step.
Theorem result {choices phase states state te} (snap:S.snapshot choices phase states state te) past:
 let s:=C.current_values state in legal s past -> wants_div s=true ->
 is_zero (Store.acc 8856%num s)=false -> track 4 s past.
Proof.
 move=> s [n [m [N [[A [B M]] [Before Active]]]]] W Fire.
 case E:(n==4);first by rewrite -(eqP E).
 have P:(n != 0 -> m=true) by move=> H;exact (proj2 (Active H)).
 have Stop:=RFJointDivOutput.stopped snap n m N A M P W B (negbT E).
 by rewrite Stop in Fire.
Qed.
Print Assumptions advance.
Print Assumptions result.
End RFJointDivPhase.
