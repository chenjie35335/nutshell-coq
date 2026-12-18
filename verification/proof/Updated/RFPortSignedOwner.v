From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutUpdated Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutUpdated Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutUpdated Require Import RFPortShiftRef RFPortDivider. From NutProof Require Import MUL64Arithmetic.
From NutUpdated Require Import RFPortDivUnsigned RFPortSignedLaunch.
Module RFSignedOwner.
Import RFDivide RFDividerHistory.
Module D:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module A:=MDUDividerDividendAbsoluteValue.
Module B:=MDUDividerAbsoluteValue.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary.
(* Launch is an actual divider handshake. Each owner step since then must
   have held the request. No value of any saved register is a condition. *)
Definition launch x y s :=
 is_zero(Store.acc 79726%num s)=false /\
 (exists tag,List.In tag [::4;6] /\ Store.acc 76033%num s=from_nat 7 tag) /\
 Store.acc 79593%num s=x /\ Store.acc 79591%num s=y.
Definition negative x y := (msb x != msb y) && ~~(y==zeros 64).
Definition saved x y s :=
 size x=64 /\ size y=64 /\
 Store.acc 79708%num s=[::msb x] /\ Store.acc 79706%num s=[::negative x y] /\
 Store.acc 79704%num s=absB y /\ Store.acc 79702%num s=[::false]++absB x.
Section Edge.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation s:=(lane_store v).
Lemma signed :
 (exists tag,List.In tag [::4;6] /\ Store.acc 76033%num s=from_nat 7 tag) ->
 Store.acc 79589%num s=[::true].
Proof.
 move=> [tag [Member Op]].
 have T:=MDUDividerCaptureFields.field_type v 79589%num (Fuint 1)
    ltac:(cbn [MDUDividerCaptureFields.fields List.In];tauto).
 rewrite (lane_reference_connection v 79589%num 79588%num 1
   ltac:(apply MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.statements List.In];tauto) T).
 have Tags:List.In tag DUTDivideControl.tags by destruct Member as [<-|[<-|[]]];cbn [DUTDivideControl.tags List.In];tauto.
 have Sel:List.In (79588%num,true) (DUTDivideControl.fields tag)
   by destruct Member as [<-|[<-|[]]];do 3 right;left.
 by rewrite (DUTDivideControl.control_value v tag _ _ Tags Op Sel).
Qed.
Lemma capture x y : launch x y s -> saved x y (lane_store w).
Proof.
 move=> [Fire [Tag [<- <-]]].
 have Sign:=signed Tag.
 have X:=A.dividend_port_width v. have Y:=B.divisor_port_width v.
 have SA:=MDUDividerSignedCapture.source_sign v 79593%num 80088%num 80082%num
   ltac:(cbn [MDUDividerCaptureFields.fields List.In];tauto) X
   ltac:(cbn [MDUDividerCaptureBindings.statements List.In];tauto)
   ltac:(cbn [MDUDividerCaptureBindings.statements List.In];tauto) Sign.
 have SB:=MDUDividerSignedCapture.source_sign v 79591%num 80085%num 80081%num
   ltac:(cbn [MDUDividerCaptureFields.fields List.In];tauto) Y
   ltac:(cbn [MDUDividerCaptureBindings.statements List.In];tauto)
   ltac:(cbn [MDUDividerCaptureBindings.statements List.In];tauto) Sign.
 have Q:=MDUDividerSignedQuotientReceipt.source_quotient_sign v Sign.
 have AV:Store.acc 80076%num s=absB (Store.acc 79593%num s).
 { rewrite (A.absolute_value v) SA /absB. by destruct (msb (Store.acc 79593%num s)). }
 have BV:Store.acc 80077%num s=absB (Store.acc 79591%num s).
 { rewrite (B.absolute_value v) SB /absB. by destruct (msb (Store.acc 79591%num s)). }
 have [R [Cq [Div Num]]]:=MDUDividerCaptureFields.current_fields _ _ _ _ _ _ _ _ v w.
 rewrite Fire in R,Cq,Div,Num.
 split;first exact X. split;first exact Y.
 split;first by rewrite R SA (D.fit_at_width 1 [::_] Logic.eq_refl).
 split;first by rewrite Cq Q (D.fit_at_width 1 [::_] Logic.eq_refl).
 split;first by rewrite Div (D.fit_at_width 64 _ (B.absolute_width v)) BV.
 by rewrite Num (D.fit_at_width 65 _ (A.twice_width v)) (A.twice_value v) AV.
Qed.
Lemma hold x y : saved x y s -> is_zero(Store.acc 79726%num s)=true -> saved x y (lane_store w).
Proof.
 move=> [X [Y [R [Q [Bv Av]]]]] Quiet.
 have [R1 [Q1 [B1 A1]]]:=MDUDividerCaptureFields.current_fields _ _ _ _ _ _ _ _ v w.
 rewrite Quiet in R1,Q1,B1,A1.
 split;first exact X. split;first exact Y.
 split;first by rewrite R1 R (D.fit_at_width 1 [::_] Logic.eq_refl).
 split;first by rewrite Q1 Q (D.fit_at_width 1 [::_] Logic.eq_refl).
 split;first by rewrite B1 Bv;apply D.fit_at_width;rewrite size_absB.
 by rewrite A1 Av;apply D.fit_at_width;rewrite size_cat size_absB X.
Qed.
End Edge.
Section Trace.
Variables x y:bits.
Inductive owner:Store.t->seq Store.t->Prop :=
 | born before after past : launch x y before -> owner after (before::past)
 | retained before after past : owner before past -> is_zero(Store.acc 79726%num before)=true ->
   owner after (before::past).
Theorem owner_saved choices initial s past :
 owner s past -> forall xs states,logged choices initial xs states (s::past) -> saved x y s.
Proof.
 move=> Owned. induction Owned as [before after past Fired|before after past Own IH Quiet];
 move=> xs states Log;
 have [p [prev [i [v [Past [Current _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log;
 have [p0 [prev0 [i0 [u [Older [Prior _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Past;
 subst after;subst before.
 - exact (capture u v _ _ Fired).
 - exact (hold u v _ _ (IH _ _ Past) Quiet).
Qed.
Definition a:=to_Zpos(absB x).
Definition b:=to_Zpos(absB y).
Variable start:Z.
Definition setup s :=
 controls false s /\ size(Store.acc 79700%num s)=6 /\ counter s=start /\
 (0<=start<=63)%Z /\
 (if Z.eqb b 0 then start=0%Z else (0<=(2*a*2^start)/M.radix<2*b)%Z).
(* The schedule tracks the actual shift and iterative controls and the
   initial skip bound. Only the launch edge supplies the two operands. *)
Inductive schedule:Z->Store.t->seq Store.t->Prop :=
 | shift before after past : owner before past -> setup before -> schedule start after (before::past)
 | iterate n before after past : schedule n before past -> controls true before ->
   (n<64)%Z -> schedule (n+1)%Z after (before::past).
Lemma magnitude word : size word=64 -> (0<=to_Zpos(absB word)<M.radix)%Z.
Proof.
 move=> W. split;first apply to_Zpos_ge0.
 have Bound:=to_Zpos_bounded (absB word). rewrite size_absB W in Bound. exact Bound.
Qed.
Lemma setup_value s : saved x y s -> setup s -> initial_operand a b start s.
Proof.
 move=> [X [Y [_ [_ [_ Areg]]]]] [Ctl [W [Count [Range Bound]]]].
 unfold initial_operand. rewrite Areg. split;first exact Ctl.
 split;first by rewrite size_cat size_absB X. split;first exact W.
 split.
 - rewrite to_Zpos_cat. change ((0+a*2)%Z=(2*a)%Z). ring.
 split;first exact Count. split;first exact (magnitude _ X). split;first exact Range.
 case E:(Z.eqb b 0);rewrite E in Bound;first exact Bound.
 split;last exact Bound. apply Z.eqb_neq in E.
 have H:(0<=b<M.radix)%Z:=magnitude _ Y. lia.
Qed.
Lemma compute_source s : saved x y s -> controls true s -> compute_operand b s.
Proof.
 move=> [_ [Y [_ [_ [Breg _]]]]] Ctl. split;first exact Ctl.
 rewrite Breg. case E:(Z.eqb b 0).
 - apply Z.eqb_eq in E. unfold b in E. have W:=to_Zpos0 E. by rewrite size_absB Y in W.
 - split;first by rewrite size_absB. split;first reflexivity.
   apply Z.eqb_neq in E. have H:(0<=b<M.radix)%Z:=magnitude _ Y. lia.
Qed.
Theorem transport choices initial n s past :
 schedule n s past -> forall xs states,logged choices initial xs states (s::past) ->
 owner s past /\ timed a b start n s past.
Proof.
 move=> Steps. induction Steps as [before after past Own Setup|n before after past Prior IH Controls More];
 move=> xs states Log;
 have [p [prev [i [v [Past _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 - have H:=owner_saved _ _ _ _ Own _ _ Past.
   have [C1 [_ [_ [_ _]]]]:=Setup. have [_ [_ [_ Idle]]]:=C1.
   split;first by apply retained;[exact Own|rewrite Idle].
   exact (begin_shift _ _ _ _ _ _ (setup_value _ H Setup)).
 - have [Own Time]:=IH _ _ Past.
   have H:=owner_saved _ _ _ _ Own _ _ Past.
   have [_ [_ [_ Idle]]]:=Controls.
   split;first by apply retained;[exact Own|rewrite Idle].
   exact (compute _ _ _ _ _ _ _ Time (compute_source _ H Controls) More).
Qed.
Theorem result choices initial xs states s past :
 logged choices initial xs states (s::past) -> schedule 64%Z s past ->
 Store.acc 79706%num s=[::negative x y] /\ Store.acc 79708%num s=[::msb x] /\
 to_Zpos (Store.acc 79721%num s)=quotient a b /\ to_Zpos (Store.acc 79718%num s)=remainder a b.
Proof.
 move=> Log Steps. have [Own Time]:=transport _ _ _ _ _ Steps _ _ Log.
 have [_ [_ [R [Q _]]]]:=owner_saved _ _ _ _ Own _ _ Log.
 exact (conj Q (conj R (actual _ _ _ _ _ _ _ _ _ Log Time))).
Qed.
End Trace.
Print Assumptions capture.
Print Assumptions owner_saved.
Print Assumptions result.
End RFSignedOwner.
