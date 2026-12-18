From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutFixed Require Import RFPortMulPipeline RFPortJoint RFPortPaired.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutFixed Require Import RFPortShiftRef RFPortDivider. From NutProof Require Import MUL64Arithmetic.
From NutFixed Require Import RFPortDivUnsigned RFPortSignedLaunch.
Module RFJointUnsignedBit.

Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma source_sign port bitid signid:
 List.In(port,Fuint 64)MDUDividerCaptureFields.fields ->size(Store.acc port(ActualRegisterLane.lane_store view))=64 ->
 List.In(@Snode VarOrder.T bitid(@Eprim_unop VarOrder.T(Uextr 63 63)(@Eref VarOrder.T port)))MDUDividerCaptureBindings.statements ->
 List.In(@Snode VarOrder.T signid(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T bitid)(@Eref VarOrder.T 79601%num)))MDUDividerCaptureBindings.statements ->
 Store.acc 79601%num(ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc signid(ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Port Width Extract Member Signed.
 have PT:=MDUDividerCaptureFields.field_type view port(Fuint 64)Port.
 have ST:=MDUDividerCaptureFields.field_type view 79601%num(Fuint 1)ltac:(cbn[MDUDividerCaptureFields.fields List.In];tauto).
 have[BT BV]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view _ _ Extract)Logic.eq_refl.
 change(TE.vtyp bitid(ActualFlatEdgeView.view_types view)=Fuint 1)in BT.
 change(Store.acc bitid(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(extract 63 63(Store.acc port(ActualRegisterLane.lane_store view))))in BV.
 have ExtractMSB:=extract_msb(Store.acc port(ActualRegisterLane.lane_store view)). rewrite Width in ExtractMSB.
 have Bit:Store.acc bitid(ActualRegisterLane.lane_store view)=[::msb(Store.acc port(ActualRegisterLane.lane_store view))].
 { rewrite BV ExtractMSB. destruct(msb(Store.acc port(ActualRegisterLane.lane_store view)));reflexivity. }
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view _ _ Member)Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite BT ST !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Bit Signed in Value.
 destruct(msb(Store.acc port(ActualRegisterLane.lane_store view)));exact Value.
Qed.
End Actual.
End RFJointUnsignedBit.
Module RFJointUnsignedSign.
Import MDUDividerSignedQuotientReceipt.
Theorem source_quotient_sign {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 79601%num(ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 80090%num(ActualRegisterLane.lane_store view)=
 [::false].
Proof.
 move=>Signed.
 have AV:=RFJointUnsignedBit.source_sign view 79605%num 80100%num 80094%num ltac:(cbn[MDUDividerCaptureFields.fields List.In];tauto)
 (MDUDividerDividendAbsoluteValue.dividend_port_width view)
 ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto)ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto)Signed.
 have BV:=RFJointUnsignedBit.source_sign view 79603%num 80097%num 80093%num ltac:(cbn[MDUDividerCaptureFields.fields List.In];tauto)
 (MDUDividerAbsoluteValue.divisor_port_width view)
 ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto)ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto)Signed.
 have AT:=MDUDividerCaptureFields.target_type view 80094%num(Fuint 1)ltac:(cbn[MDUDividerCaptureFields.targets List.In];tauto).
 have[BitType _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view 80097%num(@Eprim_unop VarOrder.T(Uextr 63 63)(@Eref VarOrder.T 79603%num))ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 change(TE.vtyp 80097%num(ActualFlatEdgeView.view_types view)=Fuint 1)in BitType.
 have ST:=MDUDividerCaptureFields.field_type view 79601%num(Fuint 1)ltac:(cbn[MDUDividerCaptureFields.fields List.In];tauto).
 have[BT _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view 80093%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 80097%num)(@Eref VarOrder.T 79601%num))ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in BT. rewrite BitType ST in BT.
 have[DT _]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (MDUDividerCaptureFields.equation view 79767%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 79603%num)(@Econst VarOrder.T(Fuint 64)(zeros 64)))ltac:(cbn[MDUDividerCaptureBindings.statements List.In];tauto))Logic.eq_refl.
 have DV:=divisor_zero_bit view.
 have Front:ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)
 (frontier false false (Store.acc 79603%num(ActualRegisterLane.lane_store view)==zeros 64)).
 { constructor;first exact(conj AT AV). constructor;first exact(conj BT BV). constructor;first exact(conj DT DV). constructor. }
 have Equations:List.Forall(ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view))nodes.
 { apply List.Forall_forall. move=>st Member.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ MDUDividerZeroSign.tags Member.
   have Included:=(proj1(List.Forall_forall _ _)MDUDividerZeroSign.included)st Member.
   destruct st;try discriminate Tag. exact(MDUDividerCaptureFields.equation view _ _ Included). }
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)Front Equations(certificate _ _ _))).
Qed.
End RFJointUnsignedSign.
Module RFJointUnsignedOwner.
Import RFDivide RFDividerHistory.
Module D:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module A:=MDUDividerDividendAbsoluteValue.
Module B:=MDUDividerAbsoluteValue.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary.
(* Launch is an actual divider handshake. Each owner step since then must
   have held the request. No value of any saved register is a condition. *)
Definition launch x y s :=
 is_zero(Store.acc 79738%num s)=false /\
 (exists tag,List.In tag [::5;7;13;15] /\ Store.acc 76045%num s=from_nat 7 tag) /\
 Store.acc 79605%num s=x /\ Store.acc 79603%num s=y.

Definition saved x y s :=
 size x=64 /\ size y=64 /\
 Store.acc 79720%num s=[::false] /\ Store.acc 79718%num s=[::false] /\
 Store.acc 79716%num s=y /\ Store.acc 79714%num s=[::false]++x.
Section Edge.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation s:=(lane_store v).
Lemma signed :
 (exists tag,List.In tag [::5;7;13;15] /\ Store.acc 76045%num s=from_nat 7 tag) ->
 Store.acc 79601%num s=[::false].
Proof.
 move=> [tag [Member Op]].
 have T:=MDUDividerCaptureFields.field_type v 79601%num (Fuint 1)
    ltac:(cbn [MDUDividerCaptureFields.fields List.In];tauto).
 rewrite (lane_reference_connection v 79601%num 79600%num 1
   ltac:(apply MDUDividerPortBindings.pending;cbn[MDUDividerPortBindings.statements List.In];tauto) T).
 have Tags:List.In tag DUTDivideControl.tags by destruct Member as [<-|[<-|[<-|[<-|[]]]]];cbn [DUTDivideControl.tags List.In];tauto.
 have Sel:List.In (79600%num,false) (DUTDivideControl.fields tag)
   by destruct Member as [<-|[<-|[<-|[<-|[]]]]];do 3 right;left.
 by rewrite (DUTDivideControl.control_value v tag _ _ Tags Op Sel).
Qed.
Lemma capture x y : launch x y s -> saved x y (lane_store w).
Proof.
 move=> [Fire [Tag [<- <-]]].
 have Sign:=signed Tag.
 have X:=A.dividend_port_width v. have Y:=B.divisor_port_width v.
 have SA:=RFJointUnsignedBit.source_sign v 79605%num 80100%num 80094%num
   ltac:(cbn [MDUDividerCaptureFields.fields List.In];tauto) X
   ltac:(cbn [MDUDividerCaptureBindings.statements List.In];tauto)
   ltac:(cbn [MDUDividerCaptureBindings.statements List.In];tauto) Sign.
 have SB:=RFJointUnsignedBit.source_sign v 79603%num 80097%num 80093%num
   ltac:(cbn [MDUDividerCaptureFields.fields List.In];tauto) Y
   ltac:(cbn [MDUDividerCaptureBindings.statements List.In];tauto)
   ltac:(cbn [MDUDividerCaptureBindings.statements List.In];tauto) Sign.
 have Q:=RFJointUnsignedSign.source_quotient_sign v Sign.
 have AV:Store.acc 80088%num s=(Store.acc 79605%num s).
 { by rewrite (A.absolute_value v) SA. }
 have BV:Store.acc 80089%num s=(Store.acc 79603%num s).
 { by rewrite (B.absolute_value v) SB. }
 have [R [Cq [Div Num]]]:=MDUDividerCaptureFields.current_fields _ _ _ _ _ _ _ _ v w.
 rewrite Fire in R,Cq,Div,Num.
 split;first exact X. split;first exact Y.
 split;first by rewrite R SA (D.fit_at_width 1 [::_] Logic.eq_refl).
 split;first by rewrite Cq Q (D.fit_at_width 1 [::_] Logic.eq_refl).
 split;first by rewrite Div (D.fit_at_width 64 _ (B.absolute_width v)) BV.
 by rewrite Num (D.fit_at_width 65 _ (A.twice_width v)) (A.twice_value v) AV.
Qed.
Lemma hold x y : saved x y s -> is_zero(Store.acc 79738%num s)=true -> saved x y (lane_store w).
Proof.
 move=> [X [Y [R [Q [Bv Av]]]]] Quiet.
 have [R1 [Q1 [B1 A1]]]:=MDUDividerCaptureFields.current_fields _ _ _ _ _ _ _ _ v w.
 rewrite Quiet in R1,Q1,B1,A1.
 split;first exact X. split;first exact Y.
 split;first by rewrite R1 R (D.fit_at_width 1 [::_] Logic.eq_refl).
 split;first by rewrite Q1 Q (D.fit_at_width 1 [::_] Logic.eq_refl).
 split;first by rewrite B1 Bv;apply D.fit_at_width.
 by rewrite A1 Av;apply D.fit_at_width;rewrite size_cat X.
Qed.
End Edge.
Section Trace.
Variables x y:bits.
Inductive owner:Store.t->seq Store.t->Prop :=
 | born before after past : launch x y before -> owner after (before::past)
 | retained before after past : owner before past -> is_zero(Store.acc 79738%num before)=true ->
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
Definition a:=to_Zpos(x).
Definition b:=to_Zpos(y).
Variable start:Z.
Definition setup s :=
 controls false s /\ size(Store.acc 79712%num s)=6 /\ counter s=start /\
 (0<=start<=63)%Z /\
 (if Z.eqb b 0 then start=0%Z else (0<=(2*a*2^start)/M.radix<2*b)%Z).
(* The schedule tracks the actual shift and iterative controls and the
   initial skip bound. Only the launch edge supplies the two operands. *)
Inductive schedule:Z->Store.t->seq Store.t->Prop :=
 | shift before after past : owner before past -> setup before -> schedule start after (before::past)
 | iterate n before after past : schedule n before past -> controls true before ->
   (n<64)%Z -> schedule (n+1)%Z after (before::past).
Lemma magnitude word : size word=64 -> (0<=to_Zpos(word)<M.radix)%Z.
Proof.
 move=> W. split;first apply to_Zpos_ge0.
 have Bound:=to_Zpos_bounded (word). rewrite W in Bound. exact Bound.
Qed.
Lemma setup_value s : saved x y s -> setup s -> initial_operand a b start s.
Proof.
 move=> [X [Y [_ [_ [_ Areg]]]]] [Ctl [W [Count [Range Bound]]]].
 unfold initial_operand. rewrite Areg. split;first exact Ctl.
 split;first by rewrite size_cat X. split;first exact W.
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
 - apply Z.eqb_eq in E. unfold b in E. have W:=to_Zpos0 E. by rewrite Y in W.
 - split;first by assumption. split;first reflexivity.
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
Theorem finish choices initial xs states s past :
 logged choices initial xs states (s::past) -> schedule 64%Z s past ->
 Store.acc 79718%num s=[::false] /\ Store.acc 79720%num s=[::false] /\
 timed a b start 64%Z s past.
Proof.
 move=> Log Steps. have [Own Time]:=transport _ _ _ _ _ Steps _ _ Log.
 have [_ [_ [R [Q _]]]]:=owner_saved _ _ _ _ Own _ _ Log.
 exact (conj Q (conj R Time)).
Qed.
End Trace.
Print Assumptions capture.
Print Assumptions finish.
End RFJointUnsignedOwner.
