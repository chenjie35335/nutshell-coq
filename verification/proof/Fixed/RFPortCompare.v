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
From NutFixed Require Import DUTAdd64Actual RFPortAdd RFPortSub RFPortShiftRef RFPortShiftDUT RFPortShift RFPortPaired RFPortJoint.
From NutProof Require ALUComparisonMath ALUXorSignMath ALUExtendedSubtractionMath.
Import RFSub RFAdd.
Module ReferenceComparisonArithmetic.


Definition unsigned_statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_43211;lo_module_0_stmt_43212;lo_module_0_stmt_43213;lo_module_0_stmt_43214;lo_module_0_stmt_43216].
Definition signed_statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_43094;lo_module_0_stmt_43095;lo_module_0_stmt_43096;lo_module_0_stmt_43097;lo_module_0_stmt_43098;lo_module_0_stmt_43099;lo_module_0_stmt_43101].
Lemma unsigned_actual:map(fun n=>nth(@Sskip VarOrder.T)lo_module_0_stmts n)[::43211;43212;43213;43214;43216]=unsigned_statements.
Proof. vm_compute. reflexivity. Qed.
Lemma signed_actual:map(fun n=>nth(@Sskip VarOrder.T)lo_module_0_stmts n)[::43094;43095;43096;43097;43098;43099;43101]=signed_statements.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env Store.acc.
Lemma uint_alias choices phase path te store sink input:
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink(@Eref VarOrder.T input) ->
 TE.vtyp input te=Fuint 64 ->
 TE.vtyp sink te=Fuint 64 /\Store.acc sink store=low 64(Store.acc input store).
Proof.
 move=>Equation Typ. have[T Value]:=dut_add64_node_legacy_value choices phase path te store _ _ Equation(Logic.eq_refl true).
 change(TE.vtyp sink te=TE.vtyp input te)in T. rewrite Typ in T.
 change(Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(TE.vtyp input te)(Store.acc input store))in Value.
 rewrite Typ dut_fit_uint_low in Value. split;assumption.
Qed.
Lemma sint_cast choices phase path te store sink input:
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink(@Ecast VarOrder.T AsSInt(@Eref VarOrder.T input)) ->
 TE.vtyp input te=Fuint 64 ->size(Store.acc input store)=64 ->
 TE.vtyp sink te=Fsint 64 /\Store.acc sink store=Store.acc input store.
Proof.
 move=>Equation Typ Width. have[T Value]:=dut_add64_node_legacy_value choices phase path te store _ _ Equation(Logic.eq_refl true).
 rewrite -T in Value. cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]in T. rewrite Typ in T.
 change(TE.vtyp sink te=Fsint 64)in T. rewrite T in Value.
 change(Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc input store))in Value.
 have Fit:firrtl.LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc input store)=Store.acc input store.
 { rewrite /firrtl.LoCircuit.LoCircuit.fit /= Width subnn sext0. apply take_oversize. by rewrite Width. }
 rewrite Fit in Value. split;assumption.
Qed.
Lemma bool_mux choices phase path te store sink cond bit:
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Emux VarOrder.T(@Eref VarOrder.T cond)(@Econst VarOrder.T(Fuint 1)[::true])(@Econst VarOrder.T(Fuint 1)[::false])) ->
 Store.acc cond store=[::bit] ->TE.vtyp sink te=Fuint 1 /\Store.acc sink store=[::bit].
Proof.
 move=>Equation Bit. have[T Value]:=dut_add64_node_legacy_value choices phase path te store _ _ Equation(Logic.eq_refl true).
 rewrite -T in Value. cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]in T. change(TE.vtyp sink te=Fuint 1)in T. rewrite T in Value.
 change(Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(if ~~is_zero(Store.acc cond store)then[::true]else[::false]))in Value.
 rewrite Bit in Value. split;first exact T. rewrite Value. by case bit.
Qed.
Lemma pad_bool choices phase path te store sink input bit:
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink(@Eprim_unop VarOrder.T(Upad 64)(@Eref VarOrder.T input)) ->
 TE.vtyp input te=Fuint 1 ->Store.acc input store=[::bit] ->Store.acc sink store=zext 63[::bit].
Proof.
 move=>Equation Typ Bit. have[T Value]:=dut_add64_node_legacy_value choices phase path te store _ _ Equation(Logic.eq_refl true).
 rewrite -T in Value. cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]in T. rewrite Typ in T.
 change(TE.vtyp sink te=Fuint 64)in T. rewrite T in Value.
 change(Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op(Upad 64)(TE.vtyp input te)(Store.acc input store)))in Value.
 rewrite Typ Bit in Value. rewrite Value. by case bit.
Qed.
Theorem unsigned_result choices phase path te store:
 List.Forall(dut_add64_node_equation choices phase path te store)unsigned_statements ->
 TE.vtyp 30773%num te=Fuint 64 ->TE.vtyp 50550%num te=Fuint 64 ->
 Store.acc 60607%num store=zext 63[::(to_Zpos(low 64(Store.acc 30773%num store)) <?to_Zpos(low 64(Store.acc 50550%num store)))%Z].
Proof.
 move=>Equations LeftType RightType.
 inversion Equations as[|a0 b0 H0 Tail0];subst a0 b0.
 inversion Tail0 as[|a1 b1 H1 Tail1];subst a1 b1.
 inversion Tail1 as[|a2 b2 H2 Tail2];subst a2 b2.
 inversion Tail2 as[|a3 b3 H3 Tail3];subst a3 b3.
 inversion Tail3 as[|a4 b4 H4 Tail4];subst a4 b4.
 have[LTyp Left]:=uint_alias choices phase path te store 60610%num 30773%num H0 LeftType.
 have[RTyp Right]:=uint_alias choices phase path te store 60609%num 50550%num H1 RightType.
 cbn[dut_add64_node_equation lo_module_0_stmt_43213]in H2.
 have[T Value]:=dut_add64_node_legacy_value choices phase path te store _ _ H2(Logic.eq_refl true).
 change(Store.acc 60608%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op(Bcomp Blt)(TE.vtyp 60610%num te)(TE.vtyp 60609%num te)(Store.acc 60610%num store)(Store.acc 60609%num store)))in Value.
 rewrite LTyp RTyp in Value.
 have LSize:size(Store.acc 60610%num store)=64 by rewrite Left size_low.
 have RSize:size(Store.acc 60609%num store)=64 by rewrite Right size_low.
 change(Store.acc 60608%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.binop_bcmp Blt(Store.acc 60610%num store)(Store.acc 60609%num store)))in Value.
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.binop_bcmp]in Value. rewrite LSize RSize maxnn subnn !zext0 in Value.
 change(Store.acc 60608%num store=[::ltB(Store.acc 60610%num store)(Store.acc 60609%num store)])in Value.
 rewrite Left Right to_Zpos_ltB_eqn in Value.
 have[BoolType Bool]:=bool_mux choices phase path te store 60606%num 60608%num _(H3)Value.
 exact(pad_bool choices phase path te store 60607%num 60606%num _ H4 BoolType Bool).
Qed.
Theorem signed_result choices phase path te store:
 List.Forall(dut_add64_node_equation choices phase path te store)signed_statements ->
 TE.vtyp 30773%num te=Fuint 64 ->TE.vtyp 50550%num te=Fuint 64 ->
 Store.acc 60725%num store=zext 63[::(to_Z(low 64(Store.acc 30773%num store)) <?to_Z(low 64(Store.acc 50550%num store)))%Z].
Proof.
 move=>Equations LeftType RightType.
 inversion Equations as[|a0 b0 H0 Tail0];subst a0 b0.
 inversion Tail0 as[|a1 b1 H1 Tail1];subst a1 b1.
 inversion Tail1 as[|a2 b2 H2 Tail2];subst a2 b2.
 inversion Tail2 as[|a3 b3 H3 Tail3];subst a3 b3.
 inversion Tail3 as[|a4 b4 H4 Tail4];subst a4 b4.
 inversion Tail4 as[|a5 b5 H5 Tail5];subst a5 b5.
 inversion Tail5 as[|a6 b6 H6 Tail6];subst a6 b6.
 have[LTyp Left]:=uint_alias choices phase path te store 60730%num 30773%num H0 LeftType.
 have LSize:size(Store.acc 60730%num store)=64 by rewrite Left size_low.
 have[LCast LC]:=sint_cast choices phase path te store 60728%num 60730%num H1 LTyp LSize.
 have[RTyp Right]:=uint_alias choices phase path te store 60729%num 50550%num H2 RightType.
 have RSize:size(Store.acc 60729%num store)=64 by rewrite Right size_low.
 have[RCast RC]:=sint_cast choices phase path te store 60727%num 60729%num H3 RTyp RSize.
 cbn[dut_add64_node_equation lo_module_0_stmt_43098]in H4.
 have[T Value]:=dut_add64_node_legacy_value choices phase path te store _ _ H4(Logic.eq_refl true).
 change(Store.acc 60726%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op(Bcomp Blt)(TE.vtyp 60728%num te)(TE.vtyp 60727%num te)(Store.acc 60728%num store)(Store.acc 60727%num store)))in Value.
 rewrite LCast RCast LC RC in Value.
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op]in Value. rewrite !sext0 in Value.
 change(Store.acc 60726%num store=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.binop_sbcmp Blt(Store.acc 60730%num store)(Store.acc 60729%num store)))in Value.
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.binop_sbcmp]in Value. rewrite LSize RSize maxnn subnn !sext0 in Value.
 change(Store.acc 60726%num store=[::sltB(Store.acc 60730%num store)(Store.acc 60729%num store)])in Value.
 have Equal:size(Store.acc 60730%num store)=size(Store.acc 60729%num store)by rewrite LSize RSize.
 rewrite(to_Z_sltB_eqn Equal)Left Right in Value.
 have[BoolType Bool]:=bool_mux choices phase path te store 60724%num 60726%num _ H5 Value.
 exact(pad_bool choices phase path te store 60725%num 60724%num _ H6 BoolType Bool).
Qed.
End ReferenceComparisonArithmetic.
Module ReferenceComparisonActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_43211;lo_module_0_stmt_43212;lo_module_0_stmt_43213;lo_module_0_stmt_43214;lo_module_0_stmt_43216;lo_module_0_stmt_43094;lo_module_0_stmt_43095;lo_module_0_stmt_43096;lo_module_0_stmt_43097;lo_module_0_stmt_43098;lo_module_0_stmt_43099;lo_module_0_stmt_43101].
Definition positions : seq nat := [::43211;43212;43213;43214;43216;43094;43095;43096;43097;43098;43099;43101].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all DUTALUBitwise64Bindings.x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.

Lemma source_nodes : all RFMultiply.is_node statements=true.
Proof. vm_compute. reflexivity. Qed.
End ReferenceComparisonActualBindings.
Module ReferenceComparisonActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceComparisonActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceComparisonActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceComparisonActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceComparisonActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceComparisonActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceComparisonActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.
Theorem unsigned_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 60607%num(ActualRegisterLane.lane_store view)=zext 63[::(to_Zpos(low 64(Store.acc 30773%num(ActualRegisterLane.lane_store view))) <? to_Zpos(low 64(Store.acc 50550%num(ActualRegisterLane.lane_store view))))%Z].
Proof.
 apply (ReferenceComparisonArithmetic.unsigned_result choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)).
 - constructor;first exact(equation view 0 lo_module_0_stmt_43211 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 1 lo_module_0_stmt_43212 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 2 lo_module_0_stmt_43213 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 3 lo_module_0_stmt_43214 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 4 lo_module_0_stmt_43216 Logic.eq_refl Logic.eq_refl).
   constructor.
 - exact(RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto)).
 - exact(RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto)).
Qed.
Theorem signed_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 60725%num(ActualRegisterLane.lane_store view)=zext 63[::(to_Z(low 64(Store.acc 30773%num(ActualRegisterLane.lane_store view))) <? to_Z(low 64(Store.acc 50550%num(ActualRegisterLane.lane_store view))))%Z].
Proof.
 apply (ReferenceComparisonArithmetic.signed_result choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)).
 - constructor;first exact(equation view 5 lo_module_0_stmt_43094 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 6 lo_module_0_stmt_43095 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 7 lo_module_0_stmt_43096 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 8 lo_module_0_stmt_43097 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 9 lo_module_0_stmt_43098 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 10 lo_module_0_stmt_43099 Logic.eq_refl Logic.eq_refl).
   constructor;first exact(equation view 11 lo_module_0_stmt_43101 Logic.eq_refl Logic.eq_refl).
   constructor.
 - exact(RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto)).
 - exact(RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto)).
Qed.
End ReferenceComparisonActualArithmetic.
Module ReferenceImmediateComparisonActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_27387;lo_module_0_stmt_41979;lo_module_0_stmt_41980;lo_module_0_stmt_41981;lo_module_0_stmt_41983;lo_module_0_stmt_41867;lo_module_0_stmt_41868;lo_module_0_stmt_41869;lo_module_0_stmt_41870;lo_module_0_stmt_41871;lo_module_0_stmt_41873].
Definition positions : seq nat := [::27387;41979;41980;41981;41983;41867;41868;41869;41870;41871;41873].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all DUTALUBitwise64Bindings.x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.

Lemma source_nodes : all RFMultiply.is_node statements=true.
Proof. vm_compute. reflexivity. Qed.
End ReferenceImmediateComparisonActualBindings.
Module ReferenceImmediateComparisonActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceImmediateComparisonActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceImmediateComparisonActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceImmediateComparisonActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceImmediateComparisonActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceImmediateComparisonActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceImmediateComparisonActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.

Lemma source_type:check_type_targets [::74839%num] (Fuint 64) inferred.
Proof. vm_compute. reflexivity. Qed.
Lemma immediate_type_width {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 TE.vtyp 52564%num(ActualFlatEdgeView.view_types view)=Fuint 64 /\size(Store.acc 52564%num(ActualRegisterLane.lane_store view))=64.
Proof.
 have E:=equation view 0 lo_module_0_stmt_27387 Logic.eq_refl Logic.eq_refl.
 have SourceType:=inherited_types (RFStorage.snapshot view) _ _ source_type 74839%num ltac:(by left).
 have[Typ Value]:=ReferenceComparisonArithmetic.uint_alias choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)52564%num 74839%num E SourceType.
 split;first exact Typ. by rewrite Value size_low.
Qed.
Theorem unsigned_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 61871%num(ActualRegisterLane.lane_store view)=zext 63[::(to_Zpos(low 64(Store.acc 30773%num(ActualRegisterLane.lane_store view))) <? to_Zpos(Store.acc 52564%num(ActualRegisterLane.lane_store view)))%Z].
Proof.
 have LeftType:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[RightType RightSize]:=immediate_type_width view.
 have H0:=equation view 1 lo_module_0_stmt_41979 Logic.eq_refl Logic.eq_refl.
 have H1:=equation view 2 lo_module_0_stmt_41980 Logic.eq_refl Logic.eq_refl.
 have H2:=equation view 3 lo_module_0_stmt_41981 Logic.eq_refl Logic.eq_refl.
 have H3:=equation view 4 lo_module_0_stmt_41983 Logic.eq_refl Logic.eq_refl.
 have[LTyp Left]:=ReferenceComparisonArithmetic.uint_alias choices phase [::] (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view) 61873%num 30773%num H0 LeftType.
 have RTyp:=RightType.
 cbn[dut_add64_node_equation lo_module_0_stmt_41980]in H1.
 have[T Value]:=dut_add64_node_legacy_value choices phase [::] (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view) _ _ H1(Logic.eq_refl true).
 change(Store.acc 61872%num (ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.ebinop_op(Bcomp Blt)(TE.vtyp 61873%num (ActualFlatEdgeView.view_types view))(TE.vtyp 52564%num (ActualFlatEdgeView.view_types view))(Store.acc 61873%num (ActualRegisterLane.lane_store view))(Store.acc 52564%num (ActualRegisterLane.lane_store view))))in Value.
 rewrite LTyp RTyp in Value.
 have LSize:size(Store.acc 61873%num (ActualRegisterLane.lane_store view))=64 by rewrite Left size_low.
 have RSize:=RightSize.
 change(Store.acc 61872%num (ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Blt(Store.acc 61873%num (ActualRegisterLane.lane_store view))(Store.acc 52564%num (ActualRegisterLane.lane_store view))))in Value.
 cbn[LoFirrtl.binop_bcmp]in Value. rewrite LSize RSize maxnn subnn !zext0 in Value.
 change(Store.acc 61872%num (ActualRegisterLane.lane_store view)=[::ltB(Store.acc 61873%num (ActualRegisterLane.lane_store view))(Store.acc 52564%num (ActualRegisterLane.lane_store view))])in Value.
 rewrite Left to_Zpos_ltB_eqn in Value.
 have[BoolType Bool]:=ReferenceComparisonArithmetic.bool_mux choices phase [::] (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view) 61870%num 61872%num _(H2)Value.
 exact(ReferenceComparisonArithmetic.pad_bool choices phase [::] (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view) 61871%num 61870%num _ H3 BoolType Bool).
Qed.
Theorem signed_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 61984%num(ActualRegisterLane.lane_store view)=zext 63[::(to_Z(low 64(Store.acc 30773%num(ActualRegisterLane.lane_store view))) <? to_Z(Store.acc 52564%num(ActualRegisterLane.lane_store view)))%Z].
Proof.
 have LeftType:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[RightType RightSize]:=immediate_type_width view.
 have H0:=equation view 5 lo_module_0_stmt_41867 Logic.eq_refl Logic.eq_refl.
 have H1:=equation view 6 lo_module_0_stmt_41868 Logic.eq_refl Logic.eq_refl.
 have H2:=equation view 7 lo_module_0_stmt_41869 Logic.eq_refl Logic.eq_refl.
 have H3:=equation view 8 lo_module_0_stmt_41870 Logic.eq_refl Logic.eq_refl.
 have H4:=equation view 9 lo_module_0_stmt_41871 Logic.eq_refl Logic.eq_refl.
 have H5:=equation view 10 lo_module_0_stmt_41873 Logic.eq_refl Logic.eq_refl.
 have[LTyp Left]:=ReferenceComparisonArithmetic.uint_alias choices phase [::] (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view) 61988%num 30773%num H0 LeftType.
 have LSize:size(Store.acc 61988%num (ActualRegisterLane.lane_store view))=64 by rewrite Left size_low.
 have[LCast LC]:=ReferenceComparisonArithmetic.sint_cast choices phase [::] (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view) 61987%num 61988%num H1 LTyp LSize.
 have RTyp:=RightType.
 have RSize:=RightSize.
 have[RCast RC]:=ReferenceComparisonArithmetic.sint_cast choices phase [::] (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view) 61986%num 52564%num H2 RTyp RSize.
 cbn[dut_add64_node_equation lo_module_0_stmt_41870]in H3.
 have[T Value]:=dut_add64_node_legacy_value choices phase [::] (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view) _ _ H3(Logic.eq_refl true).
 change(Store.acc 61985%num (ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.ebinop_op(Bcomp Blt)(TE.vtyp 61987%num (ActualFlatEdgeView.view_types view))(TE.vtyp 61986%num (ActualFlatEdgeView.view_types view))(Store.acc 61987%num (ActualRegisterLane.lane_store view))(Store.acc 61986%num (ActualRegisterLane.lane_store view))))in Value.
 rewrite LCast RCast LC RC in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite !sext0 in Value.
 change(Store.acc 61985%num (ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_sbcmp Blt(Store.acc 61988%num (ActualRegisterLane.lane_store view))(Store.acc 52564%num (ActualRegisterLane.lane_store view))))in Value.
 cbn[LoFirrtl.binop_sbcmp]in Value. rewrite LSize RSize maxnn subnn !sext0 in Value.
 change(Store.acc 61985%num (ActualRegisterLane.lane_store view)=[::sltB(Store.acc 61988%num (ActualRegisterLane.lane_store view))(Store.acc 52564%num (ActualRegisterLane.lane_store view))])in Value.
 have Equal:size(Store.acc 61988%num (ActualRegisterLane.lane_store view))=size(Store.acc 52564%num (ActualRegisterLane.lane_store view))by rewrite LSize RSize.
 rewrite(to_Z_sltB_eqn Equal)Left in Value.
 have[BoolType Bool]:=ReferenceComparisonArithmetic.bool_mux choices phase [::] (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view) 61983%num 61985%num _ H4 Value.
 exact(ReferenceComparisonArithmetic.pad_bool choices phase [::] (ActualFlatEdgeView.view_types view) (ActualRegisterLane.lane_store view) 61984%num 61983%num _ H5 BoolType Bool).
Qed.
End ReferenceImmediateComparisonActualArithmetic.
Module DUTAdd64SelectionTypes.
Definition add64_required_types te : Prop :=
TE.vtyp (81054%num) te = Fuint 64 /\
TE.vtyp (81052%num) te = Fuint 64 /\
TE.vtyp (81049%num) te = Fuint 64 /\
TE.vtyp (81025%num) te = Fuint 64 /\
TE.vtyp (81044%num) te = Fuint 64 /\
TE.vtyp (81041%num) te = Fuint 64 /\
TE.vtyp (81038%num) te = Fuint 64 /\
TE.vtyp (81034%num) te = Fuint 64 /\
TE.vtyp (81027%num) te = Fuint 64 /\
TE.vtyp (80957%num) te = Fuint 64 /\
TE.vtyp (81006%num) te = Fuint 65 /\
TE.vtyp (81051%num) te = Fuint 65 /\
TE.vtyp (81048%num) te = Fuint 65 /\
TE.vtyp (81046%num) te = Fuint 65 /\
TE.vtyp (81043%num) te = Fuint 65 /\
TE.vtyp (81040%num) te = Fuint 65 /\
TE.vtyp (81037%num) te = Fuint 65 /\
TE.vtyp (81033%num) te = Fuint 65 /\
TE.vtyp (81026%num) te = Fuint 65 /\
TE.vtyp (80956%num) te = Fuint 65 /\
TE.vtyp (81036%num) te = Fuint 4.
End DUTAdd64SelectionTypes.
Module DUTSubtractAdder.


Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env Store.acc.
(* Any subtraction-mode ALU function is covered. No operand value is excluded. *)
Theorem actual_subtract_adder_contract choices phase path te s left right function :
  dut_add64_driver_equations choices phase path te s ->
  TE.vtyp (76115%num) te = Fuint 7 ->
  TE.vtyp (76117%num) te = Fuint 64 ->
  TE.vtyp (76116%num) te = Fuint 64 ->
  Store.acc (76115%num) s = function ->
  extract 6 6 function = [::false] ->
  Store.acc (76117%num) s = left -> Store.acc (76116%num) s = right ->
  size left = 64%nat -> size right = 64%nat ->
  Store.acc (81078%num) s = [::true] /\
  Store.acc (81006%num) s = dut_sub64_result65 left right /\
  to_Zpos (low 64 (Store.acc (81006%num) s)) =
    ((to_Zpos left - to_Zpos right) mod 2 ^ 64)%Z.
Proof.
  move=> Equations FuncType LeftType RightType Selected BitClear LeftValue RightValue LeftSize RightSize.
  inversion Equations as [|head0 rest0 H0 Tail0]; subst head0 rest0.
  inversion Tail0 as [|head1 rest1 H1 Tail1]; subst head1 rest1.
  inversion Tail1 as [|head2 rest2 H2 Tail2]; subst head2 rest2.
  inversion Tail2 as [|head3 rest3 H3 Tail3]; subst head3 rest3.
  inversion Tail3 as [|head4 rest4 H4 Tail4]; subst head4 rest4.
  inversion Tail4 as [|head5 rest5 H5 Tail5]; subst head5 rest5.
  inversion Tail5 as [|head6 rest6 H6 Tail6]; subst head6 rest6.
  inversion Tail6 as [|head7 rest7 H7 Tail7]; subst head7 rest7.
  cbn [dut_add64_node_equation lo_module_0_stmt_17452] in H0.
  cbn [dut_add64_node_equation lo_module_0_stmt_17453] in H1.
  cbn [dut_add64_node_equation lo_module_0_stmt_17454] in H2.
  cbn [dut_add64_node_equation lo_module_0_stmt_17455] in H3.
  cbn [dut_add64_node_equation lo_module_0_stmt_17456] in H4.
  cbn [dut_add64_node_equation lo_module_0_stmt_17457] in H5.
  cbn [dut_add64_node_equation lo_module_0_stmt_17458] in H6.
  cbn [dut_add64_node_equation lo_module_0_stmt_17459] in H7.
  have [T0 V0] := dut_add64_node_legacy_value choices phase path te s _ _ H0 (Logic.eq_refl true).
  have [T1 V1] := dut_add64_node_legacy_value choices phase path te s _ _ H1 (Logic.eq_refl true).
  have [T2 V2] := dut_add64_node_legacy_value choices phase path te s _ _ H2 (Logic.eq_refl true).
  have [T3 V3] := dut_add64_node_legacy_value choices phase path te s _ _ H3 (Logic.eq_refl true).
  have [T4 V4] := dut_add64_node_legacy_value choices phase path te s _ _ H4 (Logic.eq_refl true).
  have [T5 V5] := dut_add64_node_legacy_value choices phase path te s _ _ H5 (Logic.eq_refl true).
  have [T6 V6] := dut_add64_node_legacy_value choices phase path te s _ _ H6 (Logic.eq_refl true).
  have [T7 V7] := dut_add64_node_legacy_value choices phase path te s _ _ H7 (Logic.eq_refl true).
  change (TE.vtyp (81083%num) te = Fuint 1) in T0.
  change (Store.acc (81083%num) s = firrtl.LoCircuit.LoCircuit.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 6 6) (TE.vtyp (76115%num) te) (Store.acc (76115%num) s))) in V0.
  rewrite FuncType Selected in V0.
  change(Store.acc (81083%num) s = firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 6 6 function))in V0.
  rewrite BitClear in V0.
  change (Store.acc (81083%num) s = [::false]) in V0.
  change (TE.vtyp (81078%num) te = Fuint 1) in T1.
  change (Store.acc (81078%num) s = firrtl.LoCircuit.LoCircuit.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op (Bcomp Beq) (TE.vtyp (81083%num) te) (Fuint 1)
      (Store.acc (81083%num) s) [::false])) in V1.
  rewrite T0 V0 in V1.
  change (Store.acc (81078%num) s = [::true]) in V1.
  change (TE.vtyp (81082%num) te = Fuint 1) in T2.
  change (Store.acc (81082%num) s = firrtl.LoCircuit.LoCircuit.fit (Fuint 1)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 0 0) (TE.vtyp (81078%num) te) (Store.acc (81078%num) s))) in V2.
  rewrite T1 V1 in V2.
  change (Store.acc (81082%num) s = [::true]) in V2.
  change (TE.vtyp (81081%num) te = Fuint 64) in T3.
  change (Store.acc (81081%num) s = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
    (if ~~ is_zero (Store.acc (81082%num) s) then ones 64 else zeros 64)) in V3.
  rewrite V2 in V3.
  change (Store.acc (81081%num) s = ones 64) in V3.
  change (TE.vtyp (81080%num) te = firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr
    (@Eprim_binop VarOrder.T Bxor (@Eref VarOrder.T (76116%num))
      (@Eref VarOrder.T (81081%num))) te) in T4.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T4. rewrite RightType T3 in T4.
  change (TE.vtyp (81080%num) te = Fuint 64) in T4.
  change (Store.acc (81080%num) s = firrtl.LoCircuit.LoCircuit.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Bxor
      (@Eref VarOrder.T (76116%num)) (@Eref VarOrder.T (81081%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bxor (TE.vtyp (76116%num) te) (TE.vtyp (81081%num) te)
      (Store.acc (76116%num) s) (Store.acc (81081%num) s))) in V4.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V4. rewrite RightType T3 RightValue V3 in V4.
  change (Store.acc (81080%num) s = firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
    (xorB (zext 0 right) (zext 0 (ones 64)))) in V4.
  rewrite !zext0 in V4.
  have XorOne : xorB right (ones 64) = invB right.
  { by rewrite -RightSize xorBC xor1B. }
  have InvertedSize:size(invB right)=64%nat by rewrite size_invB RightSize.
  rewrite XorOne (dut_fit_at_width _ _ InvertedSize) in V4.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T5. rewrite LeftType T4 in T5.
  change (TE.vtyp (81079%num) te = Fuint 65) in T5.
  change (Store.acc (81079%num) s = firrtl.LoCircuit.LoCircuit.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Badd
      (@Eref VarOrder.T (76117%num)) (@Eref VarOrder.T (81080%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Badd (TE.vtyp (76117%num) te) (TE.vtyp (81080%num) te)
      (Store.acc (76117%num) s) (Store.acc (81080%num) s))) in V5.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V5. rewrite LeftType T4 LeftValue V4 in V5.
  change (Store.acc (81079%num) s = firrtl.LoCircuit.LoCircuit.fit (Fuint 65) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left (invB right))) in V5.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T6. rewrite T5 T1 in T6.
  change (TE.vtyp (81077%num) te = Fuint 66) in T6.
  change (Store.acc (81077%num) s = firrtl.LoCircuit.LoCircuit.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_binop VarOrder.T Badd
      (@Eref VarOrder.T (81079%num)) (@Eref VarOrder.T (81078%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Badd (TE.vtyp (81079%num) te) (TE.vtyp (81078%num) te)
      (Store.acc (81079%num) s) (Store.acc (81078%num) s))) in V6.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V6. rewrite T5 T1 V5 V1 in V6.
  change (Store.acc (81077%num) s = firrtl.LoCircuit.LoCircuit.fit (Fuint 66)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext (firrtl.LoCircuit.LoCircuit.fit (Fuint 65) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.addB_ext left (invB right))) [::true])) in V6.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in T7. rewrite T6 in T7.
  change (TE.vtyp (81006%num) te = Fuint 65) in T7.
  change (Store.acc (81006%num) s = firrtl.LoCircuit.LoCircuit.fit
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (81077%num))) te)
    (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Utail 1) (TE.vtyp (81077%num) te) (Store.acc (81077%num) s))) in V7.
  cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in V7. rewrite T6 V6 in V7.
  change (Store.acc (81006%num) s = dut_sub64_extended_path left right) in V7.
  rewrite (dut_sub64_extended_path_correct _ _ LeftSize RightSize) in V7.
  split; [exact V1|]. split; [exact V7|].
  rewrite V7. exact (dut_sub64_modular_value left right RightSize).
Qed.

Theorem actual_comparison_bits choices phase path te s left right function:
 dut_add64_driver_equations choices phase path te s ->
 TE.vtyp 76115%num te=Fuint 7 ->TE.vtyp 76117%num te=Fuint 64 ->TE.vtyp 76116%num te=Fuint 64 ->
 Store.acc 76115%num s=function ->extract 6 6 function=[::false] ->
 Store.acc 76117%num s=left ->Store.acc 76116%num s=right ->size left=64 ->size right=64 ->
 (~~nth false(Store.acc 81006%num s)64=(to_Zpos left <?to_Zpos right)%Z) /\
 (xorb(xorb(msb left)(msb right))(~~nth false(Store.acc 81006%num s)64)=(to_Z left <?to_Z right)%Z).
Proof.
 move=>Equations FuncType LeftType RightType Function BitClear LeftValue RightValue LeftSize RightSize.
 have[Flip[Adder Mod]]:=actual_subtract_adder_contract choices phase path te s left right function Equations FuncType LeftType RightType Function BitClear LeftValue RightValue LeftSize RightSize.
 have Equal:size left=size right by rewrite LeftSize RightSize.
 have Core:Store.acc 81006%num s=ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.extended_subtract left right.
 { rewrite Adder /dut_sub64_result65 /ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.extended_subtract LeftSize. reflexivity. }
 rewrite Core -LeftSize. split.
 - exact(ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.unsigned_compare left right Equal).
 - exact(ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.signed_compare left right Equal).
Qed.
End DUTSubtractAdder.
Module DUTComparisonCore.



Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_17460;lo_module_0_stmt_17461;lo_module_0_stmt_17462;lo_module_0_stmt_17463;lo_module_0_stmt_17464].
Definition positions:seq nat:=[::17460;17461;17462;17463;17464].
Lemma actual_ast_slice:map(fun n=>nth(@Sskip VarOrder.T)lo_module_0_stmts n)positions=statements.
Proof. vm_compute. reflexivity. Qed.
Definition equations choices phase path te store:=List.Forall(dut_add64_node_equation choices phase path te store)statements.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env Store.acc.
Theorem comparison_core choices phase path te s left right function:
 dut_add64_driver_equations choices phase path te s ->equations choices phase path te s ->
 TE.vtyp 76115%num te=Fuint 7 ->TE.vtyp 76117%num te=Fuint 64 ->TE.vtyp 76116%num te=Fuint 64 ->TE.vtyp 81006%num te=Fuint 65 ->
 Store.acc 76115%num s=function ->extract 6 6 function=[::false] ->
 Store.acc 76117%num s=left ->Store.acc 76116%num s=right ->size left=64 ->size right=64 ->
 Store.acc 81016%num s=[::(to_Zpos left <?to_Zpos right)%Z] /\
 Store.acc 81018%num s=[::(to_Z left <?to_Z right)%Z].
Proof.
 move=>Driver Core FuncType LeftType RightType AdderType Function BitClear LeftValue RightValue LeftSize RightSize.
 have[Flip[Adder Mod]]:=DUTSubtractAdder.actual_subtract_adder_contract choices phase path te s left right function Driver FuncType LeftType RightType Function BitClear LeftValue RightValue LeftSize RightSize.
 have Equal:size left=size right by rewrite LeftSize RightSize.
 have Raw:Store.acc 81006%num s=NutProof.ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.carry_result left right.
 { have E:=NutProof.ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.extended_subtract_is_carry_result left right Equal.
   rewrite /NutProof.ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.extended_subtract LeftSize in E. by rewrite Adder /dut_sub64_result65 E. }
 unfold equations,statements in Core.
 inversion Core as[|a0 b0 H0 Tail0];subst a0 b0.
 inversion Tail0 as[|a1 b1 H1 Tail1];subst a1 b1.
 inversion Tail1 as[|a2 b2 H2 Tail2];subst a2 b2.
 inversion Tail2 as[|a3 b3 H3 Tail3];subst a3 b3.
 inversion Tail3 as[|a4 b4 H4 Tail4];subst a4 b4.
 cbn[dut_add64_node_equation lo_module_0_stmt_17460]in H0.
 cbn[dut_add64_node_equation lo_module_0_stmt_17461]in H1.
 cbn[dut_add64_node_equation lo_module_0_stmt_17462]in H2.
 cbn[dut_add64_node_equation lo_module_0_stmt_17463]in H3.
 cbn[dut_add64_node_equation lo_module_0_stmt_17464]in H4.
 have[T0 V0]:=dut_add64_node_legacy_value choices phase path te s _ _ H0(Logic.eq_refl true).
 have[T1 V1]:=dut_add64_node_legacy_value choices phase path te s _ _ H1(Logic.eq_refl true).
 have[T2 V2]:=dut_add64_node_legacy_value choices phase path te s _ _ H2(Logic.eq_refl true).
 have[T3 V3]:=dut_add64_node_legacy_value choices phase path te s _ _ H3(Logic.eq_refl true).
 have[T4 V4]:=dut_add64_node_legacy_value choices phase path te s _ _ H4(Logic.eq_refl true).
 rewrite -T0 in V0. rewrite -T1 in V1. rewrite -T2 in V2. rewrite -T3 in V3. rewrite -T4 in V4.
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]in T0. rewrite LeftType RightType in T0.
 change(TE.vtyp 81025%num te=Fuint 64)in T0.
 rewrite T0 in V0.
 change(Store.acc 81025%num s=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bxor(TE.vtyp 76117%num te)(TE.vtyp 76116%num te)(Store.acc 76117%num s)(Store.acc 76116%num s)))in V0.
 rewrite LeftType RightType LeftValue RightValue in V0.
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op]in V0. rewrite !zext0 in V0.
 change(Store.acc 81025%num s=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(xorB left right))in V0.
 have XorSize:size(xorB left right)=64 by rewrite size_xorB LeftSize RightSize maxnn.
 rewrite(dut_fit_at_width _ _ XorSize)in V0.
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]in T1.
 change(TE.vtyp 81076%num te=Fuint 1)in T1.
 rewrite T1 in V1.
 change(Store.acc 81076%num s=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op(Uextr 64 64)(TE.vtyp 81006%num te)(Store.acc 81006%num s)))in V1.
 rewrite AdderType Raw in V1.
 change(Store.acc 81076%num s=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 64 64(NutProof.ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.carry_result left right)))in V1.
 have CarrySize:size(NutProof.ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.carry_result left right)=65 by rewrite /NutProof.ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.carry_result size_rcons size_adcB size_invB LeftSize RightSize.
 have CarryExtract:=extract_msb(NutProof.ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.carry_result left right). rewrite CarrySize /= in CarryExtract.
 rewrite CarryExtract /NutProof.ALUExtendedSubtractionMath.ALUExtendedSubtractionMath.carry_result msb_rcons in V1.
 change(Store.acc 81076%num s=[::(adcB true left(invB right)).1])in V1.
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]in T2.
 change(TE.vtyp 81016%num te=Fuint 1)in T2.
 rewrite T2 in V2.
 change(Store.acc 81016%num s=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op(Bcomp Beq)(TE.vtyp 81076%num te)(Fuint 1)(Store.acc 81076%num s)[::false]))in V2.
 rewrite T1 V1 in V2.
 have Unsigned:Store.acc 81016%num s=[:: ~~(adcB true left(invB right)).1].
 { rewrite V2. by case:(adcB true left(invB right)).1. }
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]in T3.
 change(TE.vtyp 81075%num te=Fuint 1)in T3.
 rewrite T3 in V3.
 change(Store.acc 81075%num s=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op(Uextr 63 63)(TE.vtyp 81025%num te)(Store.acc 81025%num s)))in V3.
 rewrite T0 V0 in V3.
 change(Store.acc 81075%num s=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 63 63(xorB left right)))in V3.
 rewrite(ALUXorSignMath.ALUXorSignMath.sign_extract64 left right LeftSize RightSize)in V3.
 change(Store.acc 81075%num s=[::xorb(msb left)(msb right)])in V3.
 cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]in T4. rewrite T3 T2 in T4.
 change(TE.vtyp 81018%num te=Fuint 1)in T4. rewrite T4 in V4.
 change(Store.acc 81018%num s=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bxor(TE.vtyp 81075%num te)(TE.vtyp 81016%num te)(Store.acc 81075%num s)(Store.acc 81016%num s)))in V4.
 rewrite T3 T2 V3 Unsigned in V4.
 have Signed:Store.acc 81018%num s=[::xorb(xorb(msb left)(msb right))(~~(adcB true left(invB right)).1)].
 { rewrite V4. by case:(msb left);case:(msb right);case:(adcB true left(invB right)).1. }
 split.
 - by rewrite Unsigned(ALUComparisonMath.ALUComparisonMath.unsigned_from_subtract_carry left right Equal).
 - by rewrite Signed(ALUComparisonMath.ALUComparisonMath.signed_from_subtract_carry left right Equal).
Qed.
End DUTComparisonCore.
Module DUTComparisonMuxHelpers.
Local Opaque DAC.pending DAC.type_env Store.acc.
Lemma mux_true_64_65 choices phase path te store sink control left right :
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Emux VarOrder.T (@Eref VarOrder.T control) (@Eref VarOrder.T left) (@Eref VarOrder.T right)) ->
 TE.vtyp left te = Fuint 64 -> TE.vtyp right te = Fuint 65 ->
 Store.acc control store = [::true] -> size (Store.acc left store) = 64%nat ->
 Store.acc sink store = zext 1(Store.acc left store).
Proof.
 move=> Equation LeftType RightType Control Width.
 have [_ Value] := dut_add64_node_legacy_value choices phase path te store _ _ Equation (Logic.eq_refl true).
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in Value.
 unfold DAC.value in Value.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.eval_fexpr] in Value.
 rewrite LeftType RightType Control in Value.
 cbn [DAC.L.mylListIn DAC.L.type_of_fexpr] in Value.
 rewrite LeftType RightType in Value.
 cbn in Value.
 rewrite ?zext0 in Value.
 change (Store.acc sink store = DAC.fit (Fuint 65) (zext 1(Store.acc left store))) in Value.
 have Wide:size(zext 1(Store.acc left store))=65 by rewrite size_zext Width.
 rewrite(dut_fit_at_width _ _ Wide)in Value. exact Value.
Qed.
Lemma literal_eq choices phase path te store sink input constant_width constant_bits opcode expected:
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint constant_width)constant_bits)(@Eref VarOrder.T input)) ->
 TE.vtyp input te=Fuint 4 ->Store.acc input store=from_nat 4 opcode ->
 DAC.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op(Bcomp Beq)(Fuint constant_width)(Fuint 4)(zext(constant_width-size constant_bits)constant_bits)(from_nat 4 opcode))=[::expected] ->
 Store.acc sink store=[::expected].
Proof.
 move=>Equation Typ Selected Certificate.
 have[_ Value]:=dut_add64_node_legacy_value choices phase path te store _ _ Equation(Logic.eq_refl true).
 change(Store.acc sink store=DAC.fit(Fuint 1)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op(Bcomp Beq)(Fuint constant_width)(TE.vtyp input te)(zext(constant_width-size constant_bits)constant_bits)(Store.acc input store)))in Value.
 rewrite Typ Selected in Value. by rewrite Value Certificate.
Qed.
Lemma function_slice choices phase path te store sink input hi lo opcode expected:
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_unop VarOrder.T(Uextr hi lo)(@Eref VarOrder.T input)) ->
 TE.vtyp input te=Fuint 7 ->Store.acc input store=from_nat 7 opcode ->
 DAC.fit(Fuint(hi-lo+1))(firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op(Uextr hi lo)(Fuint 7)(from_nat 7 opcode))=expected ->
 Store.acc sink store=expected.
Proof.
 move=>Equation Typ Selected Certificate.
 have[_ Value]:=dut_add64_node_legacy_value choices phase path te store _ _ Equation(Logic.eq_refl true).
 change(Store.acc sink store=DAC.fit(Fuint(hi-lo+1))(firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op(Uextr hi lo)(TE.vtyp input te)(Store.acc input store)))in Value.
 rewrite Typ Selected in Value. by rewrite Value Certificate.
Qed.
Lemma cat_bit choices phase path te store sink input bit:
 firrtl.LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T Bcat(@Econst VarOrder.T(Fuint 63)(zeros 63))(@Eref VarOrder.T input)) ->
 TE.vtyp input te=Fuint 1 ->Store.acc input store=[::bit] ->
 Store.acc sink store=zext 63[::bit].
Proof.
 move=>Equation Typ Bit.
 have[T Value]:=dut_add64_node_legacy_value choices phase path te store _ _ Equation(Logic.eq_refl true).
 rewrite -T in Value. cbn[firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr]in T. rewrite Typ in T.
 change(TE.vtyp sink te=Fuint 64)in T. rewrite T in Value.
 change(Store.acc sink store=DAC.fit(Fuint 64)(firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bcat(Fuint 63)(TE.vtyp input te)(zeros 63)(Store.acc input store)))in Value.
 rewrite Typ Bit in Value. rewrite Value. by case bit.
Qed.
End DUTComparisonMuxHelpers.
Module DUTComparisonSelection.

Definition statements:seq DAC.stmt:=[::lo_module_0_stmt_17481;lo_module_0_stmt_17484;lo_module_0_stmt_17485;lo_module_0_stmt_17494;lo_module_0_stmt_17495;lo_module_0_stmt_17496;lo_module_0_stmt_17497;lo_module_0_stmt_17498;lo_module_0_stmt_17499;lo_module_0_stmt_17500;lo_module_0_stmt_17501;lo_module_0_stmt_17502;lo_module_0_stmt_17503;lo_module_0_stmt_17504;lo_module_0_stmt_17505;lo_module_0_stmt_17506;lo_module_0_stmt_17507;lo_module_0_stmt_17508;lo_module_0_stmt_17514;lo_module_0_stmt_17519;lo_module_0_stmt_17592].
Definition positions:seq nat:=[::17481;17484;17485;17494;17495;17496;17497;17498;17499;17500;17501;17502;17503;17504;17505;17506;17507;17508;17514;17519;17592].
Lemma actual_ast_slice:map(fun n=>nth(@Sskip VarOrder.T)lo_module_0_stmts n)positions=statements.
Proof. vm_compute. reflexivity. Qed.
Definition equations choices phase path te store:=List.Forall(dut_add64_node_equation choices phase path te store)statements.
Local Opaque lo_module_0_stmts DAC.pending DAC.type_env Store.acc.
Theorem selected_mux choices phase path te store opcode signed unsigned:
 List.In opcode[::2;3] ->TE.vtyp 76115%num te=Fuint 7 ->
 DUTAdd64SelectionTypes.add64_required_types te ->
 TE.vtyp 81018%num te=Fuint 1 ->TE.vtyp 81016%num te=Fuint 1 ->
 Store.acc 76115%num store=from_nat 7 opcode ->
 Store.acc 81018%num store=[::signed] ->Store.acc 81016%num store=[::unsigned] ->
 equations choices phase path te store ->
 Store.acc 80783%num store=zext 1(zext 63[::if Nat.eqb opcode 2 then signed else unsigned]).
Proof.
 move=>Class FuncType Types SignedType UnsignedType Function Signed Unsigned Equations.
 destruct Types as[L0 [L1 [L2 [L3 [L4 [L5 [L6 [L7 [L8 [L9 [R0 [R1 [R2 [R3 [R4 [R5 [R6 [R7 [R8 [R9 OpcodeType]]]]]]]]]]]]]]]]]]]].
 have E17475:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17481.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17478:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17484.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17479:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17485.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17488:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17494.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17489:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17495.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17490:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17496.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17491:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17497.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17492:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17498.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17493:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17499.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17494:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17500.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17495:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17501.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17496:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17502.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17497:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17503.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17498:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17504.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17499:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17505.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17500:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17506.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17501:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17507.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17502:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17508.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17508:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17514.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17513:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17519.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have E17586:dut_add64_node_equation choices phase path te store lo_module_0_stmt_17592.
 { apply(proj1(List.Forall_forall _ _)Equations). unfold statements. repeat(first[left;reflexivity|right]). }
 have SignedData:=DUTComparisonMuxHelpers.cat_bit choices phase path te store 81052%num 81018%num signed E17478 SignedType Signed.
 have UnsignedData:=DUTComparisonMuxHelpers.cat_bit choices phase path te store 81049%num 81016%num unsigned E17479 UnsignedType Unsigned.
 have SignedSize:size(zext 63[::signed])=64 by rewrite size_zext.
 have UnsignedSize:size(zext 63[::unsigned])=64 by rewrite size_zext.
 have SignedWide:size(zext 1(zext 63[::signed]))=65 by rewrite size_zext SignedSize.
 have UnsignedWide:size(zext 1(zext 63[::unsigned]))=65 by rewrite size_zext UnsignedSize.
 destruct Class as[Is2|[Is3|Impossible]].
 - subst opcode. change(Store.acc 80783%num store=zext 1(zext 63[::signed])).
   have Opcode:=DUTComparisonMuxHelpers.function_slice choices phase path te store 81036%num 76115%num 3 0 2(from_nat 4 2)E17475 FuncType Function ltac:(vm_compute;reflexivity).
   have Word:=DUTComparisonMuxHelpers.function_slice choices phase path te store 81028%num 76115%num 5 5 2[::false]E17502 FuncType Function ltac:(vm_compute;reflexivity).
   have Branch:=DUTComparisonMuxHelpers.function_slice choices phase path te store 80852%num 76115%num 4 4 2[::false]E17513 FuncType Function ltac:(vm_compute;reflexivity).
   have C2:=DUTComparisonMuxHelpers.literal_eq choices phase path te store 81053%num 81036%num 2(from_nat 2 2)2 true E17488 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C3:=DUTComparisonMuxHelpers.literal_eq choices phase path te store 81050%num 81036%num 2(from_nat 2 3)2 false E17490 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C4:=DUTComparisonMuxHelpers.literal_eq choices phase path te store 81047%num 81036%num 3(from_nat 3 4)2 false E17492 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C5:=DUTComparisonMuxHelpers.literal_eq choices phase path te store 81045%num 81036%num 3(from_nat 3 5)2 false E17494 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C6:=DUTComparisonMuxHelpers.literal_eq choices phase path te store 81042%num 81036%num 3(from_nat 3 6)2 false E17496 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C7:=DUTComparisonMuxHelpers.literal_eq choices phase path te store 81039%num 81036%num 3(from_nat 3 7)2 false E17498 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C13:=DUTComparisonMuxHelpers.literal_eq choices phase path te store 81035%num 81036%num 4(from_nat 4 13)2 false E17500 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have Start:=DUTComparisonMuxHelpers.mux_true_64_65 choices phase path te store 81048%num 81053%num 81052%num 81051%num E17489 L1 R1 C2 ltac:(rewrite SignedData;exact SignedSize).
   rewrite SignedData in Start.
   have Step0:=add64_mux_false_64_65 choices phase path te store 81046%num 81050%num 81049%num 81048%num E17491 L2 R2 C3 ltac:(rewrite Start;exact SignedWide).
   rewrite Start in Step0.
   have Step1:=add64_mux_false_64_65 choices phase path te store 81043%num 81047%num 81025%num 81046%num E17493 L3 R3 C4 ltac:(rewrite Step0;exact SignedWide).
   rewrite Step0 in Step1.
   have Step2:=add64_mux_false_64_65 choices phase path te store 81040%num 81045%num 81044%num 81043%num E17495 L4 R4 C5 ltac:(rewrite Step1;exact SignedWide).
   rewrite Step1 in Step2.
   have Step3:=add64_mux_false_64_65 choices phase path te store 81037%num 81042%num 81041%num 81040%num E17497 L5 R5 C6 ltac:(rewrite Step2;exact SignedWide).
   rewrite Step2 in Step3.
   have Step4:=add64_mux_false_64_65 choices phase path te store 81033%num 81039%num 81038%num 81037%num E17499 L6 R6 C7 ltac:(rewrite Step3;exact SignedWide).
   rewrite Step3 in Step4.
   have Step5:=add64_mux_false_64_65 choices phase path te store 81026%num 81035%num 81034%num 81033%num E17501 L7 R7 C13 ltac:(rewrite Step4;exact SignedWide).
   rewrite Step4 in Step5.
   have Step6:=add64_mux_false_64_65 choices phase path te store 80956%num 81028%num 81027%num 81026%num E17508 L8 R8 Word ltac:(rewrite Step5;exact SignedWide).
   rewrite Step5 in Step6.
   have Step7:=add64_mux_false_64_65 choices phase path te store 80783%num 80852%num 80957%num 80956%num E17586 L9 R9 Branch ltac:(rewrite Step6;exact SignedWide).
   rewrite Step6 in Step7.
   exact Step7.
 - subst opcode. change(Store.acc 80783%num store=zext 1(zext 63[::unsigned])).
   have Opcode:=DUTComparisonMuxHelpers.function_slice choices phase path te store 81036%num 76115%num 3 0 3(from_nat 4 3)E17475 FuncType Function ltac:(vm_compute;reflexivity).
   have Word:=DUTComparisonMuxHelpers.function_slice choices phase path te store 81028%num 76115%num 5 5 3[::false]E17502 FuncType Function ltac:(vm_compute;reflexivity).
   have Branch:=DUTComparisonMuxHelpers.function_slice choices phase path te store 80852%num 76115%num 4 4 3[::false]E17513 FuncType Function ltac:(vm_compute;reflexivity).
   have C2:=DUTComparisonMuxHelpers.literal_eq choices phase path te store 81053%num 81036%num 2(from_nat 2 2)3 false E17488 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C3:=DUTComparisonMuxHelpers.literal_eq choices phase path te store 81050%num 81036%num 2(from_nat 2 3)3 true E17490 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C4:=DUTComparisonMuxHelpers.literal_eq choices phase path te store 81047%num 81036%num 3(from_nat 3 4)3 false E17492 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C5:=DUTComparisonMuxHelpers.literal_eq choices phase path te store 81045%num 81036%num 3(from_nat 3 5)3 false E17494 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C6:=DUTComparisonMuxHelpers.literal_eq choices phase path te store 81042%num 81036%num 3(from_nat 3 6)3 false E17496 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C7:=DUTComparisonMuxHelpers.literal_eq choices phase path te store 81039%num 81036%num 3(from_nat 3 7)3 false E17498 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have C13:=DUTComparisonMuxHelpers.literal_eq choices phase path te store 81035%num 81036%num 4(from_nat 4 13)3 false E17500 OpcodeType Opcode ltac:(vm_compute;reflexivity).
   have Start:=DUTComparisonMuxHelpers.mux_true_64_65 choices phase path te store 81046%num 81050%num 81049%num 81048%num E17491 L2 R2 C3 ltac:(rewrite UnsignedData;exact UnsignedSize).
   rewrite UnsignedData in Start.
   have Step0:=add64_mux_false_64_65 choices phase path te store 81043%num 81047%num 81025%num 81046%num E17493 L3 R3 C4 ltac:(rewrite Start;exact UnsignedWide).
   rewrite Start in Step0.
   have Step1:=add64_mux_false_64_65 choices phase path te store 81040%num 81045%num 81044%num 81043%num E17495 L4 R4 C5 ltac:(rewrite Step0;exact UnsignedWide).
   rewrite Step0 in Step1.
   have Step2:=add64_mux_false_64_65 choices phase path te store 81037%num 81042%num 81041%num 81040%num E17497 L5 R5 C6 ltac:(rewrite Step1;exact UnsignedWide).
   rewrite Step1 in Step2.
   have Step3:=add64_mux_false_64_65 choices phase path te store 81033%num 81039%num 81038%num 81037%num E17499 L6 R6 C7 ltac:(rewrite Step2;exact UnsignedWide).
   rewrite Step2 in Step3.
   have Step4:=add64_mux_false_64_65 choices phase path te store 81026%num 81035%num 81034%num 81033%num E17501 L7 R7 C13 ltac:(rewrite Step3;exact UnsignedWide).
   rewrite Step3 in Step4.
   have Step5:=add64_mux_false_64_65 choices phase path te store 80956%num 81028%num 81027%num 81026%num E17508 L8 R8 Word ltac:(rewrite Step4;exact UnsignedWide).
   rewrite Step4 in Step5.
   have Step6:=add64_mux_false_64_65 choices phase path te store 80783%num 80852%num 80957%num 80956%num E17586 L9 R9 Branch ltac:(rewrite Step5;exact UnsignedWide).
   rewrite Step5 in Step6.
   exact Step6.
 - contradiction Impossible.
Qed.
End DUTComparisonSelection.
Module DUTComparisonNodeBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_17460;lo_module_0_stmt_17461;lo_module_0_stmt_17462;lo_module_0_stmt_17463;lo_module_0_stmt_17464;lo_module_0_stmt_17481;lo_module_0_stmt_17484;lo_module_0_stmt_17485;lo_module_0_stmt_17494;lo_module_0_stmt_17495;lo_module_0_stmt_17496;lo_module_0_stmt_17497;lo_module_0_stmt_17498;lo_module_0_stmt_17499;lo_module_0_stmt_17500;lo_module_0_stmt_17501;lo_module_0_stmt_17502;lo_module_0_stmt_17503;lo_module_0_stmt_17504;lo_module_0_stmt_17505;lo_module_0_stmt_17506;lo_module_0_stmt_17507;lo_module_0_stmt_17508;lo_module_0_stmt_17514;lo_module_0_stmt_17519;lo_module_0_stmt_17592].
Definition positions : seq nat := [::17460;17461;17462;17463;17464;17481;17484;17485;17494;17495;17496;17497;17498;17499;17500;17501;17502;17503;17504;17505;17506;17507;17508;17514;17519;17592].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all DUTALUBitwise64Bindings.x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.

Lemma source_nodes : all RFMultiply.is_node statements=true.
Proof. vm_compute. reflexivity. Qed.
End DUTComparisonNodeBindings.
Module DUTComparisonNodeEvaluation.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size DUTComparisonNodeBindings.statements ->nth (@Sskip VarOrder.T) DUTComparisonNodeBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply DUTComparisonNodeBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) DUTComparisonNodeBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ DUTComparisonNodeBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)DUTComparisonNodeBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.
Lemma core_equations {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 DUTComparisonCore.equations choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view).
Proof.
 constructor;first exact(equation view 0 lo_module_0_stmt_17460 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 1 lo_module_0_stmt_17461 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 2 lo_module_0_stmt_17462 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 3 lo_module_0_stmt_17463 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 4 lo_module_0_stmt_17464 Logic.eq_refl Logic.eq_refl).
 constructor.
Qed.
Lemma selection_equations {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 DUTComparisonSelection.equations choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view).
Proof.
 constructor;first exact(equation view 5 lo_module_0_stmt_17481 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 6 lo_module_0_stmt_17484 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 7 lo_module_0_stmt_17485 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 8 lo_module_0_stmt_17494 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 9 lo_module_0_stmt_17495 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 10 lo_module_0_stmt_17496 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 11 lo_module_0_stmt_17497 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 12 lo_module_0_stmt_17498 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 13 lo_module_0_stmt_17499 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 14 lo_module_0_stmt_17500 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 15 lo_module_0_stmt_17501 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 16 lo_module_0_stmt_17502 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 17 lo_module_0_stmt_17503 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 18 lo_module_0_stmt_17504 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 19 lo_module_0_stmt_17505 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 20 lo_module_0_stmt_17506 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 21 lo_module_0_stmt_17507 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 22 lo_module_0_stmt_17508 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 23 lo_module_0_stmt_17514 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 24 lo_module_0_stmt_17519 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 25 lo_module_0_stmt_17592 Logic.eq_refl Logic.eq_refl).
 constructor.
Qed.
End DUTComparisonNodeEvaluation.
Module DUTComparisonOutput.


Local Opaque lo_module_0_stmts DAC.pending DAC.type_env Store.acc.
Theorem actual_output choices phase path te store opcode left right:
 List.In opcode[::2;3] ->
 dut_add64_driver_equations choices phase path te store ->
 DUTComparisonCore.equations choices phase path te store ->DUTComparisonSelection.equations choices phase path te store ->
 TE.vtyp 76115%num te=Fuint 7 ->TE.vtyp 76117%num te=Fuint 64 ->TE.vtyp 76116%num te=Fuint 64 ->
 DUTAdd64SelectionTypes.add64_required_types te ->
 TE.vtyp 81018%num te=Fuint 1 ->TE.vtyp 81016%num te=Fuint 1 ->
 Store.acc 76115%num store=from_nat 7 opcode ->
 Store.acc 76117%num store=left ->Store.acc 76116%num store=right ->size left=64 ->size right=64 ->
 Store.acc 76393%num store=low 64(Store.acc 80783%num store) ->
 Store.acc 76393%num store=zext 63[::if Nat.eqb opcode 2 then(to_Z left <?to_Z right)%Z else(to_Zpos left <?to_Zpos right)%Z].
Proof.
 move=>Class Driver CoreEquations Selection FuncType LeftType RightType Types SignedType UnsignedType Function LeftValue RightValue LeftSize RightSize Output.
 have AdderType:TE.vtyp 81006%num te=Fuint 65.
 { have Copy:=Types. unfold DUTAdd64SelectionTypes.add64_required_types in Copy.
   do 10(apply proj2 in Copy). exact(proj1 Copy). }
 have BitClear:extract 6 6(from_nat 7 opcode)=[::false].
 { destruct Class as[Same|[Same|Impossible]];[subst opcode;reflexivity|subst opcode;reflexivity|contradiction Impossible]. }
 have[Unsigned Signed]:=DUTComparisonCore.comparison_core choices phase path te store left right(from_nat 7 opcode)
 Driver CoreEquations FuncType LeftType RightType AdderType Function BitClear LeftValue RightValue LeftSize RightSize.
 have Selected:=DUTComparisonSelection.selected_mux choices phase path te store opcode
 (to_Z left <?to_Z right)%Z(to_Zpos left <?to_Zpos right)%Z
 Class FuncType Types SignedType UnsignedType Function Signed Unsigned Selection.

 rewrite Output Selected.
 have Width:size(zext 63[::if Nat.eqb opcode 2 then(to_Z left <?to_Z right)%Z else(to_Zpos left <?to_Zpos right)%Z])=64 by rewrite size_zext.
 by rewrite -Width low_zext.
Qed.
End DUTComparisonOutput.
Module DUTComparisonViewOutput.




Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.type_env TE.vtyp Store.acc.
Lemma locations_driver : all (check_node dictionary) dut_add64_cone_stmts.
Proof. vm_compute. reflexivity. Qed.
Local Opaque dictionary.
Lemma driver_equations {choices phase previous inputs states}(v:edge_view choices phase previous inputs states):
 dut_add64_driver_equations choices phase[::](view_types v)(lane_store v).
Proof.
 apply List.Forall_forall. move=> st M.
 have Ok := N.all_list_member _ _ _ _ locations_driver M. have Node := find_member st Ok.
 destruct st; try discriminate Ok. apply (ActualFlatEdgeView.view_nodes v).
 unfold nut_pending. apply List.filter_In. exact (conj Node Logic.eq_refl).
Qed.

Lemma required_types {choices phase previous inputs states}(v:edge_view choices phase previous inputs states):
 DUTAdd64SelectionTypes.add64_required_types(view_types v).
Proof.
 pose types := ActualFlatEdgeView.view_types v.
 have [Front Equations] := D.type_facts v.
 have FuncType := D.type7 v 76115%num ltac:(by left).
 have OpcodeType := D.type4 v 81036%num ltac:(by left).
 have Ls := checked_type_targets_sound B.type_frontier B.type_nodes targets64 (Fuint 64) types Front Equations widths64.
 have Rs := checked_type_targets_sound B.type_frontier B.type_nodes targets65 (Fuint 65) types Front Equations widths65.
 have L0 := Ls 81054%num ltac:(unfold targets64; do 0 right; by left).
 have R0 := Rs 81006%num ltac:(unfold targets65; do 0 right; by left).
 have L1 := Ls 81052%num ltac:(unfold targets64; do 1 right; by left).
 have R1 := Rs 81051%num ltac:(unfold targets65; do 1 right; by left).
 have L2 := Ls 81049%num ltac:(unfold targets64; do 2 right; by left).
 have R2 := Rs 81048%num ltac:(unfold targets65; do 2 right; by left).
 have L3 := Ls 81025%num ltac:(unfold targets64; do 3 right; by left).
 have R3 := Rs 81046%num ltac:(unfold targets65; do 3 right; by left).
 have L4 := Ls 81044%num ltac:(unfold targets64; do 4 right; by left).
 have R4 := Rs 81043%num ltac:(unfold targets65; do 4 right; by left).
 have L5 := Ls 81041%num ltac:(unfold targets64; do 5 right; by left).
 have R5 := Rs 81040%num ltac:(unfold targets65; do 5 right; by left).
 have L6 := Ls 81038%num ltac:(unfold targets64; do 6 right; by left).
 have R6 := Rs 81037%num ltac:(unfold targets65; do 6 right; by left).
 have L7 := Ls 81034%num ltac:(unfold targets64; do 7 right; by left).
 have R7 := Rs 81033%num ltac:(unfold targets65; do 7 right; by left).
 have L8 := Ls 81027%num ltac:(unfold targets64; do 8 right; by left).
 have R8 := Rs 81026%num ltac:(unfold targets65; do 8 right; by left).
 have L9 := Ls 80957%num ltac:(unfold targets64; do 9 right; by left).
 have R9 := Rs 80956%num ltac:(unfold targets65; do 9 right; by left).
 unfold DUTAdd64SelectionTypes.add64_required_types. repeat split;assumption.
Qed.
Lemma comparison_types {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 TE.vtyp 81018%num(ActualFlatEdgeView.view_types view)=Fuint 1 /\TE.vtyp 81016%num(ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 have Equations:=DUTComparisonNodeEvaluation.core_equations view.
 have Each st:List.In st DUTComparisonCore.statements ->dut_add64_node_equation choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)st.
 { exact(proj1(List.Forall_forall _ _)Equations st). }
 have E9:=Each lo_module_0_stmt_17462 ltac:(unfold DUTComparisonCore.statements;repeat(first[left;reflexivity|right])).
 have E10:=Each lo_module_0_stmt_17463 ltac:(unfold DUTComparisonCore.statements;repeat(first[left;reflexivity|right])).
 have E11:=Each lo_module_0_stmt_17464 ltac:(unfold DUTComparisonCore.statements;repeat(first[left;reflexivity|right])).
 have[T9 _]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E9 Logic.eq_refl.
 have[T10 _]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E10 Logic.eq_refl.
 have[T11 _]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E11 Logic.eq_refl.
 change(TE.vtyp 81016%num(ActualFlatEdgeView.view_types view)=Fuint 1)in T9.
 change(TE.vtyp 81075%num(ActualFlatEdgeView.view_types view)=Fuint 1)in T10.
 cbn[LoFirrtl.type_of_fexpr]in T11. rewrite T9 T10 in T11.
 split;assumption.
Qed.
Theorem actual_output {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) opcode:
 List.In opcode[::2;3] ->Store.acc 76115%num(ActualRegisterLane.lane_store view)=from_nat 7 opcode ->
 Store.acc 76393%num(ActualRegisterLane.lane_store view)=zext 63[::if Nat.eqb opcode 2
 then(to_Z(Store.acc 76117%num(ActualRegisterLane.lane_store view)) <?to_Z(Store.acc 76116%num(ActualRegisterLane.lane_store view)))%Z
 else(to_Zpos(Store.acc 76117%num(ActualRegisterLane.lane_store view)) <?to_Zpos(Store.acc 76116%num(ActualRegisterLane.lane_store view)))%Z].
Proof.
 move=>Class Function.
 have FuncType:=D.type7 view 76115%num ltac:(by left).
 have LeftType:=D.type64 view 76117%num ltac:(by left).
 have RightType:=D.type64 view 76116%num ltac:(right;by left).
 have LeftConnection:=ActualFlatEdgeView.view_connections view 76117%num(@Eref VarOrder.T 75913%num)
 ltac:(apply add64_connection_pending;cbn[add64_connections List.In];tauto).
 have RightConnection:=ActualFlatEdgeView.view_connections view 76116%num(@Eref VarOrder.T 75911%num)
 ltac:(apply add64_connection_pending;cbn[add64_connections List.In];tauto).
 have OutputConnection:=DUTSLL64Output.output_low view.
 have LeftSize:=add64_connection_width _ _ _ _ _ _ _ _ LeftConnection LeftType.
 have RightSize:=add64_connection_width _ _ _ _ _ _ _ _ RightConnection RightType.
 have[SignedType UnsignedType]:=comparison_types view.
 exact(DUTComparisonOutput.actual_output choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)opcode _ _
 Class(driver_equations view)
 (DUTComparisonNodeEvaluation.core_equations view)
 (DUTComparisonNodeEvaluation.selection_equations view)
 FuncType LeftType RightType(required_types view)SignedType UnsignedType Function
 Logic.eq_refl Logic.eq_refl LeftSize RightSize OutputConnection).
Qed.
End DUTComparisonViewOutput.

Print Assumptions DUTComparisonViewOutput.actual_output.
Module RFCompare.
Inductive kind := SLT | SLTU | SLTI | SLTIU.
Definition output (k:kind) : VarOrder.T := match k with
 | SLT => 60725%num
 | SLTU => 60607%num
 | SLTI => 61984%num
 | SLTIU => 61871%num
 end.
Definition tag (k:kind) : nat := match k with
 | SLT => 2
 | SLTU => 3
 | SLTI => 2
 | SLTIU => 3
 end.

Definition right k (s:Store.t) :=
 match k with
 | SLT | SLTU => low 64 (Store.acc 50550%num s)
 | SLTI | SLTIU => Store.acc 52564%num s
 end.
Definition operands k (s d:Store.t) :=
 low 64 (Store.acc 30773%num s) = Store.acc 76117%num d /\ right k s = Store.acc 76116%num d.
Definition accepts := RFPaired.accepts output tag operands.
Theorem checked : RFJoint.proved accepts.
Proof.
 apply (RFPaired.checked output tag operands).
 move=> choices p0 old0 inp0 s0 p1 old1 inp1 s1 d r k Code [X Y].
 destruct k; cbn [output right tag] in X,Y,Code |- *.
 - rewrite (ReferenceComparisonActualArithmetic.signed_value r) (DUTComparisonViewOutput.actual_output d 2 ltac:(by left) Code) X Y. reflexivity.
 - rewrite (ReferenceComparisonActualArithmetic.unsigned_value r) (DUTComparisonViewOutput.actual_output d 3 ltac:(right;by left) Code) X Y. reflexivity.
 - rewrite (ReferenceImmediateComparisonActualArithmetic.signed_value r) (DUTComparisonViewOutput.actual_output d 2 ltac:(by left) Code) X Y. reflexivity.
 - rewrite (ReferenceImmediateComparisonActualArithmetic.unsigned_value r) (DUTComparisonViewOutput.actual_output d 3 ltac:(right;by left) Code) X Y. reflexivity.
Qed.

Definition rules := RFJoint.union RFShift.rules accepts.
Lemma verified : RFJoint.proved rules.
Proof. exact (RFJoint.combine _ _ RFShift.verified checked). Qed.
Definition supported choices samples result :=
 forall e, List.In e lanes -> RFJoint.obligation rules e choices samples result.
Theorem generated_nonzero_gprs choices samples result :
 generated_lo_run choices samples = Some result ->
 supported choices samples result ->
 RFIMC.nonzero_gprs choices samples result.
Proof. exact (RFJointAssertions.all_registers rules verified choices samples result). Qed.
End RFCompare.
Print Assumptions RFCompare.generated_nonzero_gprs.
