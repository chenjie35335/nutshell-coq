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
Module ReferenceDIVUActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_53189;lo_module_0_stmt_53190;lo_module_0_stmt_53191;lo_module_0_stmt_53192;lo_module_0_stmt_53193;lo_module_0_stmt_53194;lo_module_0_stmt_53195;lo_module_0_stmt_53197].
Definition positions : seq nat := [::53189;53190;53191;53192;53193;53194;53195;53197].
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
End ReferenceDIVUActualBindings.
Module ReferenceDIVUActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceDIVUActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceDIVUActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceDIVUActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceDIVUActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceDIVUActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceDIVUActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.

Definition calculate left right:=if low 64 right==zeros 64 then ones 64 else low 64(udivB' (low 64 left)(low 64 right)).
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 51438%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_53189 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_53190 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_53191 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_53192 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_53193 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_53194 Logic.eq_refl Logic.eq_refl.
 have E6:=equation view 6 lo_module_0_stmt_53195 Logic.eq_refl Logic.eq_refl.
 have E7:=equation view 7 lo_module_0_stmt_53197 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 have[T6 V6]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E6 Logic.eq_refl.
 have[T7 V7]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E7 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0.
 change(Store.acc 51444%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30773%num(ActualRegisterLane.lane_store view)))in V0.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite RT in T1,V1.
 change(Store.acc 51443%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(ActualRegisterLane.lane_store view)))in V1.
 rewrite LoExpressionFacts.value_binary in V2. cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite T0 T1 in T2,V2.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V2.
 change(Store.acc 51439%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(udivB' (Store.acc 51444%num(ActualRegisterLane.lane_store view))(Store.acc 51443%num(ActualRegisterLane.lane_store view))))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3. rewrite RT in T3,V3.
 change(Store.acc 51442%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(ActualRegisterLane.lane_store view)))in V3.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T3 in T4,V4.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V4.
 have Width:size(Store.acc 51442%num(ActualRegisterLane.lane_store view))= 64 by rewrite V3 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 51441%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(Store.acc 51442%num(ActualRegisterLane.lane_store view))(zeros 64)))in V4.
 cbn[LoFirrtl.binop_bcmp]in V4. rewrite Width ?size_zeros ?maxnn ?subnn ?zext0 in V4.
 change(Store.acc 51441%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::Store.acc 51442%num(ActualRegisterLane.lane_store view)==zeros 64])in V4.
 have FitBit:forall bit,LoCircuit.LoCircuit.fit(Fuint 1)[::bit]=[::bit] by move=>bit;destruct bit;reflexivity.
 rewrite FitBit in V4.
 cbn[LoFirrtl.type_of_fexpr]in T5.
 change(Store.acc 51440%num(ActualRegisterLane.lane_store view)=ones 64)in V5.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V6. cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T5 T2 in T6,V6.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !zext0 in V6.
 change(Store.acc 51437%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(if ~~is_zero(Store.acc 51441%num(ActualRegisterLane.lane_store view))then Store.acc 51440%num(ActualRegisterLane.lane_store view)else Store.acc 51439%num(ActualRegisterLane.lane_store view)))in V6.
 cbn[LoFirrtl.type_of_fexpr]in V7. rewrite T6 in V7.
 change(Store.acc 51438%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 51437%num(ActualRegisterLane.lane_store view)))in V7.
 rewrite V7 V6 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent V4 V5 V2 V3 V0 V1 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /calculate.
 case Match:(low 64(Store.acc 50550%num(ActualRegisterLane.lane_store view))==zeros 64);cbn[is_zero];rewrite ?(low_low _ (Logic.eq_refl true:64<=64));reflexivity.
Qed.
End ReferenceDIVUActualArithmetic.
Module DIVU64UnsignedValue.

Theorem calculate_width left right:size(ReferenceDIVUActualArithmetic.calculate left right)= 64.
Proof.
 unfold ReferenceDIVUActualArithmetic.calculate. case:(low 64 right==zeros 64);[exact(size_ones 64)|exact(size_low 64 _)].
Qed.
Theorem calculate_value left right:(0<to_Zpos(low 64 right))%Z ->
 to_Zpos(ReferenceDIVUActualArithmetic.calculate left right)=(to_Zpos(low 64 left)/to_Zpos(low 64 right))%Z.
Proof.
 move=>Positive.
 have Clear:(low 64 right==zeros 64)=false.
 { case E:(low 64 right==zeros 64);last reflexivity.
   have Zero:low 64 right=zeros 64 by apply/eqP;exact E.
   rewrite Zero to_Zpos_zeros in Positive. lia. }
 have Nonzero:~~(low 64 right==zeros(size(low 64 right)))by rewrite size_low Clear.
 have Same:size(low 64 right)=size(low 64 left)by rewrite !size_low.
 have Division:=@to_Zpos_udivB'(low 64 left)(low 64 right)Same Nonzero.
 unfold ReferenceDIVUActualArithmetic.calculate. rewrite Clear -to_Zpos_mod_pow2 Division.
 apply Z.mod_small.
 have Nonnegative:=@to_Zpos_ge0(low 64 left).
 have Bound:=to_Zpos_bounded(low 64 left). rewrite size_low in Bound.
 split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;[exact Positive|nia]].
Qed.
End DIVU64UnsignedValue.
Module ReferenceREMUActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_53436;lo_module_0_stmt_53437;lo_module_0_stmt_53438;lo_module_0_stmt_53439;lo_module_0_stmt_53440;lo_module_0_stmt_53441;lo_module_0_stmt_53442;lo_module_0_stmt_53444].
Definition positions : seq nat := [::53436;53437;53438;53439;53440;53441;53442;53444].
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
End ReferenceREMUActualBindings.
Module ReferenceREMUActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceREMUActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceREMUActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceREMUActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceREMUActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceREMUActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceREMUActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.

Definition calculate left right:=if low 64 right==zeros 64 then low 64 left else low 64(uremB (low 64 left)(low 64 right)).
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 51185%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_53436 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_53437 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_53438 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_53439 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_53440 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_53441 Logic.eq_refl Logic.eq_refl.
 have E6:=equation view 6 lo_module_0_stmt_53442 Logic.eq_refl Logic.eq_refl.
 have E7:=equation view 7 lo_module_0_stmt_53444 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 have[T6 V6]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E6 Logic.eq_refl.
 have[T7 V7]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E7 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT in T0,V0.
 change(Store.acc 51191%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30773%num(ActualRegisterLane.lane_store view)))in V0.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite RT in T1,V1.
 change(Store.acc 51190%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(ActualRegisterLane.lane_store view)))in V1.
 rewrite LoExpressionFacts.value_binary in V2. cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite T0 T1 in T2,V2.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V2.
 change(Store.acc 51186%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(low 64(uremB (Store.acc 51191%num(ActualRegisterLane.lane_store view))(Store.acc 51190%num(ActualRegisterLane.lane_store view)))))in V2.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3. rewrite RT in T3,V3.
 change(Store.acc 51189%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 50550%num(ActualRegisterLane.lane_store view)))in V3.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T3 in T4,V4.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V4.
 have Width:size(Store.acc 51189%num(ActualRegisterLane.lane_store view))= 64 by rewrite V3 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change(Store.acc 51188%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(LoFirrtl.binop_bcmp Beq(Store.acc 51189%num(ActualRegisterLane.lane_store view))(zeros 64)))in V4.
 cbn[LoFirrtl.binop_bcmp]in V4. rewrite Width ?size_zeros ?maxnn ?subnn ?zext0 in V4.
 change(Store.acc 51188%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::Store.acc 51189%num(ActualRegisterLane.lane_store view)==zeros 64])in V4.
 have FitBit:forall bit,LoCircuit.LoCircuit.fit(Fuint 1)[::bit]=[::bit] by move=>bit;destruct bit;reflexivity.
 rewrite FitBit in V4.
 cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite LT in T5,V5.
 change(Store.acc 51187%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 30773%num(ActualRegisterLane.lane_store view)))in V5.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in V6. cbn[LoFirrtl.type_of_fexpr]in T6,V6. rewrite T5 T2 in T6,V6.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !zext0 in V6.
 change(Store.acc 51184%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(if ~~is_zero(Store.acc 51188%num(ActualRegisterLane.lane_store view))then Store.acc 51187%num(ActualRegisterLane.lane_store view)else Store.acc 51186%num(ActualRegisterLane.lane_store view)))in V6.
 cbn[LoFirrtl.type_of_fexpr]in V7. rewrite T6 in V7.
 change(Store.acc 51185%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 51184%num(ActualRegisterLane.lane_store view)))in V7.
 rewrite V7 V6 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent V4 V5 V2 V3 V0 V1 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /calculate.
 case Match:(low 64(Store.acc 50550%num(ActualRegisterLane.lane_store view))==zeros 64);cbn[is_zero];rewrite !(low_low _ (Logic.eq_refl true:64<=64));reflexivity.
Qed.
End ReferenceREMUActualArithmetic.
Module REMU64UnsignedValue.

Theorem calculate_width left right:size(ReferenceREMUActualArithmetic.calculate left right)= 64.
Proof. unfold ReferenceREMUActualArithmetic.calculate. case:(low 64 right==zeros 64);exact(size_low 64 _). Qed.
Theorem calculate_nonzero_value left right:(0<to_Zpos(low 64 right))%Z ->
 to_Zpos(ReferenceREMUActualArithmetic.calculate left right)=(to_Zpos(low 64 left)mod to_Zpos(low 64 right))%Z.
Proof.
 move=>Positive.
 have Clear:(low 64 right==zeros 64)=false.
 { case E:(low 64 right==zeros 64);last reflexivity.
   have Zero:low 64 right=zeros 64 by apply/eqP;exact E.
   rewrite Zero to_Zpos_zeros in Positive. lia. }
 have Nonzero:~~(low 64 right==zeros(size(low 64 right)))by rewrite size_low Clear.
 have Same:size(low 64 right)=size(low 64 left)by rewrite !size_low.
 have Modulo:=@to_Zpos_uremB'(low 64 left)(low 64 right)Same Nonzero.
 unfold ReferenceREMUActualArithmetic.calculate. rewrite Clear -to_Zpos_mod_pow2 Modulo.
 apply Z.mod_small.
 have Bounds:=Z.mod_pos_bound(to_Zpos(low 64 left))(to_Zpos(low 64 right))Positive.
 have DivisorBound:=to_Zpos_bounded(low 64 right). rewrite size_low in DivisorBound. lia.
Qed.
Theorem calculate_value left right:
 to_Zpos(ReferenceREMUActualArithmetic.calculate left right)=
 if Z.eqb(to_Zpos(low 64 right))0 then to_Zpos(low 64 left)
 else(to_Zpos(low 64 left)mod to_Zpos(low 64 right))%Z.
Proof.
 case Zero:(low 64 right==zeros 64).
 - have Word:low 64 right=zeros 64 by apply/eqP;exact Zero.
   have Value:to_Zpos(low 64 right)=0%Z by rewrite Word to_Zpos_zeros.
   unfold ReferenceREMUActualArithmetic.calculate. by rewrite Zero Value Z.eqb_refl.
 - have Nonzero:~~(low 64 right==zeros(size(low 64 right)))by rewrite size_low Zero.
   have Positive:=neq_zeros_to_Zpos_gt0 Nonzero.
   have Clear:(Z.eqb(to_Zpos(low 64 right))0)=false by apply Z.eqb_neq;lia.
   by rewrite Clear(calculate_nonzero_value _ _ Positive).
Qed.
End REMU64UnsignedValue.
Module RFDivOutType.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(79640%num,Fuint 128)].
Lemma initial_types : all DUTALUBitwise64WireTypes.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) typed_fields ->
 TE.vtyp identifier (ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn [DUTALUBitwise64WireTypes.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
End RFDivOutType.
Module DUTDivideControlBindings.
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_19043;lo_module_0_stmt_19044;lo_module_0_stmt_19045;lo_module_0_stmt_19046;lo_module_0_stmt_19047;lo_module_0_stmt_19048;lo_module_0_stmt_19110].
Definition positions:seq nat:=[::19043;19044;19045;19046;19047;19048;19110].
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
End DUTDivideControlBindings.
Module DUTDivideControl.




Definition tags:seq nat:=[::4;5;6;7;12;13;14;15].
Definition quotient_tags:seq nat:=[::4;5;12;13].
Definition remainder tag:=(tag==6)||(tag==7)||(tag==14)||(tag==15).
Definition signed tag:=(tag==4)||(tag==6)||(tag==12)||(tag==14).
Definition word tag:=8<=tag.
Definition frontier tag:seq(VarOrder.T*(fgtyp*bits)):=[::(76033%num,(Fuint 7,from_nat 7 tag))].
Definition fields tag:seq(VarOrder.T*bool):=[::(79585%num,true);(79630%num,word tag);(79639%num,remainder tag);(79588%num,signed tag)].
Lemma certificate tag:List.In tag tags ->all(fun field=>ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target field.1(Fuint 1)[::field.2](NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow(frontier tag)DUTDivideControlBindings.statements))(fields tag)=true.
Proof.
 move=>Member. unfold tags in Member.
 repeat(destruct Member as[Same|Member];[subst tag;vm_compute;reflexivity|]). contradiction.
Qed.
Lemma quotient_tag tag:List.In tag quotient_tags ->List.In tag tags /\remainder tag=false.
Proof.
 move=>Member. unfold quotient_tags in Member.
 repeat(destruct Member as[Same|Member];[subst tag;split;[cbn[tags List.In];tauto|reflexivity]|]). contradiction.
Qed.
Lemma node_tags:all(fun st=>match st with Snode _ _=>true|_=>false end)DUTDivideControlBindings.statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque DUTDivideControlBindings.statements NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow.
Theorem control_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states)tag id bit:
 List.In tag tags ->Store.acc 76033%num(ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 List.In(id,bit)(fields tag) ->Store.acc id(ActualRegisterLane.lane_store view)=[::bit].
Proof.
 move=>Selected Function Member.
 have Frontiers:NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts(ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)(frontier tag).
 { constructor;last constructor. split;last exact Function.
   apply DUTMULResultTypes.field_type. cbn[DUTMULResultTypes.typed_fields List.In];tauto. }
 have Equations:List.Forall(NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view))DUTDivideControlBindings.statements.
 { apply List.Forall_forall. move=>st In.
   have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ node_tags In.
   have Pending:=DUTDivideControlBindings.pending st In. destruct st;try discriminate Tag. exact(ActualFlatEdgeView.view_nodes view _ _ Pending). }
 have Check:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _(certificate tag Selected)Member.
 exact(proj2(ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)Frontiers Equations Check)).
Qed.
End DUTDivideControl.
Module DUTDividerOutputBindings.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18648;lo_module_0_stmt_19023;lo_module_0_stmt_19024;lo_module_0_stmt_19025;lo_module_0_stmt_19026;lo_module_0_stmt_19027;lo_module_0_stmt_19028;lo_module_0_stmt_19029;lo_module_0_stmt_19030].
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18648;lo_module_0_stmt_19023;lo_module_0_stmt_19024;lo_module_0_stmt_19025;lo_module_0_stmt_19026;lo_module_0_stmt_19027;lo_module_0_stmt_19028;lo_module_0_stmt_19029;lo_module_0_stmt_19030;lo_module_0_stmt_19035].
Definition positions:seq nat:=[::18648;19023;19024;19025;19026;19027;19028;19029;19030;19035].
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
End DUTDividerOutputBindings.
Module DUTDividerOutputFacts.




Definition targets64:seq VarOrder.T:=[::79721%num;79718%num;79722%num;79716%num;79719%num;79717%num].
Definition types:=TypeFlowCertificates.propagate_node_types DUTDividerOutputBindings.nodes(TypeFlowCertificates.frontier_type_table([::]:seq(VarOrder.T*fgtyp))).
Lemma checked64:TypeFlowCertificates.check_type_targets targets64(Fuint 64)types=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tags:all(fun st=>match st with Snode _ _=>true|_=>false end)DUTDividerOutputBindings.nodes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma included:List.Forall(fun st=>List.In st DUTDividerOutputBindings.statements)DUTDividerOutputBindings.nodes.
Proof. unfold DUTDividerOutputBindings.nodes. repeat(apply List.Forall_cons;[cbn[DUTDividerOutputBindings.statements List.In];tauto|]). constructor. Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma node_type64 id:List.In id targets64 ->TE.vtyp id(ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 move=>Member. have Check:=checked64. unfold types in Check.
 apply(TypeFlowCertificates.checked_type_targets_sound[::]DUTDividerOutputBindings.nodes targets64(Fuint 64)(ActualFlatEdgeView.view_types view));[constructor| |exact Check|exact Member].
 apply(TypeFlowCertificates.formal_node_equations_give_type_equations choices phase[::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view)).
 apply List.Forall_forall. move=>st In.
 have Tag:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ tags In.
 have Pending:=DUTDividerOutputBindings.pending st((proj1(List.Forall_forall _ _)included)st In).
 destruct st;try discriminate Tag. exact(ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma port_type:TE.vtyp 79640%num(ActualFlatEdgeView.view_types view)=Fuint 128.
Proof.
 apply RFDivOutType.field_type. by left. Qed.
Theorem raw_quotient:
 Store.acc 79706%num(ActualRegisterLane.lane_store view)=[::false] ->
 low 64(Store.acc 79640%num(ActualRegisterLane.lane_store view))=Store.acc 79721%num(ActualRegisterLane.lane_store view).
Proof.
 move=>Sign.
 have QT:=node_type64 79722%num ltac:(cbn[targets64 List.In];tauto).
 have LT:=node_type64 79721%num ltac:(cbn[targets64 List.In];tauto).
 have[_ Quotient]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79716%num(@Emux VarOrder.T(@Eref VarOrder.T 79706%num)(@Eref VarOrder.T 79722%num)(@Eref VarOrder.T 79721%num))ltac:(apply DUTDividerOutputBindings.pending;cbn[DUTDividerOutputBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Quotient. cbn[LoFirrtl.type_of_fexpr]in Quotient.
 rewrite QT LT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Sign in Quotient.
 change(Store.acc 79716%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(zext 0(Store.acc 79721%num(ActualRegisterLane.lane_store view))))in Quotient.
 rewrite zext0 in Quotient.
 have Width:size(Store.acc 79716%num(ActualRegisterLane.lane_store view))= 64 by rewrite Quotient NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have QMT:=node_type64 79716%num ltac:(cbn[targets64 List.In];tauto).
 have RMT:=node_type64 79717%num ltac:(cbn[targets64 List.In];tauto).
 have[_ Cat]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79713%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 79717%num)(@Eref VarOrder.T 79716%num))ltac:(apply DUTDividerOutputBindings.pending;cbn[DUTDividerOutputBindings.statements List.In];tauto))Logic.eq_refl.
 rewrite value_binary in Cat. cbn[LoFirrtl.type_of_fexpr]in Cat. rewrite QMT RMT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Cat.
 change(Store.acc 79713%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 128)(Store.acc 79716%num(ActualRegisterLane.lane_store view)++Store.acc 79717%num(ActualRegisterLane.lane_store view)))in Cat.
 have Port:=ActualRegisterLane.lane_reference_connection view 79640%num 79713%num 128 ltac:(apply DUTDividerOutputBindings.pending;cbn[DUTDividerOutputBindings.statements List.In];tauto)port_type.
 rewrite Port Cat !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (Logic.eq_refl true:64<=128))
 (@low_size_cat 64 _ _ Width)Quotient NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have LowWidth:size(Store.acc 79721%num(ActualRegisterLane.lane_store view))= 64 by rewrite(proj2(MDUDividerDatapathActual.shift_parts view))size_extract.
 by rewrite -{1}LowWidth low_size.
Qed.
End Actual.
End DUTDividerOutputFacts.
Module DUTDividerUnsignedRemainder.






Ltac member:=apply DUTDividerOutputBindings.pending;cbn[DUTDividerOutputBindings.statements List.In];tauto.
Ltac wide:=apply DUTDividerOutputFacts.node_type64;cbn[DUTDividerOutputFacts.targets64 List.In];tauto.
Local Opaque TE.vtyp.
Theorem raw_remainder {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 79708%num(ActualRegisterLane.lane_store view)=[::false] ->
 extract 127 64(Store.acc 79640%num(ActualRegisterLane.lane_store view))=Store.acc 79718%num(ActualRegisterLane.lane_store view).
Proof.
 move=>Sign.
 have QNeg:=DUTDividerOutputFacts.node_type64 view 79722%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have QLow:=DUTDividerOutputFacts.node_type64 view 79721%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have RNeg:=DUTDividerOutputFacts.node_type64 view 79719%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have RLow:=DUTDividerOutputFacts.node_type64 view 79718%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have[_ QValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79716%num(@Emux VarOrder.T(@Eref VarOrder.T 79706%num)(@Eref VarOrder.T 79722%num)(@Eref VarOrder.T 79721%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in QValue. rewrite QNeg QLow in QValue.
 have QWidth:size(Store.acc 79716%num(ActualRegisterLane.lane_store view))= 64 by rewrite QValue NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[_ RValue]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79717%num(@Emux VarOrder.T(@Eref VarOrder.T 79708%num)(@Eref VarOrder.T 79719%num)(@Eref VarOrder.T 79718%num))ltac:(member))Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in RValue. cbn[LoFirrtl.type_of_fexpr]in RValue.
 rewrite RNeg RLow !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Sign in RValue.
 change(Store.acc 79717%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(zext 0(Store.acc 79718%num(ActualRegisterLane.lane_store view))))in RValue.
 rewrite zext0 in RValue.
 have RWidth:size(Store.acc 79717%num(ActualRegisterLane.lane_store view))= 64 by rewrite RValue NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have QT:=DUTDividerOutputFacts.node_type64 view 79716%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have RT:=DUTDividerOutputFacts.node_type64 view 79717%num ltac:(cbn[DUTDividerOutputFacts.targets64 List.In];tauto).
 have[_ Cat]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79713%num(@Eprim_binop VarOrder.T Bcat(@Eref VarOrder.T 79717%num)(@Eref VarOrder.T 79716%num))ltac:(member))Logic.eq_refl.
 rewrite value_binary in Cat. cbn[LoFirrtl.type_of_fexpr]in Cat. rewrite QT RT !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Cat.
 change(Store.acc 79713%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 128)(Store.acc 79716%num(ActualRegisterLane.lane_store view)++Store.acc 79717%num(ActualRegisterLane.lane_store view)))in Cat.
 have Port:=ActualRegisterLane.lane_reference_connection view 79640%num 79713%num 128 ltac:(member)(DUTDividerOutputFacts.port_type view).
 have CatWidth:size(Store.acc 79716%num(ActualRegisterLane.lane_store view)++Store.acc 79717%num(ActualRegisterLane.lane_store view))= 128 by rewrite size_cat QWidth RWidth.
 have Keep:low 128(Store.acc 79716%num(ActualRegisterLane.lane_store view)++Store.acc 79717%num(ActualRegisterLane.lane_store view))=Store.acc 79716%num(ActualRegisterLane.lane_store view)++Store.acc 79717%num(ActualRegisterLane.lane_store view).
 { by rewrite -{1}CatWidth low_size. }
 change(high 64(low 128(Store.acc 79640%num(ActualRegisterLane.lane_store view)))=Store.acc 79718%num(ActualRegisterLane.lane_store view)).
 rewrite Port Cat !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 128))Keep(@high_size_cat 64 _ _ RWidth)RValue NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 have Width:size(Store.acc 79718%num(ActualRegisterLane.lane_store view))= 64 by rewrite(MDUDividerDatapathActual.remainder_slice view)size_extract.
 by rewrite -{1}Width low_size.
Qed.
End DUTDividerUnsignedRemainder.
Module DUTDivideZeroResult.







Local Opaque TE.vtyp LoCircuit.LoCircuit.fit.
Ltac member:=cbn[DUTMULResultBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULResultFacts.type64;cbn[DUTMULResultBindings.targets64 List.In];tauto.
Theorem unword_quotient {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states)tag:
 List.In tag DUTDivideControl.quotient_tags ->Store.acc 76033%num(ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 Store.acc 79628%num(ActualRegisterLane.lane_store view)=low 64(Store.acc 79640%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Member Function. have[Selected Rem]:=DUTDivideControl.quotient_tag tag Member.
 have Div:=DUTDivideControl.control_value view tag 79585%num true Selected Function ltac:(cbn[DUTDivideControl.fields List.In];tauto).
 have Remainder:=DUTDivideControl.control_value view tag 79639%num false Selected Function ltac:(rewrite -Rem;cbn[DUTDivideControl.fields List.In];tauto).
 have ED:=DUTMULResult.mux64 view 79628%num 79585%num 79636%num 79635%num true ltac:(member)ltac:(wide)ltac:(wide)Div.
 have ER:=DUTMULResult.mux64 view 79636%num 79639%num 79638%num 79637%num false ltac:(member)ltac:(wide)ltac:(wide)Remainder.
 have[_ Low]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79637%num(@Eprim_unop VarOrder.T(Uextr 63 0)(@Eref VarOrder.T 79640%num))ltac:(apply DUTMULResultBindings.pending;member))Logic.eq_refl.
 change(Store.acc 79637%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 79640%num(ActualRegisterLane.lane_store view))))in Low.
 rewrite ED ER Low !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -(@low_as_extract 64 _ Logic.eq_refl).
 by rewrite !(low_low _ (leqnn 64)).
Qed.
End DUTDivideZeroResult.
Module DUTDIVUSelectedResult.








Ltac member:=cbn[DUTMULResultBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULResultFacts.type64;cbn[DUTMULResultBindings.targets64 List.In];tauto.
Local Opaque TE.vtyp.
Theorem raw_result {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76033%num(ActualRegisterLane.lane_store view)=from_nat 7 5 ->
 Store.acc 76379%num(ActualRegisterLane.lane_store view)=low 64(Store.acc 79640%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have Base:=DUTDivideZeroResult.unword_quotient view 5 ltac:(cbn[DUTDivideControl.quotient_tags List.In];tauto)Function.
 have Word:=DUTDivideControl.control_value view 5 79630%num false ltac:(cbn[DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.fields DUTDivideControl.word List.In];tauto).
 have Mux:=DUTMULResult.mux64 view 79609%num 79630%num 79629%num 79628%num false ltac:(member)ltac:(wide)ltac:(wide)Word.
 have Typ:=DUTMULResultTypes.field_type view 76379%num(Fuint 64)ltac:(cbn[DUTMULResultTypes.typed_fields List.In];tauto).
 have Out:=ActualRegisterLane.lane_reference_connection view 76379%num 79609%num 64 ltac:(apply DUTMULResultBindings.pending;member)Typ.
 rewrite Out Mux Base !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 by rewrite !(low_low _ (leqnn 64)).
Qed.
End DUTDIVUSelectedResult.
Module DUTREMUSelectedResult.









Ltac member:=cbn[DUTMULResultBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULResultFacts.type64;cbn[DUTMULResultBindings.targets64 List.In];tauto.
Local Opaque TE.vtyp.
Theorem raw_result {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76033%num(ActualRegisterLane.lane_store view)=from_nat 7 7 ->
 Store.acc 76379%num(ActualRegisterLane.lane_store view)=extract 127 64(Store.acc 79640%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have Div:=DUTDivideControl.control_value view 7 79585%num true ltac:(cbn[DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.fields List.In];tauto).
 have Rem:=DUTDivideControl.control_value view 7 79639%num true ltac:(cbn[DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.fields DUTDivideControl.remainder List.In];tauto).
 have Word:=DUTDivideControl.control_value view 7 79630%num false ltac:(cbn[DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.fields DUTDivideControl.word List.In];tauto).
 have EW:=DUTMULResult.mux64 view 79609%num 79630%num 79629%num 79628%num false ltac:(member)ltac:(wide)ltac:(wide)Word.
 have ED:=DUTMULResult.mux64 view 79628%num 79585%num 79636%num 79635%num true ltac:(member)ltac:(wide)ltac:(wide)Div.
 have ER:=DUTMULResult.mux64 view 79636%num 79639%num 79638%num 79637%num true ltac:(member)ltac:(wide)ltac:(wide)Rem.
 have[_ High]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79638%num(@Eprim_unop VarOrder.T(Uextr 127 64)(@Eref VarOrder.T 79640%num))ltac:(apply DUTMULResultBindings.pending;member))Logic.eq_refl.
 change(Store.acc 79638%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 127 64(Store.acc 79640%num(ActualRegisterLane.lane_store view))))in High.
 have Typ:=DUTMULResultTypes.field_type view 76379%num(Fuint 64)ltac:(cbn[DUTMULResultTypes.typed_fields List.In];tauto).
 have Out:=ActualRegisterLane.lane_reference_connection view 76379%num 79609%num 64 ltac:(apply DUTMULResultBindings.pending;member)Typ.
 rewrite Out EW ED ER High !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ (size_extract 127 64 _)).
Qed.
End DUTREMUSelectedResult.
Module RFMDU.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary.
Section Family.
Context {K:Type} (output:K->VarOrder.T) (tag:K->nat) (conditions:K->Store.t->Store.t->seq Store.t->Prop).
Inductive accepts e s prev past : Prop :=
 | commit k d stalls older :
 selected e s = Some (output k) -> wrote (index e) prev=true ->
 past=stalls++d::older -> owner past=Some d -> Store.acc 8279%num prev=from_nat 3 (code MduLane) ->
 Store.acc 76033%num d=from_nat 7 (tag k) -> conditions k s d older ->
 accepts e s prev past.
Theorem checked :
 (forall choices initial xs states older p0 old0 i0 p1 old1 i1 states1
 (d:edge_view choices p0 old0 i0 states) (r:edge_view choices p1 old1 i1 states1) k,
 logged choices initial xs states (lane_store d::older) ->
 Store.acc 76033%num (lane_store d)=from_nat 7 (tag k) ->
 conditions k (lane_store r) (lane_store d) older ->
 Store.acc (output k) (lane_store r) = Store.acc 76379%num (lane_store d)) ->
 RFJoint.proved accepts.
Proof.
 move=> Local choices initial xs states e prev past phase sample final v Log Event.
 destruct Event as [k origin stalls older Sel Hit Eq Own Unit Op Data].
 have Wire:=RFPaired.from_lane _ _ _ _ _ _ _ MduLane Log Own Unit.
 subst past.
 have [ys [prior History]]:=RFProduct.suffix _ _ _ _ _ Log (prev::stalls) (origin::older) Logic.eq_refl.
 have [p [old [i [d [Past [Same _]]]]]]:=RFProduct.peel _ _ _ _ _ _ History.
 subst origin.
 have Value:=Local _ _ _ _ _ _ _ _ _ _ _ _ d v k History Op Data.
 have Path:=path_value (RFStorage.snapshot d) _ _ _ _ RFProduct.route.
 rewrite ref_select Sel local_write Hit Wire Value. cbn [commit_port].
 unfold lane_store. by rewrite Path -!P.fit_uint_low P.fit_idempotent.
Qed.
End Family.
End RFMDU.
Module RFDivideUnsigned.
Import RFDividerHistory.
Inductive kind := DIVU | REMU.
Definition output (k:kind) := match k with DIVU=>51438%num|REMU=>51185%num end.
Definition tag k := match k with DIVU=>5|REMU=>7 end.
Definition sign k := match k with DIVU=>79706%num|REMU=>79708%num end.
Definition conditions k s d past :=
 Store.acc (sign k) d=[::false] /\
 exists start,timed (to_Zpos(low 64(Store.acc 30773%num s))) (to_Zpos(low 64(Store.acc 50550%num s))) start 64%Z d past.
Definition accepts := RFMDU.accepts output tag conditions.
Lemma calculate_value x y :
 to_Zpos(ReferenceDIVUActualArithmetic.calculate x y) =
 quotient (to_Zpos(low 64 x)) (to_Zpos(low 64 y)).
Proof.
 unfold quotient. case Zero:(low 64 y==zeros 64).
 - have Word:low 64 y=zeros 64 by apply/eqP;exact Zero.
   have Value:to_Zpos(low 64 y)=0%Z by rewrite Word to_Zpos_zeros.
   unfold ReferenceDIVUActualArithmetic.calculate. rewrite Zero Value Z.eqb_refl to_Zpos_ones. reflexivity.
 - have Nonzero:~~(low 64 y==zeros(size(low 64 y)))by rewrite size_low Zero.
   have Positive:=neq_zeros_to_Zpos_gt0 Nonzero.
   have Clear:(Z.eqb(to_Zpos(low 64 y))0)=false by apply Z.eqb_neq;lia.
   by rewrite Clear(DIVU64UnsignedValue.calculate_value _ _ Positive).
Qed.
Theorem checked : RFJoint.proved accepts.
Proof.
 apply (RFMDU.checked output tag conditions).
 move=> choices initial xs states older p0 old0 i0 p1 old1 i1 states1 d r k Log Op [Sign [start Steps]].
 have [Q R]:= actual _ _ _ _ _ _ _ _ _ Log Steps.
 destruct k;cbn [output sign tag] in Sign,Op |- *.
 - rewrite (ReferenceDIVUActualArithmetic.actual_value r) (DUTDIVUSelectedResult.raw_result d Op)
      (DUTDividerOutputFacts.raw_quotient d Sign).
   apply to_Zpos_inj_ss.
   + by rewrite DIVU64UnsignedValue.calculate_width (MDUDividerPackedObservation.low_width d).
   + by rewrite calculate_value Q.
 - rewrite (ReferenceREMUActualArithmetic.actual_value r) (DUTREMUSelectedResult.raw_result d Op)
      (DUTDividerUnsignedRemainder.raw_remainder d Sign).
   apply to_Zpos_inj_ss.
   + by rewrite REMU64UnsignedValue.calculate_width (MDUDividerDatapathActual.remainder_slice d) size_extract.
   + rewrite REMU64UnsignedValue.calculate_value R. reflexivity.
Qed.

Definition rules := RFJoint.union RFUpper.rules accepts.
Lemma verified : RFJoint.proved rules.
Proof. exact (RFJoint.combine _ _ RFUpper.verified checked). Qed.
Definition supported choices samples result :=
 forall e, List.In e lanes -> RFJoint.obligation rules e choices samples result.
Theorem generated_nonzero_gprs choices samples result :
 generated_lo_run choices samples = Some result ->
 supported choices samples result ->
 RFIMC.nonzero_gprs choices samples result.
Proof. exact (RFJointAssertions.all_registers rules verified choices samples result). Qed.
End RFDivideUnsigned.
Print Assumptions RFDivideUnsigned.generated_nonzero_gprs.
