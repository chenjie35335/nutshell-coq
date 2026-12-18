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
Module RFShift64.
Definition sources := [::30773%num;50550%num;52564%num;52566%num;55216%num;55369%num].
Lemma widths : check_type_targets sources (Fuint 64) inferred.
Proof. vm_compute. reflexivity. Qed.
Lemma wide_type {choices phase previous samples states}
 (v:edge_view choices phase previous samples states) id :
 List.In id sources -> TE.vtyp id (view_types v) = Fuint 64.
Proof. exact (inherited_types (RFStorage.snapshot v) _ _ widths id). Qed.
End RFShift64.
Module ReferenceSLLActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_42961;lo_module_0_stmt_42962;lo_module_0_stmt_42963;lo_module_0_stmt_42964;lo_module_0_stmt_42966].
Definition positions : seq nat := [::42961;42962;42963;42964;42966].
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
End ReferenceSLLActualBindings.
Module ReferenceSLLActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceSLLActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceSLLActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceSLLActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceSLLActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceSLLActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceSLLActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.
Definition calculate left right:=low 64(LoFirrtl.ebinop_op Bdshl(Fuint 64)(Fuint 6)(low 64 left)(low 6 right)).
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 60845%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_42961 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_42962 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_42963 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_42964 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_42966 Logic.eq_refl Logic.eq_refl.
 have RT:=RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have LT:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite RT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V0. rewrite RT in T0.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite ?T0 in T1,V1.
 change(Store.acc 60846%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 60848%num(ActualRegisterLane.lane_store view))))in V1.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract V0 !dut_fit_uint_low !low_low in V1;last reflexivity.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite LT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V2. rewrite LT in T2.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V3. cbn[LoFirrtl.type_of_fexpr]in T3,V3. rewrite T1 T2 in T3,V3.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V1 V2 dut_fit_uint_low in V3.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in V4. rewrite ?T3 in V4.
 change(Store.acc 60845%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 60844%num(ActualRegisterLane.lane_store view))))in V4.
 rewrite V4 Extract V3 !dut_fit_uint_low !low_low;try reflexivity.
 all: repeat constructor.
Qed.
End ReferenceSLLActualArithmetic.
Module ReferenceSLLIActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_42398;lo_module_0_stmt_42399;lo_module_0_stmt_42400;lo_module_0_stmt_42402].
Definition positions : seq nat := [::42398;42399;42400;42402].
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
End ReferenceSLLIActualBindings.
Module ReferenceSLLIActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceSLLIActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceSLLIActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceSLLIActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceSLLIActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceSLLIActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceSLLIActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.
Definition calculate:=ReferenceSLLActualArithmetic.calculate.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 61422%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 52564%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_42398 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_42399 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_42400 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_42402 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 52564%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite ?RT in T0,V0.
 change(Store.acc 61423%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 52564%num(ActualRegisterLane.lane_store view))))in V0.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract dut_fit_uint_low low_low in V0;last reflexivity.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite LT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V1. rewrite LT in T1.
 rewrite LoExpressionFacts.value_binary in V2. cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite T1 T0 in T2,V2.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V1 V0 dut_fit_uint_low in V2.
 cbn[LoFirrtl.type_of_fexpr]in V3.
 change(Store.acc 61422%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 61421%num(ActualRegisterLane.lane_store view))))in V3.
 rewrite V3 Extract V2 !dut_fit_uint_low !low_low;try reflexivity.
 all:repeat constructor.
Qed.
End ReferenceSLLIActualArithmetic.
Module ReferenceCSLLIActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_48837;lo_module_0_stmt_48838;lo_module_0_stmt_48839;lo_module_0_stmt_48841].
Definition positions : seq nat := [::48837;48838;48839;48841].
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
End ReferenceCSLLIActualBindings.
Module ReferenceCSLLIActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceCSLLIActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceCSLLIActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceCSLLIActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceCSLLIActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceCSLLIActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceCSLLIActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.
Definition calculate:=ReferenceSLLActualArithmetic.calculate.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 55517%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 52566%num(ActualRegisterLane.lane_store view))(Store.acc 52564%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_48837 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_48838 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_48839 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_48841 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 52566%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 52564%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite ?RT in T0,V0.
 change(Store.acc 55518%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 52564%num(ActualRegisterLane.lane_store view))))in V0.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract dut_fit_uint_low low_low in V0;last reflexivity.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite LT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V1. rewrite LT in T1.
 rewrite LoExpressionFacts.value_binary in V2. cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite T1 T0 in T2,V2.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V1 V0 dut_fit_uint_low in V2.
 cbn[LoFirrtl.type_of_fexpr]in V3.
 change(Store.acc 55517%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 63 0(Store.acc 55516%num(ActualRegisterLane.lane_store view))))in V3.
 rewrite V3 Extract V2 !dut_fit_uint_low !low_low;try reflexivity.
 all:repeat constructor.
Qed.
End ReferenceCSLLIActualArithmetic.
Module ReferenceSRLActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_43422;lo_module_0_stmt_43423;lo_module_0_stmt_43424;lo_module_0_stmt_43425;lo_module_0_stmt_43427].
Definition positions : seq nat := [::43422;43423;43424;43425;43427].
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
End ReferenceSRLActualBindings.
Module ReferenceSRLActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceSRLActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceSRLActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceSRLActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceSRLActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceSRLActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceSRLActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.
Definition calculate left right:=low 64(LoFirrtl.ebinop_op Bdshr(Fuint 64)(Fuint 6)(low 64 left)(low 6 right)).
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 60372%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_43422 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_43423 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_43424 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_43425 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_43427 Logic.eq_refl Logic.eq_refl.
 have RT:=RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have LT:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite RT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V0. rewrite RT in T0.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite ?T0 in T1,V1.
 change(Store.acc 60373%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 60375%num(ActualRegisterLane.lane_store view))))in V1.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract V0 !dut_fit_uint_low !low_low in V1;last reflexivity.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite LT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V2. rewrite LT in T2.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V3. cbn[LoFirrtl.type_of_fexpr]in T3,V3. rewrite T1 T2 in T3,V3.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V1 V2 dut_fit_uint_low in V3.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in V4. rewrite ?T3 in V4.
 change(Store.acc 60372%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 60371%num(ActualRegisterLane.lane_store view)))in V4.
 rewrite V4 V3 !dut_fit_uint_low !low_low;try reflexivity.
 all: repeat constructor.
Qed.
End ReferenceSRLActualArithmetic.
Module ReferenceSRLIActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_42508;lo_module_0_stmt_42509;lo_module_0_stmt_42510;lo_module_0_stmt_42512].
Definition positions : seq nat := [::42508;42509;42510;42512].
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
End ReferenceSRLIActualBindings.
Module ReferenceSRLIActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceSRLIActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceSRLIActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceSRLIActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceSRLIActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceSRLIActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceSRLIActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.
Definition calculate:=ReferenceSRLActualArithmetic.calculate.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 61309%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 52564%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_42508 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_42509 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_42510 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_42512 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 52564%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite ?RT in T0,V0.
 change(Store.acc 61310%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 52564%num(ActualRegisterLane.lane_store view))))in V0.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract dut_fit_uint_low low_low in V0;last reflexivity.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite LT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V1. rewrite LT in T1.
 rewrite LoExpressionFacts.value_binary in V2. cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite T1 T0 in T2,V2.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V1 V0 dut_fit_uint_low in V2.
 cbn[LoFirrtl.type_of_fexpr]in V3. rewrite T2 in V3.
 change(Store.acc 61309%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 61308%num(ActualRegisterLane.lane_store view)))in V3.
 rewrite V3 V2 !dut_fit_uint_low !low_low;try reflexivity.
 all:repeat constructor.
Qed.
End ReferenceSRLIActualArithmetic.
Module ReferenceCSRLIActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_48954;lo_module_0_stmt_48987;lo_module_0_stmt_48988;lo_module_0_stmt_48990].
Definition positions : seq nat := [::48954;48987;48988;48990].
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
End ReferenceCSRLIActualBindings.
Module ReferenceCSRLIActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceCSRLIActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceCSRLIActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceCSRLIActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceCSRLIActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceCSRLIActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceCSRLIActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.
Definition calculate:=ReferenceSRLActualArithmetic.calculate.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 55366%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 55369%num(ActualRegisterLane.lane_store view))(Store.acc 52564%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_48954 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_48987 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_48988 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_48990 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 55369%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 52564%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite ?RT in T0,V0.
 change(Store.acc 55367%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 52564%num(ActualRegisterLane.lane_store view))))in V0.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract dut_fit_uint_low low_low in V0;last reflexivity.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite LT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V1. rewrite LT in T1.
 rewrite LoExpressionFacts.value_binary in V2. cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite T1 T0 in T2,V2.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V1 V0 dut_fit_uint_low in V2.
 cbn[LoFirrtl.type_of_fexpr]in V3. rewrite T2 in V3.
 change(Store.acc 55366%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 55365%num(ActualRegisterLane.lane_store view)))in V3.
 rewrite V3 V2 !dut_fit_uint_low !low_low;try reflexivity.
 all:repeat constructor.
Qed.
End ReferenceCSRLIActualArithmetic.
Module ReferenceSRAActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_43537;lo_module_0_stmt_43538;lo_module_0_stmt_43539;lo_module_0_stmt_43540;lo_module_0_stmt_43541;lo_module_0_stmt_43542;lo_module_0_stmt_43544].
Definition positions : seq nat := [::43537;43538;43539;43540;43541;43542;43544].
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
End ReferenceSRAActualBindings.
Module ReferenceSRAActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceSRAActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceSRAActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceSRAActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceSRAActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceSRAActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceSRAActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.

Definition calculate:=NutProof.SignedShift64Facts.SignedShift64Facts.calculate.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 60252%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_43537 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_43538 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_43539 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_43540 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_43541 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_43542 Logic.eq_refl Logic.eq_refl.
 have E6:=equation view 6 lo_module_0_stmt_43544 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 50550%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 have[T6 V6]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E6 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V0. rewrite LT in T0.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T0 in T1,V1.
 change(Store.acc 60255%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 60257%num(ActualRegisterLane.lane_store view)))in V1.
 rewrite V0 dut_fit_uint_low(NutProof.SignedShift64Facts.SignedShift64Facts.fit_signed64 _ (size_low _ _))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite RT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V2. rewrite RT in T2.
 cbn[LoFirrtl.type_of_fexpr]in T3,V3. rewrite ?T2 in T3,V3.
 change(Store.acc 60254%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 60256%num(ActualRegisterLane.lane_store view))))in V3.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract V2 !dut_fit_uint_low !low_low in V3;last reflexivity.
 rewrite LoExpressionFacts.value_binary in V4. cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T1 T3 in T4,V4.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V1 V3 in V4.
 change(Store.acc 60253%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(NutProof.SignedShift64Facts.SignedShift64Facts.native(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 50550%num(ActualRegisterLane.lane_store view))))in V4.
 rewrite NutProof.SignedShift64Facts.SignedShift64Facts.fit_native in V4.
 cbn[LoFirrtl.type_of_fexpr]in T5,V5. rewrite T4 in T5,V5.
 change(Store.acc 60251%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 60253%num(ActualRegisterLane.lane_store view)))in V5.
 cbn[LoFirrtl.type_of_fexpr]in V6. rewrite T5 in V6.
 change(Store.acc 60252%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 60251%num(ActualRegisterLane.lane_store view)))in V6.
 rewrite V6 V5 V4 !dut_fit_uint_low low_low;try reflexivity.
 all:repeat constructor.
Qed.
End ReferenceSRAActualArithmetic.
Module ReferenceSRAIActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_42618;lo_module_0_stmt_42619;lo_module_0_stmt_42620;lo_module_0_stmt_42621;lo_module_0_stmt_42622;lo_module_0_stmt_42624].
Definition positions : seq nat := [::42618;42619;42620;42621;42622;42624].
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
End ReferenceSRAIActualBindings.
Module ReferenceSRAIActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceSRAIActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceSRAIActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceSRAIActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceSRAIActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceSRAIActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceSRAIActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.

Definition calculate:=NutProof.SignedShift64Facts.SignedShift64Facts.calculate.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 61194%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 52564%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_42618 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_42619 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_42620 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_42621 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_42622 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_42624 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 30773%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 52564%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V0. rewrite LT in T0.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T0 in T1,V1.
 change(Store.acc 61197%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 61198%num(ActualRegisterLane.lane_store view)))in V1.
 rewrite V0 dut_fit_uint_low(NutProof.SignedShift64Facts.SignedShift64Facts.fit_signed64 _ (size_low _ _))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite ?RT in T2,V2.
 change(Store.acc 61196%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 52564%num(ActualRegisterLane.lane_store view))))in V2.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract dut_fit_uint_low low_low in V2;last reflexivity.
 rewrite LoExpressionFacts.value_binary in V3. cbn[LoFirrtl.type_of_fexpr]in T3,V3. rewrite T1 T2 in T3,V3.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V1 V2 in V3.
 change(Store.acc 61195%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(NutProof.SignedShift64Facts.SignedShift64Facts.native(Store.acc 30773%num(ActualRegisterLane.lane_store view))(Store.acc 52564%num(ActualRegisterLane.lane_store view))))in V3.
 rewrite NutProof.SignedShift64Facts.SignedShift64Facts.fit_native in V3.
 cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T3 in T4,V4.
 change(Store.acc 61193%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 61195%num(ActualRegisterLane.lane_store view)))in V4.
 cbn[LoFirrtl.type_of_fexpr]in V5. rewrite T4 in V5.
 change(Store.acc 61194%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 61193%num(ActualRegisterLane.lane_store view)))in V5.
 rewrite V5 V4 V3 !dut_fit_uint_low low_low;try reflexivity.
 all:repeat constructor.
Qed.
End ReferenceSRAIActualArithmetic.
Module ReferenceCSRAIActualBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_49135;lo_module_0_stmt_49136;lo_module_0_stmt_49137;lo_module_0_stmt_49138;lo_module_0_stmt_49139;lo_module_0_stmt_49141].
Definition positions : seq nat := [::49135;49136;49137;49138;49139;49141].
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
End ReferenceCSRAIActualBindings.
Module ReferenceCSRAIActualArithmetic.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size ReferenceCSRAIActualBindings.statements ->nth (@Sskip VarOrder.T) ReferenceCSRAIActualBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](ActualFlatEdgeView.view_types view)(ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply ReferenceCSRAIActualBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) ReferenceCSRAIActualBindings.statements n Bound). }
 have Tag:RFMultiply.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceCSRAIActualBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)ReferenceCSRAIActualBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.

Definition calculate:=NutProof.SignedShift64Facts.SignedShift64Facts.calculate.
Theorem actual_value {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 55211%num(ActualRegisterLane.lane_store view)=calculate(Store.acc 55216%num(ActualRegisterLane.lane_store view))(Store.acc 52564%num(ActualRegisterLane.lane_store view)).
Proof.
 have E0:=equation view 0 lo_module_0_stmt_49135 Logic.eq_refl Logic.eq_refl.
 have E1:=equation view 1 lo_module_0_stmt_49136 Logic.eq_refl Logic.eq_refl.
 have E2:=equation view 2 lo_module_0_stmt_49137 Logic.eq_refl Logic.eq_refl.
 have E3:=equation view 3 lo_module_0_stmt_49138 Logic.eq_refl Logic.eq_refl.
 have E4:=equation view 4 lo_module_0_stmt_49139 Logic.eq_refl Logic.eq_refl.
 have E5:=equation view 5 lo_module_0_stmt_49141 Logic.eq_refl Logic.eq_refl.
 have LT:=RFShift64.wide_type view 55216%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have RT:=RFShift64.wide_type view 52564%num ltac:(cbn[RFShift64.sources List.In];tauto).
 have[T0 V0]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E0 Logic.eq_refl.
 have[T1 V1]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E1 Logic.eq_refl.
 have[T2 V2]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E2 Logic.eq_refl.
 have[T3 V3]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E3 Logic.eq_refl.
 have[T4 V4]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E4 Logic.eq_refl.
 have[T5 V5]:=dut_add64_node_legacy_value _ _ _ _ _ _ _ E5 Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T0,V0. rewrite LT ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in V0. rewrite LT in T0.
 cbn[LoFirrtl.type_of_fexpr]in T1,V1. rewrite T0 in T1,V1.
 change(Store.acc 55214%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(Store.acc 55215%num(ActualRegisterLane.lane_store view)))in V1.
 rewrite V0 dut_fit_uint_low(NutProof.SignedShift64Facts.SignedShift64Facts.fit_signed64 _ (size_low _ _))in V1.
 cbn[LoFirrtl.type_of_fexpr]in T2,V2. rewrite ?RT in T2,V2.
 change(Store.acc 55213%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 6)(extract 5 0(Store.acc 52564%num(ActualRegisterLane.lane_store view))))in V2.
 have Extract:forall n word,extract n 0 word=low n.+1 word by move=>n word;rewrite -(@low_as_extract n.+1 word Logic.eq_refl).
 rewrite Extract dut_fit_uint_low low_low in V2;last reflexivity.
 rewrite LoExpressionFacts.value_binary in V3. cbn[LoFirrtl.type_of_fexpr]in T3,V3. rewrite T1 T2 in T3,V3.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref V1 V2 in V3.
 change(Store.acc 55212%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fsint 64)(NutProof.SignedShift64Facts.SignedShift64Facts.native(Store.acc 55216%num(ActualRegisterLane.lane_store view))(Store.acc 52564%num(ActualRegisterLane.lane_store view))))in V3.
 rewrite NutProof.SignedShift64Facts.SignedShift64Facts.fit_native in V3.
 cbn[LoFirrtl.type_of_fexpr]in T4,V4. rewrite T3 in T4,V4.
 change(Store.acc 55210%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 55212%num(ActualRegisterLane.lane_store view)))in V4.
 cbn[LoFirrtl.type_of_fexpr]in V5. rewrite T4 in V5.
 change(Store.acc 55211%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 55210%num(ActualRegisterLane.lane_store view)))in V5.
 rewrite V5 V4 V3 !dut_fit_uint_low low_low;try reflexivity.
 all:repeat constructor.
Qed.
End ReferenceCSRAIActualArithmetic.
Print Assumptions ReferenceCSRAIActualArithmetic.actual_value.
