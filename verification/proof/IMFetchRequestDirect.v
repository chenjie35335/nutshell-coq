From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require DUTSoftwareCSRIMStrictRun DUTSoftwareCSRBindings ReferenceMemoryZeroStoreValues MscratchWriteOwnerSignal ImmediatePayloadNodeSemantics FetchRequestHandshakeControl.
Module IMFetchRequestDirect.













Definition positions := [::21403;21841;56336;63935;65021;58859;58860;58864;58865;58866;58867;58868;58888].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21403;lo_module_0_stmt_21841;lo_module_0_stmt_56336;lo_module_0_stmt_63935;lo_module_0_stmt_65021;lo_module_0_stmt_58859;lo_module_0_stmt_58860;lo_module_0_stmt_58864;lo_module_0_stmt_58865;lo_module_0_stmt_58866;lo_module_0_stmt_58867;lo_module_0_stmt_58868;lo_module_0_stmt_58888].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun n => n < size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) statements = true.
Proof. vm_compute. reflexivity. Qed.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Member).
Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter Member).
Qed.
Print Assumptions pending.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply pending;cbn[statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
(* This local premise is proved below from the actual initialized IM history.
   Privilege is arbitrary: a zero satp mode disables translation in all modes. *)
Lemma zero_satp_direct:
 Store.acc 41867%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64 ->
 Store.acc 5851%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Satp.
 have Z41867:is_zero(Store.acc 41867%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite Satp;exact(zeros_is_zero 64).
 have Z41676:=NutProof.ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.connection_zero view 41676%num 41867%num Z41867 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41676%num(@Eref VarOrder.T 41867%num)ltac:(member)).
 have Z8157:=NutProof.ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.connection_zero view 8157%num 41676%num Z41676 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 8157%num(@Eref VarOrder.T 41676%num)ltac:(member)).
 have Z1755:=NutProof.ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.connection_zero view 1755%num 8157%num Z8157 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 1755%num(@Eref VarOrder.T 8157%num)ltac:(member)).
 have Z66:=NutProof.ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.ref_zero view 66%num 1755%num Z1755 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 66%num(@Eref VarOrder.T 1755%num)ltac:(member)).
 have Z160:=NutProof.ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.connection_zero view 160%num 66%num Z66 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 160%num(@Eref VarOrder.T 66%num)ltac:(member)).
 have Z5744:=NutProof.ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.ref_zero view 5744%num 160%num Z160 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5744%num(@Eref VarOrder.T 160%num)ltac:(member)).
 have Z5870:=NutProof.ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.ref_zero view 5870%num 5744%num Z5744 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5870%num(@Eref VarOrder.T 5744%num)ltac:(member)).

 have[T5869 V5869]:=ImmediatePayloadNodeSemantics.ImmediatePayloadNodeSemantics.extract_node choices phase[::]_ _ 5869%num 5870%num 63 60
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5869%num(@Eprim_unop VarOrder.T(Uextr 63 60)(@Eref VarOrder.T 5870%num))ltac:(member)).
 change(TE.vtyp 5869%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4)in T5869.
 have Z5869:is_zero(Store.acc 5869%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite V5869(is_zero_zeros Z5870). by rewrite /extract low_zeros high_zeros zeros_is_zero. }
 have[T5868 V5868]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5868%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5868%num(@Eref VarOrder.T 5869%num)ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T5868. rewrite T5869 in T5868.
 have Z5868:=NutProof.ReferenceMemoryZeroStoreValues.ReferenceMemoryZeroStoreValues.ref_zero view 5868%num 5869%num Z5869
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5868%num(@Eref VarOrder.T 5869%num)ltac:(member)).
 have S5868:size(Store.acc 5868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 4.
 { cbn[LoFirrtl.type_of_fexpr]in V5868. rewrite T5869 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in V5868. by rewrite V5868 size_low. }
 have Zero5868:Store.acc 5868%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 4 by rewrite(is_zero_zeros Z5868)S5868.
 have[T5867 V5867]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5867%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5867%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 5868%num)(@Econst VarOrder.T(Fuint 4)[::false;false;false;true]))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 5867%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T5867.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V5867.
 cbn[LoFirrtl.type_of_fexpr]in V5867. rewrite T5868 Zero5868 in V5867.
 change(Store.acc 5867%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in V5867.
 have Z5867:is_zero(Store.acc 5867%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true by rewrite V5867.
 have Z5845:=NutProof.MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 5845%num 5867%num 5866%num ltac:(member)Z5867.
 have[T5866 _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5866%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5866%num(@Eprim_binop VarOrder.T(Bcomp Blt)(@Eref VarOrder.T 168%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))ltac:(member))Logic.eq_refl.
 change(TE.vtyp 5866%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T5866.
 have[T5845 V5845]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5845%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5845%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 5867%num)(@Eref VarOrder.T 5866%num))ltac:(member))Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in T5845. rewrite T5867 T5866 in T5845.
 have S5845:size(Store.acc 5845%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
 { cbn[LoFirrtl.type_of_fexpr]in V5845. rewrite T5867 T5866 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in V5845. by rewrite V5845 size_low. }
 have Zero5845:Store.acc 5845%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 1 by rewrite(is_zero_zeros Z5845)S5845.
 have[_ V5851]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 5851%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5851%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 5845%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member))Logic.eq_refl.
 rewrite value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in V5851.
 cbn[LoFirrtl.type_of_fexpr]in V5851. rewrite T5845 Zero5845 in V5851.
 exact V5851.
Qed.
End Actual.
Theorem actual_direct choices reset_sample initial whole:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 forall current records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 Store.acc 5851%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::true].
Proof.
 move=>Init Domain current records Execution.
 exact(zero_satp_direct(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)(NutProof.DUTSoftwareCSRIMStrictRun.DUTSoftwareCSRIMStrictRun.actual_zero choices reset_sample initial whole Init Domain current records Execution NutProof.DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.Satp)).
Qed.
Theorem actual_cache_capture_accepted choices reset_sample initial whole:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 forall current records,NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 5630%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->
 Store.acc 46593%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::true] /\
 Store.acc 46719%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::true].
Proof.
 move=>Init Domain current records Execution Capture.
 apply(FetchRequestHandshakeControl.FetchRequestHandshakeControl.direct_cache_write_accepted(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current));last exact Capture.
 by rewrite(actual_direct choices reset_sample initial whole Init Domain current records Execution).
Qed.
Print Assumptions actual_direct.
Print Assumptions actual_cache_capture_accepted.
End IMFetchRequestDirect.
