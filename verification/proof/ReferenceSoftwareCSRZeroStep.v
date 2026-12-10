From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel ActualRegisterLane LoExpressionFacts.
From NutProof Require ReferenceSoftwareCSRBindings ReferenceMemoryZeroWriteValues ReferenceFrontendIMCSRChoice FrontendIMInstructionDomain MisaNonCSRReferenceStep RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerZero.
Module ReferenceSoftwareCSRZeroStep.
Module B:=ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.
Module K:=DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Z:=ReferenceMemoryZeroWriteValues.ReferenceMemoryZeroWriteValues.
Module W:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Theorem initial_zero choices inputs states k:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]inputs true=Some states ->
 exists state,C.state_at[::]states=Some state /\Store.acc(B.reg k)(C.current_values state)=zeros 64 /\Store.acc(B.reg k)(C.next_registers state)=zeros 64.
Proof.
 move=>Run. exact(RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1[::lo_module_0]0%num[::][::]inputs states lo_module_0_ports lo_module_0_stmts(B.reg k)64 8903%num(B.decl_prefix k)(B.decl_suffix k)(erefl _)(B.decl_split k)(B.decl_after k)(B.pending_frame k)Run).
Qed.
Theorem first_zero choices reset_inputs initial phase inputs states(view:V.edge_view choices phase initial inputs states)k:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_inputs true=Some initial ->Store.acc(B.reg k)(A.lane_store view)=zeros 64.
Proof.
 move=>Initialize. have[state[Root[_ Next]]]:=initial_zero choices reset_inputs initial k Initialize.
 have Carry:=A.lane_current_carry view(B.reg k)64 8903%num(B.decl_prefix k)(B.decl_suffix k)state Root(B.decl_split k)(B.decl_after k)(B.pending_frame k).
 by rewrite Carry Next.
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Theorem combinational_zero k:
 is_zero(Store.acc(B.reg k)(A.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(A.lane_store view))=false ->D.im_word(Store.acc 9773%num(A.lane_store view))) ->
 is_zero(Store.acc(B.alias k)(A.lane_store view))=true /\is_zero(Store.acc(B.output k)(A.lane_store view))=true /\is_zero(Store.acc(B.seed k)(A.lane_store view))=true.
Proof.
 move=>Current IM. destruct k;cbn[B.reg B.alias B.output B.seed]in Current|-*.
 - have ZWire:=Z.connection_zero view 9650%num 9649%num Current (V.view_connections view 9650%num (@Eref VarOrder.T (9649%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14638%num 9650%num ZWire (V.view_nodes view 14638%num (@Eref VarOrder.T (9650%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14560%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14560%num 9772%num 14639%num 14638%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14560%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14639%num)) (@Eref VarOrder.T (14638%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19007:=Z.mux_zero view 19007%num 19917%num 19925%num 14638%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 19007%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19925%num)) (@Eref VarOrder.T (14638%num))) ltac:(member)).
       have Z18081:=Z.mux_zero view 18081%num 18992%num 19008%num 19007%num ltac:(rewrite C18992;exact Z19007)(V.view_nodes view 18081%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19008%num)) (@Eref VarOrder.T (19007%num))) ltac:(member)).
       have Z17148:=Z.mux_zero view 17148%num 18066%num 18082%num 18081%num ltac:(rewrite C18066;exact Z18081)(V.view_nodes view 17148%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18082%num)) (@Eref VarOrder.T (18081%num))) ltac:(member)).
       have Z16222:=Z.mux_zero view 16222%num 17133%num 17149%num 17148%num ltac:(rewrite C17133;exact Z17148)(V.view_nodes view 16222%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17149%num)) (@Eref VarOrder.T (17148%num))) ltac:(member)).
       have Z15291:=Z.mux_zero view 15291%num 16207%num 16223%num 16222%num ltac:(rewrite C16207;exact Z16222)(V.view_nodes view 15291%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16223%num)) (@Eref VarOrder.T (16222%num))) ltac:(member)).
       have Z14639:=Z.mux_zero view 14639%num 15276%num 15292%num 15291%num ltac:(rewrite C15276;exact Z15291)(V.view_nodes view 14639%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15292%num)) (@Eref VarOrder.T (15291%num))) ltac:(member)).
       exact(Z.mux_zero view 14560%num 9772%num 14639%num 14638%num ltac:(rewrite Valid;exact Z14639)(V.view_nodes view 14560%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14639%num)) (@Eref VarOrder.T (14638%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10181%num 14560%num ZRoot (V.view_nodes view 10181%num (@Eref VarOrder.T (14560%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9800%num 10181%num ZStage (V.view_connections view 9800%num (@Eref VarOrder.T (10181%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 8945%num 9800%num ZAlias (V.view_connections view 8945%num (@Eref VarOrder.T (9800%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10124%num _ (V.view_nodes view 10124%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10124%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9801%num 10124%num ZConst (V.view_nodes view 9801%num (@Eref VarOrder.T (10124%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
 - have ZWire:=Z.connection_zero view 9652%num 9651%num Current (V.view_connections view 9652%num (@Eref VarOrder.T (9651%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14640%num 9652%num ZWire (V.view_nodes view 14640%num (@Eref VarOrder.T (9652%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14561%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14561%num 9772%num 14641%num 14640%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14561%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14641%num)) (@Eref VarOrder.T (14640%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19009:=Z.mux_zero view 19009%num 19917%num 19926%num 14640%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 19009%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19926%num)) (@Eref VarOrder.T (14640%num))) ltac:(member)).
       have Z18083:=Z.mux_zero view 18083%num 18992%num 19010%num 19009%num ltac:(rewrite C18992;exact Z19009)(V.view_nodes view 18083%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19010%num)) (@Eref VarOrder.T (19009%num))) ltac:(member)).
       have Z17150:=Z.mux_zero view 17150%num 18066%num 18084%num 18083%num ltac:(rewrite C18066;exact Z18083)(V.view_nodes view 17150%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18084%num)) (@Eref VarOrder.T (18083%num))) ltac:(member)).
       have Z16224:=Z.mux_zero view 16224%num 17133%num 17151%num 17150%num ltac:(rewrite C17133;exact Z17150)(V.view_nodes view 16224%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17151%num)) (@Eref VarOrder.T (17150%num))) ltac:(member)).
       have Z15293:=Z.mux_zero view 15293%num 16207%num 16225%num 16224%num ltac:(rewrite C16207;exact Z16224)(V.view_nodes view 15293%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16225%num)) (@Eref VarOrder.T (16224%num))) ltac:(member)).
       have Z14641:=Z.mux_zero view 14641%num 15276%num 15294%num 15293%num ltac:(rewrite C15276;exact Z15293)(V.view_nodes view 14641%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15294%num)) (@Eref VarOrder.T (15293%num))) ltac:(member)).
       exact(Z.mux_zero view 14561%num 9772%num 14641%num 14640%num ltac:(rewrite Valid;exact Z14641)(V.view_nodes view 14561%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14641%num)) (@Eref VarOrder.T (14640%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10182%num 14561%num ZRoot (V.view_nodes view 10182%num (@Eref VarOrder.T (14561%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9802%num 10182%num ZStage (V.view_connections view 9802%num (@Eref VarOrder.T (10182%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 8948%num 9802%num ZAlias (V.view_connections view 8948%num (@Eref VarOrder.T (9802%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10125%num _ (V.view_nodes view 10125%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10125%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9803%num 10125%num ZConst (V.view_nodes view 9803%num (@Eref VarOrder.T (10125%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
 - have ZWire:=Z.connection_zero view 9672%num 9671%num Current (V.view_connections view 9672%num (@Eref VarOrder.T (9671%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14652%num 9672%num ZWire (V.view_nodes view 14652%num (@Eref VarOrder.T (9672%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14567%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14567%num 9772%num 14653%num 14652%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14567%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14653%num)) (@Eref VarOrder.T (14652%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19027:=Z.mux_zero view 19027%num 19917%num 19936%num 14652%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 19027%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19936%num)) (@Eref VarOrder.T (14652%num))) ltac:(member)).
       have Z18101:=Z.mux_zero view 18101%num 18992%num 19028%num 19027%num ltac:(rewrite C18992;exact Z19027)(V.view_nodes view 18101%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19028%num)) (@Eref VarOrder.T (19027%num))) ltac:(member)).
       have Z17168:=Z.mux_zero view 17168%num 18066%num 18102%num 18101%num ltac:(rewrite C18066;exact Z18101)(V.view_nodes view 17168%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18102%num)) (@Eref VarOrder.T (18101%num))) ltac:(member)).
       have Z16242:=Z.mux_zero view 16242%num 17133%num 17169%num 17168%num ltac:(rewrite C17133;exact Z17168)(V.view_nodes view 16242%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17169%num)) (@Eref VarOrder.T (17168%num))) ltac:(member)).
       have Z15311:=Z.mux_zero view 15311%num 16207%num 16243%num 16242%num ltac:(rewrite C16207;exact Z16242)(V.view_nodes view 15311%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16243%num)) (@Eref VarOrder.T (16242%num))) ltac:(member)).
       have Z14653:=Z.mux_zero view 14653%num 15276%num 15312%num 15311%num ltac:(rewrite C15276;exact Z15311)(V.view_nodes view 14653%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15312%num)) (@Eref VarOrder.T (15311%num))) ltac:(member)).
       exact(Z.mux_zero view 14567%num 9772%num 14653%num 14652%num ltac:(rewrite Valid;exact Z14653)(V.view_nodes view 14567%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14653%num)) (@Eref VarOrder.T (14652%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10192%num 14567%num ZRoot (V.view_nodes view 10192%num (@Eref VarOrder.T (14567%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9822%num 10192%num ZStage (V.view_connections view 9822%num (@Eref VarOrder.T (10192%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 8954%num 9822%num ZAlias (V.view_connections view 8954%num (@Eref VarOrder.T (9822%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10135%num _ (V.view_nodes view 10135%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10135%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9823%num 10135%num ZConst (V.view_nodes view 9823%num (@Eref VarOrder.T (10135%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
 - have ZWire:=Z.connection_zero view 9658%num 9657%num Current (V.view_connections view 9658%num (@Eref VarOrder.T (9657%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14644%num 9658%num ZWire (V.view_nodes view 14644%num (@Eref VarOrder.T (9658%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14563%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14563%num 9772%num 14645%num 14644%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14563%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14645%num)) (@Eref VarOrder.T (14644%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19013:=Z.mux_zero view 19013%num 19917%num 19928%num 14644%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 19013%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19928%num)) (@Eref VarOrder.T (14644%num))) ltac:(member)).
       have Z18087:=Z.mux_zero view 18087%num 18992%num 19014%num 19013%num ltac:(rewrite C18992;exact Z19013)(V.view_nodes view 18087%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19014%num)) (@Eref VarOrder.T (19013%num))) ltac:(member)).
       have Z17154:=Z.mux_zero view 17154%num 18066%num 18088%num 18087%num ltac:(rewrite C18066;exact Z18087)(V.view_nodes view 17154%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18088%num)) (@Eref VarOrder.T (18087%num))) ltac:(member)).
       have Z16228:=Z.mux_zero view 16228%num 17133%num 17155%num 17154%num ltac:(rewrite C17133;exact Z17154)(V.view_nodes view 16228%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17155%num)) (@Eref VarOrder.T (17154%num))) ltac:(member)).
       have Z15297:=Z.mux_zero view 15297%num 16207%num 16229%num 16228%num ltac:(rewrite C16207;exact Z16228)(V.view_nodes view 15297%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16229%num)) (@Eref VarOrder.T (16228%num))) ltac:(member)).
       have Z14645:=Z.mux_zero view 14645%num 15276%num 15298%num 15297%num ltac:(rewrite C15276;exact Z15297)(V.view_nodes view 14645%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15298%num)) (@Eref VarOrder.T (15297%num))) ltac:(member)).
       exact(Z.mux_zero view 14563%num 9772%num 14645%num 14644%num ltac:(rewrite Valid;exact Z14645)(V.view_nodes view 14563%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14645%num)) (@Eref VarOrder.T (14644%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10185%num 14563%num ZRoot (V.view_nodes view 10185%num (@Eref VarOrder.T (14563%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9808%num 10185%num ZStage (V.view_connections view 9808%num (@Eref VarOrder.T (10185%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 8966%num 9808%num ZAlias (V.view_connections view 8966%num (@Eref VarOrder.T (9808%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10128%num _ (V.view_nodes view 10128%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10128%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9809%num 10128%num ZConst (V.view_nodes view 9809%num (@Eref VarOrder.T (10128%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
 - have ZWire:=Z.connection_zero view 9662%num 9661%num Current (V.view_connections view 9662%num (@Eref VarOrder.T (9661%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14646%num 9662%num ZWire (V.view_nodes view 14646%num (@Eref VarOrder.T (9662%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14564%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14564%num 9772%num 14647%num 14646%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14564%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14647%num)) (@Eref VarOrder.T (14646%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19017:=Z.mux_zero view 19017%num 19917%num 19930%num 14646%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 19017%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19930%num)) (@Eref VarOrder.T (14646%num))) ltac:(member)).
       have Z18091:=Z.mux_zero view 18091%num 18992%num 19018%num 19017%num ltac:(rewrite C18992;exact Z19017)(V.view_nodes view 18091%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19018%num)) (@Eref VarOrder.T (19017%num))) ltac:(member)).
       have Z17158:=Z.mux_zero view 17158%num 18066%num 18092%num 18091%num ltac:(rewrite C18066;exact Z18091)(V.view_nodes view 17158%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18092%num)) (@Eref VarOrder.T (18091%num))) ltac:(member)).
       have Z16232:=Z.mux_zero view 16232%num 17133%num 17159%num 17158%num ltac:(rewrite C17133;exact Z17158)(V.view_nodes view 16232%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17159%num)) (@Eref VarOrder.T (17158%num))) ltac:(member)).
       have Z15301:=Z.mux_zero view 15301%num 16207%num 16233%num 16232%num ltac:(rewrite C16207;exact Z16232)(V.view_nodes view 15301%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16233%num)) (@Eref VarOrder.T (16232%num))) ltac:(member)).
       have Z14647:=Z.mux_zero view 14647%num 15276%num 15302%num 15301%num ltac:(rewrite C15276;exact Z15301)(V.view_nodes view 14647%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15302%num)) (@Eref VarOrder.T (15301%num))) ltac:(member)).
       exact(Z.mux_zero view 14564%num 9772%num 14647%num 14646%num ltac:(rewrite Valid;exact Z14647)(V.view_nodes view 14564%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14647%num)) (@Eref VarOrder.T (14646%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10187%num 14564%num ZRoot (V.view_nodes view 10187%num (@Eref VarOrder.T (14564%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9812%num 10187%num ZStage (V.view_connections view 9812%num (@Eref VarOrder.T (10187%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 8972%num 9812%num ZAlias (V.view_connections view 8972%num (@Eref VarOrder.T (9812%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10130%num _ (V.view_nodes view 10130%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10130%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9813%num 10130%num ZConst (V.view_nodes view 9813%num (@Eref VarOrder.T (10130%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
 - have ZWire:=Z.connection_zero view 9676%num 9675%num Current (V.view_connections view 9676%num (@Eref VarOrder.T (9675%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14648%num 9676%num ZWire (V.view_nodes view 14648%num (@Eref VarOrder.T (9676%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14569%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14569%num 9772%num 14649%num 14648%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14569%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14649%num)) (@Eref VarOrder.T (14648%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19019:=Z.mux_zero view 19019%num 19917%num 19931%num 14648%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 19019%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19931%num)) (@Eref VarOrder.T (14648%num))) ltac:(member)).
       have Z18093:=Z.mux_zero view 18093%num 18992%num 19020%num 19019%num ltac:(rewrite C18992;exact Z19019)(V.view_nodes view 18093%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19020%num)) (@Eref VarOrder.T (19019%num))) ltac:(member)).
       have Z17160:=Z.mux_zero view 17160%num 18066%num 18094%num 18093%num ltac:(rewrite C18066;exact Z18093)(V.view_nodes view 17160%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18094%num)) (@Eref VarOrder.T (18093%num))) ltac:(member)).
       have Z16234:=Z.mux_zero view 16234%num 17133%num 17161%num 17160%num ltac:(rewrite C17133;exact Z17160)(V.view_nodes view 16234%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17161%num)) (@Eref VarOrder.T (17160%num))) ltac:(member)).
       have Z15303:=Z.mux_zero view 15303%num 16207%num 16235%num 16234%num ltac:(rewrite C16207;exact Z16234)(V.view_nodes view 15303%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16235%num)) (@Eref VarOrder.T (16234%num))) ltac:(member)).
       have Z14649:=Z.mux_zero view 14649%num 15276%num 15304%num 15303%num ltac:(rewrite C15276;exact Z15303)(V.view_nodes view 14649%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15304%num)) (@Eref VarOrder.T (15303%num))) ltac:(member)).
       exact(Z.mux_zero view 14569%num 9772%num 14649%num 14648%num ltac:(rewrite Valid;exact Z14649)(V.view_nodes view 14569%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14649%num)) (@Eref VarOrder.T (14648%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10194%num 14569%num ZRoot (V.view_nodes view 10194%num (@Eref VarOrder.T (14569%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9826%num 10194%num ZStage (V.view_connections view 9826%num (@Eref VarOrder.T (10194%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 8975%num 9826%num ZAlias (V.view_connections view 8975%num (@Eref VarOrder.T (9826%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10137%num _ (V.view_nodes view 10137%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10137%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9827%num 10137%num ZConst (V.view_nodes view 9827%num (@Eref VarOrder.T (10137%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
 - have ZWire:=Z.connection_zero view 9678%num 9677%num Current (V.view_connections view 9678%num (@Eref VarOrder.T (9677%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14650%num 9678%num ZWire (V.view_nodes view 14650%num (@Eref VarOrder.T (9678%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14570%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14570%num 9772%num 14651%num 14650%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14570%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14651%num)) (@Eref VarOrder.T (14650%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19021:=Z.mux_zero view 19021%num 19917%num 19932%num 14650%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 19021%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19932%num)) (@Eref VarOrder.T (14650%num))) ltac:(member)).
       have Z18095:=Z.mux_zero view 18095%num 18992%num 19022%num 19021%num ltac:(rewrite C18992;exact Z19021)(V.view_nodes view 18095%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19022%num)) (@Eref VarOrder.T (19021%num))) ltac:(member)).
       have Z17162:=Z.mux_zero view 17162%num 18066%num 18096%num 18095%num ltac:(rewrite C18066;exact Z18095)(V.view_nodes view 17162%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18096%num)) (@Eref VarOrder.T (18095%num))) ltac:(member)).
       have Z16236:=Z.mux_zero view 16236%num 17133%num 17163%num 17162%num ltac:(rewrite C17133;exact Z17162)(V.view_nodes view 16236%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17163%num)) (@Eref VarOrder.T (17162%num))) ltac:(member)).
       have Z15305:=Z.mux_zero view 15305%num 16207%num 16237%num 16236%num ltac:(rewrite C16207;exact Z16236)(V.view_nodes view 15305%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16237%num)) (@Eref VarOrder.T (16236%num))) ltac:(member)).
       have Z14651:=Z.mux_zero view 14651%num 15276%num 15306%num 15305%num ltac:(rewrite C15276;exact Z15305)(V.view_nodes view 14651%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15306%num)) (@Eref VarOrder.T (15305%num))) ltac:(member)).
       exact(Z.mux_zero view 14570%num 9772%num 14651%num 14650%num ltac:(rewrite Valid;exact Z14651)(V.view_nodes view 14570%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14651%num)) (@Eref VarOrder.T (14650%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10195%num 14570%num ZRoot (V.view_nodes view 10195%num (@Eref VarOrder.T (14570%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9828%num 10195%num ZStage (V.view_connections view 9828%num (@Eref VarOrder.T (10195%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 8978%num 9828%num ZAlias (V.view_connections view 8978%num (@Eref VarOrder.T (9828%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10138%num _ (V.view_nodes view 10138%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10138%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9829%num 10138%num ZConst (V.view_nodes view 9829%num (@Eref VarOrder.T (10138%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
 - have ZWire:=Z.connection_zero view 9680%num 9679%num Current (V.view_connections view 9680%num (@Eref VarOrder.T (9679%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14656%num 9680%num ZWire (V.view_nodes view 14656%num (@Eref VarOrder.T (9680%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14571%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14571%num 9772%num 14657%num 14656%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14571%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14657%num)) (@Eref VarOrder.T (14656%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19031:=Z.mux_zero view 19031%num 19917%num 19938%num 14656%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 19031%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19938%num)) (@Eref VarOrder.T (14656%num))) ltac:(member)).
       have Z18105:=Z.mux_zero view 18105%num 18992%num 19032%num 19031%num ltac:(rewrite C18992;exact Z19031)(V.view_nodes view 18105%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19032%num)) (@Eref VarOrder.T (19031%num))) ltac:(member)).
       have Z17172:=Z.mux_zero view 17172%num 18066%num 18106%num 18105%num ltac:(rewrite C18066;exact Z18105)(V.view_nodes view 17172%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18106%num)) (@Eref VarOrder.T (18105%num))) ltac:(member)).
       have Z16246:=Z.mux_zero view 16246%num 17133%num 17173%num 17172%num ltac:(rewrite C17133;exact Z17172)(V.view_nodes view 16246%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17173%num)) (@Eref VarOrder.T (17172%num))) ltac:(member)).
       have Z15315:=Z.mux_zero view 15315%num 16207%num 16247%num 16246%num ltac:(rewrite C16207;exact Z16246)(V.view_nodes view 15315%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16247%num)) (@Eref VarOrder.T (16246%num))) ltac:(member)).
       have Z14657:=Z.mux_zero view 14657%num 15276%num 15316%num 15315%num ltac:(rewrite C15276;exact Z15315)(V.view_nodes view 14657%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15316%num)) (@Eref VarOrder.T (15315%num))) ltac:(member)).
       exact(Z.mux_zero view 14571%num 9772%num 14657%num 14656%num ltac:(rewrite Valid;exact Z14657)(V.view_nodes view 14571%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14657%num)) (@Eref VarOrder.T (14656%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10196%num 14571%num ZRoot (V.view_nodes view 10196%num (@Eref VarOrder.T (14571%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9830%num 10196%num ZStage (V.view_connections view 9830%num (@Eref VarOrder.T (10196%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 8994%num 9830%num ZAlias (V.view_connections view 8994%num (@Eref VarOrder.T (9830%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10139%num _ (V.view_nodes view 10139%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10139%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9831%num 10139%num ZConst (V.view_nodes view 9831%num (@Eref VarOrder.T (10139%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
 - have ZWire:=Z.connection_zero view 9682%num 9681%num Current (V.view_connections view 9682%num (@Eref VarOrder.T (9681%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14658%num 9682%num ZWire (V.view_nodes view 14658%num (@Eref VarOrder.T (9682%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14572%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14572%num 9772%num 14659%num 14658%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14572%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14659%num)) (@Eref VarOrder.T (14658%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19033:=Z.mux_zero view 19033%num 19917%num 19939%num 14658%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 19033%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19939%num)) (@Eref VarOrder.T (14658%num))) ltac:(member)).
       have Z18107:=Z.mux_zero view 18107%num 18992%num 19034%num 19033%num ltac:(rewrite C18992;exact Z19033)(V.view_nodes view 18107%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19034%num)) (@Eref VarOrder.T (19033%num))) ltac:(member)).
       have Z17174:=Z.mux_zero view 17174%num 18066%num 18108%num 18107%num ltac:(rewrite C18066;exact Z18107)(V.view_nodes view 17174%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18108%num)) (@Eref VarOrder.T (18107%num))) ltac:(member)).
       have Z16248:=Z.mux_zero view 16248%num 17133%num 17175%num 17174%num ltac:(rewrite C17133;exact Z17174)(V.view_nodes view 16248%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17175%num)) (@Eref VarOrder.T (17174%num))) ltac:(member)).
       have Z15317:=Z.mux_zero view 15317%num 16207%num 16249%num 16248%num ltac:(rewrite C16207;exact Z16248)(V.view_nodes view 15317%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16249%num)) (@Eref VarOrder.T (16248%num))) ltac:(member)).
       have Z14659:=Z.mux_zero view 14659%num 15276%num 15318%num 15317%num ltac:(rewrite C15276;exact Z15317)(V.view_nodes view 14659%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15318%num)) (@Eref VarOrder.T (15317%num))) ltac:(member)).
       exact(Z.mux_zero view 14572%num 9772%num 14659%num 14658%num ltac:(rewrite Valid;exact Z14659)(V.view_nodes view 14572%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14659%num)) (@Eref VarOrder.T (14658%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10197%num 14572%num ZRoot (V.view_nodes view 10197%num (@Eref VarOrder.T (14572%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9832%num 10197%num ZStage (V.view_connections view 9832%num (@Eref VarOrder.T (10197%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 8997%num 9832%num ZAlias (V.view_connections view 8997%num (@Eref VarOrder.T (9832%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10140%num _ (V.view_nodes view 10140%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10140%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9833%num 10140%num ZConst (V.view_nodes view 9833%num (@Eref VarOrder.T (10140%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
 - have ZWire:=Z.connection_zero view 9684%num 9683%num Current (V.view_connections view 9684%num (@Eref VarOrder.T (9683%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14660%num 9684%num ZWire (V.view_nodes view 14660%num (@Eref VarOrder.T (9684%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14573%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14573%num 9772%num 14661%num 14660%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14573%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14661%num)) (@Eref VarOrder.T (14660%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19035:=Z.mux_zero view 19035%num 19917%num 19940%num 14660%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 19035%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19940%num)) (@Eref VarOrder.T (14660%num))) ltac:(member)).
       have Z18109:=Z.mux_zero view 18109%num 18992%num 19036%num 19035%num ltac:(rewrite C18992;exact Z19035)(V.view_nodes view 18109%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19036%num)) (@Eref VarOrder.T (19035%num))) ltac:(member)).
       have Z17176:=Z.mux_zero view 17176%num 18066%num 18110%num 18109%num ltac:(rewrite C18066;exact Z18109)(V.view_nodes view 17176%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18110%num)) (@Eref VarOrder.T (18109%num))) ltac:(member)).
       have Z16250:=Z.mux_zero view 16250%num 17133%num 17177%num 17176%num ltac:(rewrite C17133;exact Z17176)(V.view_nodes view 16250%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17177%num)) (@Eref VarOrder.T (17176%num))) ltac:(member)).
       have Z15319:=Z.mux_zero view 15319%num 16207%num 16251%num 16250%num ltac:(rewrite C16207;exact Z16250)(V.view_nodes view 15319%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16251%num)) (@Eref VarOrder.T (16250%num))) ltac:(member)).
       have Z14661:=Z.mux_zero view 14661%num 15276%num 15320%num 15319%num ltac:(rewrite C15276;exact Z15319)(V.view_nodes view 14661%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15320%num)) (@Eref VarOrder.T (15319%num))) ltac:(member)).
       exact(Z.mux_zero view 14573%num 9772%num 14661%num 14660%num ltac:(rewrite Valid;exact Z14661)(V.view_nodes view 14573%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14661%num)) (@Eref VarOrder.T (14660%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10198%num 14573%num ZRoot (V.view_nodes view 10198%num (@Eref VarOrder.T (14573%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9834%num 10198%num ZStage (V.view_connections view 9834%num (@Eref VarOrder.T (10198%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 9000%num 9834%num ZAlias (V.view_connections view 9000%num (@Eref VarOrder.T (9834%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10141%num _ (V.view_nodes view 10141%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10141%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9835%num 10141%num ZConst (V.view_nodes view 9835%num (@Eref VarOrder.T (10141%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
Qed.
Theorem output_zero k:
 is_zero(Store.acc(B.reg k)(A.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(A.lane_store view))=false ->D.im_word(Store.acc 9773%num(A.lane_store view))) ->
 Store.acc(B.output k)(A.lane_store view)=zeros 64.
Proof.
 move=>Current IM. have[_[Zero _]]:=combinational_zero k Current IM.
 have OutputType:TE.vtyp(B.output k)(V.view_types view)=Fuint 64.
 { apply(A.lane_type_from_frame view).
   - rewrite type_env_filter nut_segment_declarations_correct. exact(B.initial_output k).
   - exact(B.frame_output k). }
 have Alias:=A.lane_reference_connection view(B.output k)(B.alias k)64 ltac:(apply B.pending;destruct k;cbn[B.output B.alias B.statements List.In];tauto)OutputType.
 have Shape:size(Store.acc(B.output k)(A.lane_store view))= 64 by rewrite Alias P.fit_uint_low size_low.
 have Word:=is_zero_zeros Zero. by rewrite Shape in Word.
Qed.
Theorem next_zero k:
 is_zero(Store.acc(B.reg k)(A.lane_store view))=true ->
 (is_zero(Store.acc 9772%num(A.lane_store view))=false ->D.im_word(Store.acc 9773%num(A.lane_store view))) ->
 Store.acc(B.reg k)(C.next_registers(V.view_state view))=zeros 64.
Proof.
 move=>Current IM. have[Alias[_ Seed]]:=combinational_zero k Current IM.
 have[word[Value Next]]:=A.lane_driver_value view(B.reg k)64 8903%num(B.decl_prefix k)(B.decl_suffix k)(B.drive_prefix k)(B.drive_suffix k)(B.driver k)(B.decl_split k)(B.drive_split k)(B.is_reg k)(B.decl_before k)(B.decl_after k)(B.drive_after k).
 rewrite(F.invalid_free_value(B.driver k)choices phase[::](F.ConnectionBody(B.reg k))(A.lane_store view)(V.view_types view)ltac:(destruct k;reflexivity))in Value.
 have Same:=Some_inj Value. rewrite -Same in Next.
 have Zero:is_zero(C.value(B.driver k)(A.lane_store view)(V.view_types view))=true.
 { unfold B.driver. rewrite P.value_mux !P.value_ref. cbn[LoFirrtl.type_of_fexpr].
   destruct(TE.vtyp(B.seed k)(V.view_types view));destruct(TE.vtyp(B.alias k)(V.view_types view));try reflexivity;
   case:(is_zero(Store.acc 8902%num(A.lane_store view)));
   first[exact(W.zero_zext _ _ Alias)|exact(W.zero_sext _ _ Alias)|exact(W.zero_zext _ _ Seed)|exact(W.zero_sext _ _ Seed)]. }
 have FitZero:=W.zero_fit(Fuint 64)_ Zero.
 have Shape:size(C.fit(Fuint 64)(C.value(B.driver k)(A.lane_store view)(V.view_types view)))= 64 by rewrite P.fit_uint_low size_low.
 have Word:=is_zero_zeros FitZero. rewrite Shape in Word. exact(Logic.eq_trans Next Word).
Qed.
End Actual.
End ReferenceSoftwareCSRZeroStep.
Print Assumptions ReferenceSoftwareCSRZeroStep.initial_zero.
Print Assumptions ReferenceSoftwareCSRZeroStep.combinational_zero.
Print Assumptions ReferenceSoftwareCSRZeroStep.next_zero.
