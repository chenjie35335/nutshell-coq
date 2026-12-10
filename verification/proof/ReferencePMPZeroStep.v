From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import FastLoSegments NutCoreSegmentCertificates NutCoreModel ActualRegisterLane LoExpressionFacts.
From NutProof Require ReferencePMPBindings ReferenceMemoryZeroWriteValues ReferenceFrontendIMCSRChoice FrontendIMInstructionDomain MisaNonCSRReferenceStep RFInitializationBase ParameterizedRFTransitionCone MscratchWriteOwnerZero.
Module ReferencePMPZeroStep.
Module B:=ReferencePMPBindings.ReferencePMPBindings.
Module K:=DUTPMPHoldBindings.DUTPMPHoldBindings.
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
 - have ZWire:=Z.connection_zero view 9634%num 9633%num Current (V.view_connections view 9634%num (@Eref VarOrder.T (9633%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14622%num 9634%num ZWire (V.view_nodes view 14622%num (@Eref VarOrder.T (9634%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14552%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14552%num 9772%num 14623%num 14622%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14552%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14623%num)) (@Eref VarOrder.T (14622%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z18990:=Z.mux_zero view 18990%num 19917%num 19916%num 14622%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 18990%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19916%num)) (@Eref VarOrder.T (14622%num))) ltac:(member)).
       have Z18064:=Z.mux_zero view 18064%num 18992%num 18991%num 18990%num ltac:(rewrite C18992;exact Z18990)(V.view_nodes view 18064%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (18991%num)) (@Eref VarOrder.T (18990%num))) ltac:(member)).
       have Z17131:=Z.mux_zero view 17131%num 18066%num 18065%num 18064%num ltac:(rewrite C18066;exact Z18064)(V.view_nodes view 17131%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18065%num)) (@Eref VarOrder.T (18064%num))) ltac:(member)).
       have Z16205:=Z.mux_zero view 16205%num 17133%num 17132%num 17131%num ltac:(rewrite C17133;exact Z17131)(V.view_nodes view 16205%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17132%num)) (@Eref VarOrder.T (17131%num))) ltac:(member)).
       have Z15274:=Z.mux_zero view 15274%num 16207%num 16206%num 16205%num ltac:(rewrite C16207;exact Z16205)(V.view_nodes view 15274%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16206%num)) (@Eref VarOrder.T (16205%num))) ltac:(member)).
       have Z14623:=Z.mux_zero view 14623%num 15276%num 15275%num 15274%num ltac:(rewrite C15276;exact Z15274)(V.view_nodes view 14623%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15275%num)) (@Eref VarOrder.T (15274%num))) ltac:(member)).
       exact(Z.mux_zero view 14552%num 9772%num 14623%num 14622%num ltac:(rewrite Valid;exact Z14623)(V.view_nodes view 14552%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14623%num)) (@Eref VarOrder.T (14622%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10173%num 14552%num ZRoot (V.view_nodes view 10173%num (@Eref VarOrder.T (14552%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9784%num 10173%num ZStage (V.view_connections view 9784%num (@Eref VarOrder.T (10173%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 8921%num 9784%num ZAlias (V.view_connections view 8921%num (@Eref VarOrder.T (9784%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10116%num _ (V.view_nodes view 10116%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10116%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9785%num 10116%num ZConst (V.view_nodes view 9785%num (@Eref VarOrder.T (10116%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
 - have ZWire:=Z.connection_zero view 9636%num 9635%num Current (V.view_connections view 9636%num (@Eref VarOrder.T (9635%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14624%num 9636%num ZWire (V.view_nodes view 14624%num (@Eref VarOrder.T (9636%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14553%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14553%num 9772%num 14625%num 14624%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14553%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14625%num)) (@Eref VarOrder.T (14624%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z18993:=Z.mux_zero view 18993%num 19917%num 19918%num 14624%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 18993%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19918%num)) (@Eref VarOrder.T (14624%num))) ltac:(member)).
       have Z18067:=Z.mux_zero view 18067%num 18992%num 18994%num 18993%num ltac:(rewrite C18992;exact Z18993)(V.view_nodes view 18067%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (18994%num)) (@Eref VarOrder.T (18993%num))) ltac:(member)).
       have Z17134:=Z.mux_zero view 17134%num 18066%num 18068%num 18067%num ltac:(rewrite C18066;exact Z18067)(V.view_nodes view 17134%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18068%num)) (@Eref VarOrder.T (18067%num))) ltac:(member)).
       have Z16208:=Z.mux_zero view 16208%num 17133%num 17135%num 17134%num ltac:(rewrite C17133;exact Z17134)(V.view_nodes view 16208%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17135%num)) (@Eref VarOrder.T (17134%num))) ltac:(member)).
       have Z15277:=Z.mux_zero view 15277%num 16207%num 16209%num 16208%num ltac:(rewrite C16207;exact Z16208)(V.view_nodes view 15277%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16209%num)) (@Eref VarOrder.T (16208%num))) ltac:(member)).
       have Z14625:=Z.mux_zero view 14625%num 15276%num 15278%num 15277%num ltac:(rewrite C15276;exact Z15277)(V.view_nodes view 14625%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15278%num)) (@Eref VarOrder.T (15277%num))) ltac:(member)).
       exact(Z.mux_zero view 14553%num 9772%num 14625%num 14624%num ltac:(rewrite Valid;exact Z14625)(V.view_nodes view 14553%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14625%num)) (@Eref VarOrder.T (14624%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10174%num 14553%num ZRoot (V.view_nodes view 10174%num (@Eref VarOrder.T (14553%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9786%num 10174%num ZStage (V.view_connections view 9786%num (@Eref VarOrder.T (10174%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 8924%num 9786%num ZAlias (V.view_connections view 8924%num (@Eref VarOrder.T (9786%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10117%num _ (V.view_nodes view 10117%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10117%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9787%num 10117%num ZConst (V.view_nodes view 9787%num (@Eref VarOrder.T (10117%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
 - have ZWire:=Z.connection_zero view 9638%num 9637%num Current (V.view_connections view 9638%num (@Eref VarOrder.T (9637%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14626%num 9638%num ZWire (V.view_nodes view 14626%num (@Eref VarOrder.T (9638%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14554%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14554%num 9772%num 14627%num 14626%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14554%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14627%num)) (@Eref VarOrder.T (14626%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z18995:=Z.mux_zero view 18995%num 19917%num 19919%num 14626%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 18995%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19919%num)) (@Eref VarOrder.T (14626%num))) ltac:(member)).
       have Z18069:=Z.mux_zero view 18069%num 18992%num 18996%num 18995%num ltac:(rewrite C18992;exact Z18995)(V.view_nodes view 18069%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (18996%num)) (@Eref VarOrder.T (18995%num))) ltac:(member)).
       have Z17136:=Z.mux_zero view 17136%num 18066%num 18070%num 18069%num ltac:(rewrite C18066;exact Z18069)(V.view_nodes view 17136%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18070%num)) (@Eref VarOrder.T (18069%num))) ltac:(member)).
       have Z16210:=Z.mux_zero view 16210%num 17133%num 17137%num 17136%num ltac:(rewrite C17133;exact Z17136)(V.view_nodes view 16210%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17137%num)) (@Eref VarOrder.T (17136%num))) ltac:(member)).
       have Z15279:=Z.mux_zero view 15279%num 16207%num 16211%num 16210%num ltac:(rewrite C16207;exact Z16210)(V.view_nodes view 15279%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16211%num)) (@Eref VarOrder.T (16210%num))) ltac:(member)).
       have Z14627:=Z.mux_zero view 14627%num 15276%num 15280%num 15279%num ltac:(rewrite C15276;exact Z15279)(V.view_nodes view 14627%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15280%num)) (@Eref VarOrder.T (15279%num))) ltac:(member)).
       exact(Z.mux_zero view 14554%num 9772%num 14627%num 14626%num ltac:(rewrite Valid;exact Z14627)(V.view_nodes view 14554%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14627%num)) (@Eref VarOrder.T (14626%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10175%num 14554%num ZRoot (V.view_nodes view 10175%num (@Eref VarOrder.T (14554%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9788%num 10175%num ZStage (V.view_connections view 9788%num (@Eref VarOrder.T (10175%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 8927%num 9788%num ZAlias (V.view_connections view 8927%num (@Eref VarOrder.T (9788%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10118%num _ (V.view_nodes view 10118%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10118%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9789%num 10118%num ZConst (V.view_nodes view 9789%num (@Eref VarOrder.T (10118%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
 - have ZWire:=Z.connection_zero view 9640%num 9639%num Current (V.view_connections view 9640%num (@Eref VarOrder.T (9639%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14628%num 9640%num ZWire (V.view_nodes view 14628%num (@Eref VarOrder.T (9640%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14555%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14555%num 9772%num 14629%num 14628%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14555%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14629%num)) (@Eref VarOrder.T (14628%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z18997:=Z.mux_zero view 18997%num 19917%num 19920%num 14628%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 18997%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19920%num)) (@Eref VarOrder.T (14628%num))) ltac:(member)).
       have Z18071:=Z.mux_zero view 18071%num 18992%num 18998%num 18997%num ltac:(rewrite C18992;exact Z18997)(V.view_nodes view 18071%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (18998%num)) (@Eref VarOrder.T (18997%num))) ltac:(member)).
       have Z17138:=Z.mux_zero view 17138%num 18066%num 18072%num 18071%num ltac:(rewrite C18066;exact Z18071)(V.view_nodes view 17138%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18072%num)) (@Eref VarOrder.T (18071%num))) ltac:(member)).
       have Z16212:=Z.mux_zero view 16212%num 17133%num 17139%num 17138%num ltac:(rewrite C17133;exact Z17138)(V.view_nodes view 16212%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17139%num)) (@Eref VarOrder.T (17138%num))) ltac:(member)).
       have Z15281:=Z.mux_zero view 15281%num 16207%num 16213%num 16212%num ltac:(rewrite C16207;exact Z16212)(V.view_nodes view 15281%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16213%num)) (@Eref VarOrder.T (16212%num))) ltac:(member)).
       have Z14629:=Z.mux_zero view 14629%num 15276%num 15282%num 15281%num ltac:(rewrite C15276;exact Z15281)(V.view_nodes view 14629%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15282%num)) (@Eref VarOrder.T (15281%num))) ltac:(member)).
       exact(Z.mux_zero view 14555%num 9772%num 14629%num 14628%num ltac:(rewrite Valid;exact Z14629)(V.view_nodes view 14555%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14629%num)) (@Eref VarOrder.T (14628%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10176%num 14555%num ZRoot (V.view_nodes view 10176%num (@Eref VarOrder.T (14555%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9790%num 10176%num ZStage (V.view_connections view 9790%num (@Eref VarOrder.T (10176%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 8930%num 9790%num ZAlias (V.view_connections view 8930%num (@Eref VarOrder.T (9790%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10119%num _ (V.view_nodes view 10119%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10119%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9791%num 10119%num ZConst (V.view_nodes view 9791%num (@Eref VarOrder.T (10119%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
 - have ZWire:=Z.connection_zero view 9642%num 9641%num Current (V.view_connections view 9642%num (@Eref VarOrder.T (9641%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14630%num 9642%num ZWire (V.view_nodes view 14630%num (@Eref VarOrder.T (9642%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14556%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14556%num 9772%num 14631%num 14630%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14556%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14631%num)) (@Eref VarOrder.T (14630%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z18999:=Z.mux_zero view 18999%num 19917%num 19921%num 14630%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 18999%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19921%num)) (@Eref VarOrder.T (14630%num))) ltac:(member)).
       have Z18073:=Z.mux_zero view 18073%num 18992%num 19000%num 18999%num ltac:(rewrite C18992;exact Z18999)(V.view_nodes view 18073%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19000%num)) (@Eref VarOrder.T (18999%num))) ltac:(member)).
       have Z17140:=Z.mux_zero view 17140%num 18066%num 18074%num 18073%num ltac:(rewrite C18066;exact Z18073)(V.view_nodes view 17140%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18074%num)) (@Eref VarOrder.T (18073%num))) ltac:(member)).
       have Z16214:=Z.mux_zero view 16214%num 17133%num 17141%num 17140%num ltac:(rewrite C17133;exact Z17140)(V.view_nodes view 16214%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17141%num)) (@Eref VarOrder.T (17140%num))) ltac:(member)).
       have Z15283:=Z.mux_zero view 15283%num 16207%num 16215%num 16214%num ltac:(rewrite C16207;exact Z16214)(V.view_nodes view 15283%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16215%num)) (@Eref VarOrder.T (16214%num))) ltac:(member)).
       have Z14631:=Z.mux_zero view 14631%num 15276%num 15284%num 15283%num ltac:(rewrite C15276;exact Z15283)(V.view_nodes view 14631%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15284%num)) (@Eref VarOrder.T (15283%num))) ltac:(member)).
       exact(Z.mux_zero view 14556%num 9772%num 14631%num 14630%num ltac:(rewrite Valid;exact Z14631)(V.view_nodes view 14556%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14631%num)) (@Eref VarOrder.T (14630%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10177%num 14556%num ZRoot (V.view_nodes view 10177%num (@Eref VarOrder.T (14556%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9792%num 10177%num ZStage (V.view_connections view 9792%num (@Eref VarOrder.T (10177%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 8933%num 9792%num ZAlias (V.view_connections view 8933%num (@Eref VarOrder.T (9792%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10120%num _ (V.view_nodes view 10120%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10120%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9793%num 10120%num ZConst (V.view_nodes view 9793%num (@Eref VarOrder.T (10120%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
 - have ZWire:=Z.connection_zero view 9644%num 9643%num Current (V.view_connections view 9644%num (@Eref VarOrder.T (9643%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14632%num 9644%num ZWire (V.view_nodes view 14632%num (@Eref VarOrder.T (9644%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14557%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14557%num 9772%num 14633%num 14632%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14557%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14633%num)) (@Eref VarOrder.T (14632%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19001:=Z.mux_zero view 19001%num 19917%num 19922%num 14632%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 19001%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19922%num)) (@Eref VarOrder.T (14632%num))) ltac:(member)).
       have Z18075:=Z.mux_zero view 18075%num 18992%num 19002%num 19001%num ltac:(rewrite C18992;exact Z19001)(V.view_nodes view 18075%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19002%num)) (@Eref VarOrder.T (19001%num))) ltac:(member)).
       have Z17142:=Z.mux_zero view 17142%num 18066%num 18076%num 18075%num ltac:(rewrite C18066;exact Z18075)(V.view_nodes view 17142%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18076%num)) (@Eref VarOrder.T (18075%num))) ltac:(member)).
       have Z16216:=Z.mux_zero view 16216%num 17133%num 17143%num 17142%num ltac:(rewrite C17133;exact Z17142)(V.view_nodes view 16216%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17143%num)) (@Eref VarOrder.T (17142%num))) ltac:(member)).
       have Z15285:=Z.mux_zero view 15285%num 16207%num 16217%num 16216%num ltac:(rewrite C16207;exact Z16216)(V.view_nodes view 15285%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16217%num)) (@Eref VarOrder.T (16216%num))) ltac:(member)).
       have Z14633:=Z.mux_zero view 14633%num 15276%num 15286%num 15285%num ltac:(rewrite C15276;exact Z15285)(V.view_nodes view 14633%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15286%num)) (@Eref VarOrder.T (15285%num))) ltac:(member)).
       exact(Z.mux_zero view 14557%num 9772%num 14633%num 14632%num ltac:(rewrite Valid;exact Z14633)(V.view_nodes view 14557%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14633%num)) (@Eref VarOrder.T (14632%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10178%num 14557%num ZRoot (V.view_nodes view 10178%num (@Eref VarOrder.T (14557%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9794%num 10178%num ZStage (V.view_connections view 9794%num (@Eref VarOrder.T (10178%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 8936%num 9794%num ZAlias (V.view_connections view 8936%num (@Eref VarOrder.T (9794%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10121%num _ (V.view_nodes view 10121%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10121%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9795%num 10121%num ZConst (V.view_nodes view 9795%num (@Eref VarOrder.T (10121%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
 - have ZWire:=Z.connection_zero view 9646%num 9645%num Current (V.view_connections view 9646%num (@Eref VarOrder.T (9645%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14634%num 9646%num ZWire (V.view_nodes view 14634%num (@Eref VarOrder.T (9646%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14558%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14558%num 9772%num 14635%num 14634%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14558%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14635%num)) (@Eref VarOrder.T (14634%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19003:=Z.mux_zero view 19003%num 19917%num 19923%num 14634%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 19003%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19923%num)) (@Eref VarOrder.T (14634%num))) ltac:(member)).
       have Z18077:=Z.mux_zero view 18077%num 18992%num 19004%num 19003%num ltac:(rewrite C18992;exact Z19003)(V.view_nodes view 18077%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19004%num)) (@Eref VarOrder.T (19003%num))) ltac:(member)).
       have Z17144:=Z.mux_zero view 17144%num 18066%num 18078%num 18077%num ltac:(rewrite C18066;exact Z18077)(V.view_nodes view 17144%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18078%num)) (@Eref VarOrder.T (18077%num))) ltac:(member)).
       have Z16218:=Z.mux_zero view 16218%num 17133%num 17145%num 17144%num ltac:(rewrite C17133;exact Z17144)(V.view_nodes view 16218%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17145%num)) (@Eref VarOrder.T (17144%num))) ltac:(member)).
       have Z15287:=Z.mux_zero view 15287%num 16207%num 16219%num 16218%num ltac:(rewrite C16207;exact Z16218)(V.view_nodes view 15287%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16219%num)) (@Eref VarOrder.T (16218%num))) ltac:(member)).
       have Z14635:=Z.mux_zero view 14635%num 15276%num 15288%num 15287%num ltac:(rewrite C15276;exact Z15287)(V.view_nodes view 14635%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15288%num)) (@Eref VarOrder.T (15287%num))) ltac:(member)).
       exact(Z.mux_zero view 14558%num 9772%num 14635%num 14634%num ltac:(rewrite Valid;exact Z14635)(V.view_nodes view 14558%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14635%num)) (@Eref VarOrder.T (14634%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10179%num 14558%num ZRoot (V.view_nodes view 10179%num (@Eref VarOrder.T (14558%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9796%num 10179%num ZStage (V.view_connections view 9796%num (@Eref VarOrder.T (10179%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 8939%num 9796%num ZAlias (V.view_connections view 8939%num (@Eref VarOrder.T (9796%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10122%num _ (V.view_nodes view 10122%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10122%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9797%num 10122%num ZConst (V.view_nodes view 9797%num (@Eref VarOrder.T (10122%num)) ltac:(member)).
   exact(conj ZAlias(conj ZOut ZSeed)).
 - have ZWire:=Z.connection_zero view 9648%num 9647%num Current (V.view_connections view 9648%num (@Eref VarOrder.T (9647%num)) ltac:(member)).
   have ZOld:=Z.ref_zero view 14636%num 9648%num ZWire (V.view_nodes view 14636%num (@Eref VarOrder.T (9648%num)) ltac:(member)).
   have ZRoot:is_zero(Store.acc 14559%num(A.lane_store view))=true.
   { case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
     - exact(Z.mux_zero view 14559%num 9772%num 14637%num 14636%num ltac:(rewrite Valid;exact ZOld)(V.view_nodes view 14559%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14637%num)) (@Eref VarOrder.T (14636%num))) ltac:(member))).
     - have Clear:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_no_csr view(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(IM Valid)Valid).
       destruct Clear as[C19917[C18992[C18066[C17133[C16207 C15276]]]]].
       have Z19005:=Z.mux_zero view 19005%num 19917%num 19924%num 14636%num ltac:(rewrite C19917;exact ZOld)(V.view_nodes view 19005%num (@Emux VarOrder.T (@Eref VarOrder.T (19917%num)) (@Eref VarOrder.T (19924%num)) (@Eref VarOrder.T (14636%num))) ltac:(member)).
       have Z18079:=Z.mux_zero view 18079%num 18992%num 19006%num 19005%num ltac:(rewrite C18992;exact Z19005)(V.view_nodes view 18079%num (@Emux VarOrder.T (@Eref VarOrder.T (18992%num)) (@Eref VarOrder.T (19006%num)) (@Eref VarOrder.T (19005%num))) ltac:(member)).
       have Z17146:=Z.mux_zero view 17146%num 18066%num 18080%num 18079%num ltac:(rewrite C18066;exact Z18079)(V.view_nodes view 17146%num (@Emux VarOrder.T (@Eref VarOrder.T (18066%num)) (@Eref VarOrder.T (18080%num)) (@Eref VarOrder.T (18079%num))) ltac:(member)).
       have Z16220:=Z.mux_zero view 16220%num 17133%num 17147%num 17146%num ltac:(rewrite C17133;exact Z17146)(V.view_nodes view 16220%num (@Emux VarOrder.T (@Eref VarOrder.T (17133%num)) (@Eref VarOrder.T (17147%num)) (@Eref VarOrder.T (17146%num))) ltac:(member)).
       have Z15289:=Z.mux_zero view 15289%num 16207%num 16221%num 16220%num ltac:(rewrite C16207;exact Z16220)(V.view_nodes view 15289%num (@Emux VarOrder.T (@Eref VarOrder.T (16207%num)) (@Eref VarOrder.T (16221%num)) (@Eref VarOrder.T (16220%num))) ltac:(member)).
       have Z14637:=Z.mux_zero view 14637%num 15276%num 15290%num 15289%num ltac:(rewrite C15276;exact Z15289)(V.view_nodes view 14637%num (@Emux VarOrder.T (@Eref VarOrder.T (15276%num)) (@Eref VarOrder.T (15290%num)) (@Eref VarOrder.T (15289%num))) ltac:(member)).
       exact(Z.mux_zero view 14559%num 9772%num 14637%num 14636%num ltac:(rewrite Valid;exact Z14637)(V.view_nodes view 14559%num (@Emux VarOrder.T (@Eref VarOrder.T (9772%num)) (@Eref VarOrder.T (14637%num)) (@Eref VarOrder.T (14636%num))) ltac:(member))). }
   have ZStage:=Z.ref_zero view 10180%num 14559%num ZRoot (V.view_nodes view 10180%num (@Eref VarOrder.T (14559%num)) ltac:(member)).
   have ZAlias:=Z.connection_zero view 9798%num 10180%num ZStage (V.view_connections view 9798%num (@Eref VarOrder.T (10180%num)) ltac:(member)).
   have ZOut:=Z.connection_zero view 8942%num 9798%num ZAlias (V.view_connections view 8942%num (@Eref VarOrder.T (9798%num)) ltac:(member)).
   have[_ Constant]:=P.node_legacy choices phase[::]_ _ 10123%num _ (V.view_nodes view 10123%num (@Econst VarOrder.T (Fuint 64) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]) ltac:(member))(erefl true).
   have ZConst:is_zero(Store.acc 10123%num(A.lane_store view))=true.
   { rewrite Constant P.value_literal. apply W.zero_fit. exact(zeros_is_zero 64). }
   have ZSeed:=Z.ref_zero view 9799%num 10123%num ZConst (V.view_nodes view 9799%num (@Eref VarOrder.T (10123%num)) ltac:(member)).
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
End ReferencePMPZeroStep.
Print Assumptions ReferencePMPZeroStep.initial_zero.
Print Assumptions ReferencePMPZeroStep.combinational_zero.
Print Assumptions ReferencePMPZeroStep.next_zero.
