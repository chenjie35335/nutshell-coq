From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts LoTypedNodeWidth.
From NutProof Require ReferenceMemoryForwardValidAddress ReferenceMemoryForwardValidRows ReferenceNarrowLoadOperandSum ReferenceNarrowLoadDataShape MemoryReceiptNarrowInstructionWidth MemoryReceiptNarrowCapturedAlignment DUTFrontendOpcodeBindings DUTLSUMisalignmentStable ParameterizedRFTransitionCone ReferenceMemoryForwardValidAlignment OpcodeWordProjection ReferenceMemoryAddressLoadArithmetic LoTypedNodeWidth.
Module ReferenceNarrowAlignmentAddress.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition positions:seq nat:=[::25470;25471;25472;25689;25690;25691;26112;26113;26114;26331;26332;26333].
Definition statements:seq C.stmt:=[::lo_module_0_stmt_25470;lo_module_0_stmt_25471;lo_module_0_stmt_25472;lo_module_0_stmt_25689;lo_module_0_stmt_25690;lo_module_0_stmt_25691;lo_module_0_stmt_26112;lo_module_0_stmt_26113;lo_module_0_stmt_26114;lo_module_0_stmt_26331;lo_module_0_stmt_26332;lo_module_0_stmt_26333].
Lemma selected_slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_bounds:all(fun i=>i<size lo_module_0_stmts)positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_filter:all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env TE.vtyp.
Lemma member_pending st:List.In st statements ->List.In st(C.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold C.pending. apply List.filter_In. split.
 - have Full:=Member. rewrite -selected_slice in Full.
   apply(DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + move=>i In. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_bounds In).
   + exact Full.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_filter Member).
Qed.
Local Opaque C.pending.
Ltac member:=apply member_pending;cbn[statements List.In];tauto.
Module NS:=ReferenceNarrowLoadOperandSum.ReferenceNarrowLoadOperandSum.
Module S:=ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.
Module K:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Module W:=MemoryReceiptNarrowInstructionWidth.MemoryReceiptNarrowInstructionWidth.
Module CA:=MemoryReceiptNarrowCapturedAlignment.MemoryReceiptNarrowCapturedAlignment.
Lemma carrier_38405 {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 38405%num(A.lane_store view)=Store.acc 32205%num(A.lane_store view).
Proof.
 have NL:=V.view_nodes view 38409%num (@Eref VarOrder.T (20102%num)) ltac:(member).
 have NA:=V.view_nodes view 38408%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (38409%num)) (@Eref VarOrder.T (23896%num))) ltac:(member).
 have NSum:=V.view_nodes view 38405%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (38408%num))) ltac:(member).
 have[TL _]:=P.node_legacy choices phase[::](V.view_types view)(A.lane_store view)_ _ NL erefl.
 have TBase:=ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 20102%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 have TR:=ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 23896%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 cbn[LoFirrtl.type_of_fexpr]in TL. rewrite TBase in TL.
 have SL:=typed_node_value_width choices phase[::](V.view_types view)(A.lane_store view)38409%num _ 64 NL TL.
 have NR:=ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 739 23896%num(@Eref VarOrder.T 39351%num)erefl erefl.
 have SR:=typed_node_value_width choices phase[::](V.view_types view)(A.lane_store view)23896%num _ 64 NR TR.
 have Left:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](V.view_types view)(A.lane_store view)38409%num 20102%num TBase NL.
 have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](V.view_types view)(A.lane_store view)38408%num 38405%num 38409%num 23896%num NA NSum TL TR SL SR.
 rewrite Sum Left.
 have Target:=NS.actual_sum view K.SignedHalf.
 change(Store.acc 32205%num(A.lane_store view)=C.fit(Fuint 64)(LoFirrtl.addB_ext(C.fit(Fuint 64)(Store.acc 20102%num(A.lane_store view)))(C.fit(Fuint 64)(Store.acc 23896%num(A.lane_store view)))))in Target.
 rewrite(P.fit_at_width 64 _ SR)in Target. symmetry. exact Target.
Qed.
Lemma carrier_38596 {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 38596%num(A.lane_store view)=Store.acc 31846%num(A.lane_store view).
Proof.
 have NL:=V.view_nodes view 38600%num (@Eref VarOrder.T (20102%num)) ltac:(member).
 have NA:=V.view_nodes view 38599%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (38600%num)) (@Eref VarOrder.T (23896%num))) ltac:(member).
 have NSum:=V.view_nodes view 38596%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (38599%num))) ltac:(member).
 have[TL _]:=P.node_legacy choices phase[::](V.view_types view)(A.lane_store view)_ _ NL erefl.
 have TBase:=ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 20102%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 have TR:=ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 23896%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 cbn[LoFirrtl.type_of_fexpr]in TL. rewrite TBase in TL.
 have SL:=typed_node_value_width choices phase[::](V.view_types view)(A.lane_store view)38600%num _ 64 NL TL.
 have NR:=ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 739 23896%num(@Eref VarOrder.T 39351%num)erefl erefl.
 have SR:=typed_node_value_width choices phase[::](V.view_types view)(A.lane_store view)23896%num _ 64 NR TR.
 have Left:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](V.view_types view)(A.lane_store view)38600%num 20102%num TBase NL.
 have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](V.view_types view)(A.lane_store view)38599%num 38596%num 38600%num 23896%num NA NSum TL TR SL SR.
 rewrite Sum Left.
 have Target:=NS.actual_sum view K.SignedWord.
 change(Store.acc 31846%num(A.lane_store view)=C.fit(Fuint 64)(LoFirrtl.addB_ext(C.fit(Fuint 64)(Store.acc 20102%num(A.lane_store view)))(C.fit(Fuint 64)(Store.acc 23896%num(A.lane_store view)))))in Target.
 rewrite(P.fit_at_width 64 _ SR)in Target. symmetry. exact Target.
Qed.
Lemma carrier_38964 {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 38964%num(A.lane_store view)=Store.acc 31182%num(A.lane_store view).
Proof.
 have NL:=V.view_nodes view 38968%num (@Eref VarOrder.T (20102%num)) ltac:(member).
 have NA:=V.view_nodes view 38967%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (38968%num)) (@Eref VarOrder.T (23896%num))) ltac:(member).
 have NSum:=V.view_nodes view 38964%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (38967%num))) ltac:(member).
 have[TL _]:=P.node_legacy choices phase[::](V.view_types view)(A.lane_store view)_ _ NL erefl.
 have TBase:=ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 20102%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 have TR:=ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 23896%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 cbn[LoFirrtl.type_of_fexpr]in TL. rewrite TBase in TL.
 have SL:=typed_node_value_width choices phase[::](V.view_types view)(A.lane_store view)38968%num _ 64 NL TL.
 have NR:=ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 739 23896%num(@Eref VarOrder.T 39351%num)erefl erefl.
 have SR:=typed_node_value_width choices phase[::](V.view_types view)(A.lane_store view)23896%num _ 64 NR TR.
 have Left:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](V.view_types view)(A.lane_store view)38968%num 20102%num TBase NL.
 have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](V.view_types view)(A.lane_store view)38967%num 38964%num 38968%num 23896%num NA NSum TL TR SL SR.
 rewrite Sum Left.
 have Target:=NS.actual_sum view K.UnsignedHalf.
 change(Store.acc 31182%num(A.lane_store view)=C.fit(Fuint 64)(LoFirrtl.addB_ext(C.fit(Fuint 64)(Store.acc 20102%num(A.lane_store view)))(C.fit(Fuint 64)(Store.acc 23896%num(A.lane_store view)))))in Target.
 rewrite(P.fit_at_width 64 _ SR)in Target. symmetry. exact Target.
Qed.
Lemma carrier_39155 {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 39155%num(A.lane_store view)=Store.acc 28865%num(A.lane_store view).
Proof.
 have NL:=V.view_nodes view 39159%num (@Eref VarOrder.T (20102%num)) ltac:(member).
 have NA:=V.view_nodes view 39158%num (@Eprim_binop VarOrder.T Badd (@Eref VarOrder.T (39159%num)) (@Eref VarOrder.T (23896%num))) ltac:(member).
 have NSum:=V.view_nodes view 39155%num (@Eprim_unop VarOrder.T (Utail 1) (@Eref VarOrder.T (39158%num))) ltac:(member).
 have[TL _]:=P.node_legacy choices phase[::](V.view_types view)(A.lane_store view)_ _ NL erefl.
 have TBase:=ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 20102%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 have TR:=ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.node64 view 23896%num ltac:(cbn[ReferenceMemoryAddressTypes.ReferenceMemoryAddressTypes.targets64 List.In];tauto).
 cbn[LoFirrtl.type_of_fexpr]in TL. rewrite TBase in TL.
 have SL:=typed_node_value_width choices phase[::](V.view_types view)(A.lane_store view)39159%num _ 64 NL TL.
 have NR:=ReferenceMemoryAddressStoreDouble.ReferenceMemoryAddressStoreDouble.equation_at view 739 23896%num(@Eref VarOrder.T 39351%num)erefl erefl.
 have SR:=typed_node_value_width choices phase[::](V.view_types view)(A.lane_store view)23896%num _ 64 NR TR.
 have Left:=ReferenceMemoryStoreDoubleDataFacts.ReferenceMemoryStoreDoubleDataFacts.reference choices phase[::](V.view_types view)(A.lane_store view)39159%num 20102%num TBase NL.
 have Sum:=ReferenceMemoryAddressArithmetic.ReferenceMemoryAddressArithmetic.add_tail64 choices phase[::](V.view_types view)(A.lane_store view)39158%num 39155%num 39159%num 23896%num NA NSum TL TR SL SR.
 rewrite Sum Left.
 have Target:=NS.actual_sum view K.UnsignedWord.
 change(Store.acc 28865%num(A.lane_store view)=C.fit(Fuint 64)(LoFirrtl.addB_ext(C.fit(Fuint 64)(Store.acc 20102%num(A.lane_store view)))(C.fit(Fuint 64)(Store.acc 23896%num(A.lane_store view)))))in Target.
 rewrite(P.fit_at_width 64 _ SR)in Target. symmetry. exact Target.
Qed.
Theorem actual_required_alignment {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)kind:
 low(CA.alignment_bits kind)(Store.acc(S.address kind)(A.lane_store view))=zeros(CA.alignment_bits kind) ->
 ReferenceMemoryForwardValidAddress.ReferenceMemoryForwardValidAddress.required_alignment(ReferenceMemoryForwardValidRows.ReferenceMemoryForwardValidRows.row_alignment(W.refrow kind))(A.lane_store view).
Proof.
 destruct kind;move=>Aligned.
 - left. reflexivity.
 - right;left;split;first reflexivity.
   rewrite(carrier_38405 view).
   have E word:extract 0 0 word=low 1 word. { symmetry. exact(@low_as_extract 1 word erefl). }
   rewrite E. exact Aligned.
 - right;right;left;split;first reflexivity.
   rewrite(carrier_38596 view).
   have E word:extract 1 0 word=low 2 word. { symmetry. exact(@low_as_extract 2 word erefl). }
   rewrite E. exact Aligned.
 - exact Logic.I.
 - right;right;right;left;split;first reflexivity.
   rewrite(carrier_38964 view).
   have E word:extract 0 0 word=low 1 word. { symmetry. exact(@low_as_extract 1 word erefl). }
   rewrite E. exact Aligned.
 - right;right;right;right;left;split;first reflexivity.
   rewrite(carrier_39155 view).
   have E word:extract 1 0 word=low 2 word. { symmetry. exact(@low_as_extract 2 word erefl). }
   rewrite E. exact Aligned.
Qed.
End ReferenceNarrowAlignmentAddress.
Print Assumptions ReferenceNarrowAlignmentAddress.actual_required_alignment.
