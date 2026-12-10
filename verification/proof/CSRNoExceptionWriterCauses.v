From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion LoExpressionFacts.
From NutProof Require Import CSRNoExceptionWriterBindings DUTMisalignmentException DUTMisalignmentExceptionBindings CSRInstructionValidPortGate CSRInstructionValidBindings CSRMscratchLSUMisalignment EffectiveWriteIntent IMNoExceptionExecutionDomain MscratchPhaseControl ParameterizedRFTransitionCone MscratchWriteOwnerSignal MscratchWriteOwnerZero UIntBitwiseZero.
Module CSRNoExceptionWriterCauses.
Module B:=CSRNoExceptionWriterBindings.CSRNoExceptionWriterBindings.
Module M:=DUTMisalignmentException.DUTMisalignmentException.
Module MB:=DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module W:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=first[apply B.pending;cbn[B.statements List.In];tauto|apply MB.control_equation_pending;cbn[MB.control_equation_statements List.In];tauto].
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma bor_zero sink left right:
 TE.vtyp left(V.view_types view)=Fuint 1 ->TE.vtyp right(V.view_types view)=Fuint 1 ->
 is_zero(Store.acc left(A.lane_store view))=true ->is_zero(Store.acc right(A.lane_store view))=true ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::](V.view_types view)(A.lane_store view)sink(@Eprim_binop VarOrder.T Bor(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 is_zero(Store.acc sink(A.lane_store view))=true.
Proof.
 move=>TL TR L R Node. have[_ Value]:=P.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 rewrite value_binary !P.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite TL TR in Value.
 rewrite Value. apply W.zero_fit.
 change(is_zero(orB(zext 0(Store.acc left(A.lane_store view)))(zext 0(Store.acc right(A.lane_store view))))=true).
 by rewrite !zext0 UIntBitwiseZero.UIntBitwiseZero.or_zero_test L R.
Qed.
Theorem raise_zero_instruction_pf:
 is_zero(Store.acc 42038%num(A.lane_store view))=true ->is_zero(Store.acc 41517%num(A.lane_store view))=true.
Proof.
 move=>NoRaise.
 have Node:=V.view_nodes view 42038%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43251%num))ltac:(member).
 have[_ Value]:=P.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
 change(Store.acc 42038%num(A.lane_store view)=C.fit(Fuint 1)[::foldr orb false(Store.acc 43251%num(A.lane_store view))])in Value.
 rewrite M.fold_or_zero in Value.
 change(Store.acc 42038%num(A.lane_store view)=[::~~is_zero(Store.acc 43251%num(A.lane_store view))])in Value.
 have VectorZero:is_zero(Store.acc 43251%num(A.lane_store view))=true.
 { rewrite Value in NoRaise. case Z:(is_zero(Store.acc 43251%num(A.lane_store view)))in NoRaise|-*;first reflexivity;discriminate NoRaise. }
 have W43278:=M.node_width view 43278%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43294%num)) (@Eref VarOrder.T (43293%num))) 16 ltac:(member)(M.type16 view 43278%num ltac:(vm_compute;reflexivity)).
 have W43277:=M.node_width view 43277%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43280%num)) (@Eref VarOrder.T (43279%num))) 16 ltac:(member)(M.type16 view 43277%num ltac:(vm_compute;reflexivity)).
 have W43280:=M.node_width view 43280%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43282%num)) (@Eref VarOrder.T (43281%num))) 8 ltac:(member)(M.type8 view 43280%num ltac:(vm_compute;reflexivity)).
 have W43279:=M.node_width view 43279%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43288%num)) (@Eref VarOrder.T (43287%num))) 8 ltac:(member)(M.type8 view 43279%num ltac:(vm_compute;reflexivity)).
 have W43282:=M.node_width view 43282%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43284%num)) (@Eref VarOrder.T (43283%num))) 4 ltac:(member)(B.node_type view B.targets4 4 B.cert4 43282%num ltac:(cbn[B.targets4 List.In];tauto)).
 have W43281:=M.node_width view 43281%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43286%num)) (@Eref VarOrder.T (43285%num))) 4 ltac:(member)(B.node_type view B.targets4 4 B.cert4 43281%num ltac:(cbn[B.targets4 List.In];tauto)).
 have W43284:=M.node_width view 43284%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41514%num)) (@Eref VarOrder.T (41515%num))) 2 ltac:(member)(B.node_type view B.targets2 2 B.cert2 43284%num ltac:(cbn[B.targets2 List.In];tauto)).
 have W43283:=M.node_width view 43283%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41516%num)) (@Eref VarOrder.T (41517%num))) 2 ltac:(member)(B.node_type view B.targets2 2 B.cert2 43283%num ltac:(cbn[B.targets2 List.In];tauto)).
 have W41516:=M.wire_width view 41516%num 7989%num 1 ltac:(member)(B.field_type view 41516%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto)).
 have W41517:=M.wire_width view 41517%num 7990%num 1 ltac:(member)(B.field_type view 41517%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto)).
 have Or:=M.or_zero16 view 43251%num 43278%num 43277%num ltac:(member)(M.type16 view 43278%num ltac:(vm_compute;reflexivity))(M.type16 view 43277%num ltac:(vm_compute;reflexivity))W43278 W43277.
 have Both:(is_zero(Store.acc 43278%num(A.lane_store view))&&is_zero(Store.acc 43277%num(A.lane_store view)))=true by rewrite -Or;exact VectorZero.
 move/andP:Both=>[_ Z43277].
 have Cat43277:=M.cat_zero view 43277%num 43280%num 43279%num 8 8 ltac:(member)(M.type8 view 43280%num ltac:(vm_compute;reflexivity))(M.type8 view 43279%num ltac:(vm_compute;reflexivity))W43280 W43279.
 rewrite Cat43277 in Z43277. move/andP:Z43277=>[_ Z43280].
 have Cat43280:=M.cat_zero view 43280%num 43282%num 43281%num 4 4 ltac:(member)(B.node_type view B.targets4 4 B.cert4 43282%num ltac:(cbn[B.targets4 List.In];tauto))(B.node_type view B.targets4 4 B.cert4 43281%num ltac:(cbn[B.targets4 List.In];tauto))W43282 W43281.
 rewrite Cat43280 in Z43280. move/andP:Z43280=>[_ Z43282].
 have Cat43282:=M.cat_zero view 43282%num 43284%num 43283%num 2 2 ltac:(member)(B.node_type view B.targets2 2 B.cert2 43284%num ltac:(cbn[B.targets2 List.In];tauto))(B.node_type view B.targets2 2 B.cert2 43283%num ltac:(cbn[B.targets2 List.In];tauto))W43284 W43283.
 rewrite Cat43282 in Z43282. move/andP:Z43282=>[Z43283 _].
 have Cat43283:=M.cat_zero view 43283%num 41516%num 41517%num 1 1 ltac:(member)(B.field_type view 41516%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto))(B.field_type view 41517%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto))W41516 W41517.
 rewrite Cat43283 in Z43283. move/andP:Z43283=>[Z41517 _].
 exact Z41517.
Qed.
Theorem instruction_pf_clear:
 D.dut_clear(A.lane_store view) ->is_zero(Store.acc 41544%num(A.lane_store view))=true ->is_zero(Store.acc 43130%num(A.lane_store view))=true.
Proof.
 move=>Clear Reset.
 have RootReset:is_zero(Store.acc 1297%num(A.lane_store view))=true.
 { rewrite -(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal view). exact Reset. }
 have Node:=V.view_nodes view 43654%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 41517%num)(@Eref VarOrder.T 41543%num))ltac:(member).
 have Zero:is_zero(Store.acc 43654%num(A.lane_store view))=true.
 { case Valid:(is_zero(Store.acc 41496%num(A.lane_store view))).
   - have[CSR _]:=CSRInstructionValidPortGate.CSRInstructionValidPortGate.inactive_ports view Valid.
     have[_ Value]:=P.node_legacy _ _ _ _ _ _ _ Node Logic.eq_refl.
     rewrite value_binary !P.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
     rewrite(B.field_type view 41517%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto))(B.field_type view 41543%num(Fuint 1)ltac:(cbn[B.fields List.In];tauto))in Value.
     rewrite Value. apply W.zero_fit. apply W.zero_band_uint_right. by rewrite CSR.
   - have Raw:=raise_zero_instruction_pf(Clear RootReset Valid).
     exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_band_zero_left view 43654%num 41517%num 41543%num ltac:(member)Raw). }
 exact(MscratchWriteOwnerSignal.MscratchWriteOwnerSignal.node_ref_zero view 43130%num 43654%num ltac:(member)Zero).
Qed.
Theorem misalignment_clear:
 D.dut_clear(A.lane_store view) ->is_zero(Store.acc 41544%num(A.lane_store view))=true ->Store.acc 44938%num(A.lane_store view)=zeros 3 ->
 Store.acc 44971%num(A.lane_store view)=[::false] /\Store.acc 44972%num(A.lane_store view)=[::false].
Proof.
 move=>Clear Reset Idle.
 case Valid:(is_zero(Store.acc 41496%num(A.lane_store view))).
 - have[_ LSU]:=CSRInstructionValidPortGate.CSRInstructionValidPortGate.inactive_ports view Valid.
   have Disabled:=CSRMscratchLSUMisalignment.CSRMscratchLSUMisalignment.idle_no_input_inner_disabled view Idle LSU.
   exact(CSRMscratchLSUMisalignment.CSRMscratchLSUMisalignment.inner_disabled_no_misalignment view Disabled).
 - have RootReset:is_zero(Store.acc 1297%num(A.lane_store view))=true.
   { rewrite -(MscratchPhaseControl.MscratchPhaseControl.csr_reset_equal view). exact Reset. }
   have NoRaise:=Clear RootReset Valid.
   have[b44971 E44971]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 44971%num 45247%num ltac:(member)(M.type1 view 44971%num ltac:(vm_compute;reflexivity)).
   have[b44972 E44972]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 44972%num 45248%num ltac:(member)(M.type1 view 44972%num ltac:(vm_compute;reflexivity)).
   destruct b44971,b44972;try(exfalso;have Raised:=M.misalignment_exception view ltac:(first[left;exact E44971|right;exact E44972]);rewrite Raised in NoRaise;discriminate NoRaise).
   exact(conj E44971 E44972).
Qed.
End Actual.
End CSRNoExceptionWriterCauses.
Print Assumptions CSRNoExceptionWriterCauses.instruction_pf_clear.
Print Assumptions CSRNoExceptionWriterCauses.misalignment_clear.
