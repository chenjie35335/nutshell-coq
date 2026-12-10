From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts TypeFlowCertificates.
From NutProof Require DUTMisalignmentException DUTMisalignmentExceptionBindings CSRExceptionPayloadPortsBindings ParameterizedRFTransitionCone.
Module DUTExceptionPayloadFaultInverse.
Module M:=DUTMisalignmentException.DUTMisalignmentException.
Module B:=DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.
Module PB:=CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition targets2:seq VarOrder.T:=[::43283%num;43284%num;43291%num;43292%num].
Definition targets4:seq VarOrder.T:=[::43281%num;43282%num;43287%num;43288%num].
Lemma flow2:check_type_targets targets2(Fuint 2)(propagate_node_types B.type_nodes(frontier_type_table B.frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma flow4:check_type_targets targets4(Fuint 4)(propagate_node_types B.type_nodes(frontier_type_table B.frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.control_equation_pending;cbn[B.control_equation_statements List.In];tauto.
Ltac port_member:=apply PB.pending;cbn[PB.statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma type2 id:id\in targets2=true ->TE.vtyp id(V.view_types view)=Fuint 2.
Proof. exact(M.actual_type view 2 targets2 flow2 id). Qed.
Lemma type4 id:id\in targets4=true ->TE.vtyp id(V.view_types view)=Fuint 4.
Proof. exact(M.actual_type view 4 targets4 flow4 id). Qed.
Theorem vector_clear:
 is_zero(Store.acc 42038%num(A.lane_store view))=true ->
 is_zero(Store.acc 43251%num(A.lane_store view))=true.
Proof.
 move=>Clear.
 have[_ Value]:=P.node_legacy choices phase[::]_ _ 42038%num _
 (V.view_nodes view 42038%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43251%num))ltac:(member))Logic.eq_refl.
 change(Store.acc 42038%num(A.lane_store view)=C.fit(Fuint 1)[::foldr orb false(Store.acc 43251%num(A.lane_store view))])in Value.
 rewrite M.fold_or_zero in Value.
 change(Store.acc 42038%num(A.lane_store view)=[:: ~~is_zero(Store.acc 43251%num(A.lane_store view))])in Value.
 rewrite Value in Clear. case Zero:(is_zero(Store.acc 43251%num(A.lane_store view)))in Clear|-*;first reflexivity.
 discriminate Clear.
Qed.
(* The input exception vector is ORed with the CSR-generated vector. A
   cleared actual exception reduction therefore clears both preserved frontend
   fault ports, independently of FU, privilege and the other exception causes. *)
Theorem frontend_fault_ports_clear:
 is_zero(Store.acc 42038%num(A.lane_store view))=true ->
 is_zero(Store.acc 41517%num(A.lane_store view))=true /\
 is_zero(Store.acc 41530%num(A.lane_store view))=true.
Proof.
 move=>Clear. have ZVector:=vector_clear Clear.
 have W43277:=M.node_width view 43277%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43280%num)) (@Eref VarOrder.T (43279%num))) 16 ltac:(member)(M.type16 view 43277%num ltac:(reflexivity)).
 have W43278:=M.node_width view 43278%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43294%num)) (@Eref VarOrder.T (43293%num))) 16 ltac:(member)(M.type16 view 43278%num ltac:(reflexivity)).
 have W43279:=M.node_width view 43279%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43288%num)) (@Eref VarOrder.T (43287%num))) 8 ltac:(member)(M.type8 view 43279%num ltac:(reflexivity)).
 have W43280:=M.node_width view 43280%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43282%num)) (@Eref VarOrder.T (43281%num))) 8 ltac:(member)(M.type8 view 43280%num ltac:(reflexivity)).
 have W43281:=M.node_width view 43281%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43286%num)) (@Eref VarOrder.T (43285%num))) 4 ltac:(member)(type4 43281%num ltac:(reflexivity)).
 have W43282:=M.node_width view 43282%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43284%num)) (@Eref VarOrder.T (43283%num))) 4 ltac:(member)(type4 43282%num ltac:(reflexivity)).
 have W43287:=M.node_width view 43287%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43292%num)) (@Eref VarOrder.T (43291%num))) 4 ltac:(member)(type4 43287%num ltac:(reflexivity)).
 have W43288:=M.node_width view 43288%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43290%num)) (@Eref VarOrder.T (43289%num))) 4 ltac:(member)(type4 43288%num ltac:(reflexivity)).
 have W43283:=M.node_width view 43283%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41516%num)) (@Eref VarOrder.T (41517%num))) 2 ltac:(member)(type2 43283%num ltac:(reflexivity)).
 have W43284:=M.node_width view 43284%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41514%num)) (@Eref VarOrder.T (41515%num))) 2 ltac:(member)(type2 43284%num ltac:(reflexivity)).
 have W43291:=M.node_width view 43291%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41530%num)) (@Eref VarOrder.T (41531%num))) 2 ltac:(member)(type2 43291%num ltac:(reflexivity)).
 have W43292:=M.node_width view 43292%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41528%num)) (@Eref VarOrder.T (41529%num))) 2 ltac:(member)(type2 43292%num ltac:(reflexivity)).
 have T41516:=M.frontier_type view 41516%num(Fuint 1)ltac:(cbn[B.frontier List.In];tauto).
 have W41516:=M.wire_width view 41516%num 7989%num 1 ltac:(port_member)T41516.
 have T41517:=M.frontier_type view 41517%num(Fuint 1)ltac:(cbn[B.frontier List.In];tauto).
 have W41517:=M.wire_width view 41517%num 7990%num 1 ltac:(port_member)T41517.
 have T41530:=M.frontier_type view 41530%num(Fuint 1)ltac:(cbn[B.frontier List.In];tauto).
 have W41530:=M.wire_width view 41530%num 8001%num 1 ltac:(port_member)T41530.
 have T41531:=M.frontier_type view 41531%num(Fuint 1)ltac:(cbn[B.frontier List.In];tauto).
 have W41531:=M.wire_width view 41531%num 8002%num 1 ltac:(port_member)T41531.
 have Or:=M.or_zero16 view 43251%num 43278%num 43277%num ltac:(member)
 (M.type16 view 43278%num ltac:(reflexivity))(M.type16 view 43277%num ltac:(reflexivity))W43278 W43277.
 rewrite Or in ZVector. move/andP:ZVector=>[ZCSR Z43277].
 have Cat43277:=M.cat_zero view 43277%num 43280%num 43279%num 8 8 ltac:(member)(M.type8 view 43280%num ltac:(reflexivity)) (M.type8 view 43279%num ltac:(reflexivity)) W43280 W43279.
 rewrite Cat43277 in Z43277. move/andP:Z43277=>[Z43279 Z43280].
 have Cat43280:=M.cat_zero view 43280%num 43282%num 43281%num 4 4 ltac:(member)(type4 43282%num ltac:(reflexivity)) (type4 43281%num ltac:(reflexivity)) W43282 W43281.
 rewrite Cat43280 in Z43280. move/andP:Z43280=>[Z43281 Z43282].
 have Cat43282:=M.cat_zero view 43282%num 43284%num 43283%num 2 2 ltac:(member)(type2 43284%num ltac:(reflexivity)) (type2 43283%num ltac:(reflexivity)) W43284 W43283.
 rewrite Cat43282 in Z43282. move/andP:Z43282=>[Z43283 Z43284].
 have Cat43283:=M.cat_zero view 43283%num 41516%num 41517%num 1 1 ltac:(member)T41516 T41517 W41516 W41517.
 rewrite Cat43283 in Z43283. move/andP:Z43283=>[Z41517 Z41516].
 have Cat43279:=M.cat_zero view 43279%num 43288%num 43287%num 4 4 ltac:(member)(type4 43288%num ltac:(reflexivity)) (type4 43287%num ltac:(reflexivity)) W43288 W43287.
 rewrite Cat43279 in Z43279. move/andP:Z43279=>[Z43287 Z43288].
 have Cat43287:=M.cat_zero view 43287%num 43292%num 43291%num 2 2 ltac:(member)(type2 43292%num ltac:(reflexivity)) (type2 43291%num ltac:(reflexivity)) W43292 W43291.
 rewrite Cat43287 in Z43287. move/andP:Z43287=>[Z43291 Z43292].
 have Cat43291:=M.cat_zero view 43291%num 41530%num 41531%num 1 1 ltac:(member)T41530 T41531 W41530 W41531.
 rewrite Cat43291 in Z43291. move/andP:Z43291=>[Z41531 Z41530].
 exact(conj Z41517 Z41530).
Qed.
End Actual.
Print Assumptions frontend_fault_ports_clear.
End DUTExceptionPayloadFaultInverse.
