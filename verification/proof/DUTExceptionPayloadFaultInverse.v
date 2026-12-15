From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts TypeFlowCertificates.
From NutProof Require DUTMisalignmentException DUTMisalignmentExceptionBindings CSRExceptionPayloadPortsBindings ParameterizedRFTransitionCone.
Module DUTExceptionPayloadFaultInverse.







Definition targets2:seq VarOrder.T:=[::43283%num;43284%num;43291%num;43292%num].
Definition targets4:seq VarOrder.T:=[::43281%num;43282%num;43287%num;43288%num].
Lemma flow2:check_type_targets targets2(Fuint 2)(propagate_node_types NutProof.DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes(frontier_type_table NutProof.DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma flow4:check_type_targets targets4(Fuint 4)(propagate_node_types NutProof.DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.type_nodes(frontier_type_table NutProof.DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier))=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.control_equation_pending;cbn[NutProof.DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.control_equation_statements List.In];tauto.
Ltac port_member:=apply NutProof.CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.pending;cbn[NutProof.CSRExceptionPayloadPortsBindings.CSRExceptionPayloadPortsBindings.statements List.In];tauto.
Section Actual.
Context{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type2 id:id\in targets2=true ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. exact(NutProof.DUTMisalignmentException.DUTMisalignmentException.actual_type view 2 targets2 flow2 id). Qed.
Lemma type4 id:id\in targets4=true ->TE.vtyp id(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4.
Proof. exact(NutProof.DUTMisalignmentException.DUTMisalignmentException.actual_type view 4 targets4 flow4 id). Qed.
Theorem vector_clear:
 is_zero(Store.acc 42038%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 43251%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Clear.
 have[_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ 42038%num _
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42038%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43251%num))ltac:(member))Logic.eq_refl.
 change(Store.acc 42038%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)[::foldr orb false(Store.acc 43251%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))])in Value.
 rewrite NutProof.DUTMisalignmentException.DUTMisalignmentException.fold_or_zero in Value.
 change(Store.acc 42038%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[:: ~~is_zero(Store.acc 43251%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))])in Value.
 rewrite Value in Clear. case Zero:(is_zero(Store.acc 43251%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Clear|-*;first reflexivity.
 discriminate Clear.
Qed.
(* The input exception vector is ORed with the CSR-generated vector. A
   cleared actual exception reduction therefore clears both preserved frontend
   fault ports, independently of FU, privilege and the other exception causes. *)
Theorem frontend_fault_ports_clear:
 is_zero(Store.acc 42038%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 41517%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 41530%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Clear. have ZVector:=vector_clear Clear.
 have W43277:=NutProof.DUTMisalignmentException.DUTMisalignmentException.node_width view 43277%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43280%num)) (@Eref VarOrder.T (43279%num))) 16 ltac:(member)(NutProof.DUTMisalignmentException.DUTMisalignmentException.type16 view 43277%num ltac:(reflexivity)).
 have W43278:=NutProof.DUTMisalignmentException.DUTMisalignmentException.node_width view 43278%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43294%num)) (@Eref VarOrder.T (43293%num))) 16 ltac:(member)(NutProof.DUTMisalignmentException.DUTMisalignmentException.type16 view 43278%num ltac:(reflexivity)).
 have W43279:=NutProof.DUTMisalignmentException.DUTMisalignmentException.node_width view 43279%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43288%num)) (@Eref VarOrder.T (43287%num))) 8 ltac:(member)(NutProof.DUTMisalignmentException.DUTMisalignmentException.type8 view 43279%num ltac:(reflexivity)).
 have W43280:=NutProof.DUTMisalignmentException.DUTMisalignmentException.node_width view 43280%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43282%num)) (@Eref VarOrder.T (43281%num))) 8 ltac:(member)(NutProof.DUTMisalignmentException.DUTMisalignmentException.type8 view 43280%num ltac:(reflexivity)).
 have W43281:=NutProof.DUTMisalignmentException.DUTMisalignmentException.node_width view 43281%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43286%num)) (@Eref VarOrder.T (43285%num))) 4 ltac:(member)(type4 43281%num ltac:(reflexivity)).
 have W43282:=NutProof.DUTMisalignmentException.DUTMisalignmentException.node_width view 43282%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43284%num)) (@Eref VarOrder.T (43283%num))) 4 ltac:(member)(type4 43282%num ltac:(reflexivity)).
 have W43287:=NutProof.DUTMisalignmentException.DUTMisalignmentException.node_width view 43287%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43292%num)) (@Eref VarOrder.T (43291%num))) 4 ltac:(member)(type4 43287%num ltac:(reflexivity)).
 have W43288:=NutProof.DUTMisalignmentException.DUTMisalignmentException.node_width view 43288%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43290%num)) (@Eref VarOrder.T (43289%num))) 4 ltac:(member)(type4 43288%num ltac:(reflexivity)).
 have W43283:=NutProof.DUTMisalignmentException.DUTMisalignmentException.node_width view 43283%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41516%num)) (@Eref VarOrder.T (41517%num))) 2 ltac:(member)(type2 43283%num ltac:(reflexivity)).
 have W43284:=NutProof.DUTMisalignmentException.DUTMisalignmentException.node_width view 43284%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41514%num)) (@Eref VarOrder.T (41515%num))) 2 ltac:(member)(type2 43284%num ltac:(reflexivity)).
 have W43291:=NutProof.DUTMisalignmentException.DUTMisalignmentException.node_width view 43291%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41530%num)) (@Eref VarOrder.T (41531%num))) 2 ltac:(member)(type2 43291%num ltac:(reflexivity)).
 have W43292:=NutProof.DUTMisalignmentException.DUTMisalignmentException.node_width view 43292%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (41528%num)) (@Eref VarOrder.T (41529%num))) 2 ltac:(member)(type2 43292%num ltac:(reflexivity)).
 have T41516:=NutProof.DUTMisalignmentException.DUTMisalignmentException.frontier_type view 41516%num(Fuint 1)ltac:(cbn[NutProof.DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier List.In];tauto).
 have W41516:=NutProof.DUTMisalignmentException.DUTMisalignmentException.wire_width view 41516%num 7989%num 1 ltac:(port_member)T41516.
 have T41517:=NutProof.DUTMisalignmentException.DUTMisalignmentException.frontier_type view 41517%num(Fuint 1)ltac:(cbn[NutProof.DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier List.In];tauto).
 have W41517:=NutProof.DUTMisalignmentException.DUTMisalignmentException.wire_width view 41517%num 7990%num 1 ltac:(port_member)T41517.
 have T41530:=NutProof.DUTMisalignmentException.DUTMisalignmentException.frontier_type view 41530%num(Fuint 1)ltac:(cbn[NutProof.DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier List.In];tauto).
 have W41530:=NutProof.DUTMisalignmentException.DUTMisalignmentException.wire_width view 41530%num 8001%num 1 ltac:(port_member)T41530.
 have T41531:=NutProof.DUTMisalignmentException.DUTMisalignmentException.frontier_type view 41531%num(Fuint 1)ltac:(cbn[NutProof.DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.frontier List.In];tauto).
 have W41531:=NutProof.DUTMisalignmentException.DUTMisalignmentException.wire_width view 41531%num 8002%num 1 ltac:(port_member)T41531.
 have Or:=NutProof.DUTMisalignmentException.DUTMisalignmentException.or_zero16 view 43251%num 43278%num 43277%num ltac:(member)
 (NutProof.DUTMisalignmentException.DUTMisalignmentException.type16 view 43278%num ltac:(reflexivity))(NutProof.DUTMisalignmentException.DUTMisalignmentException.type16 view 43277%num ltac:(reflexivity))W43278 W43277.
 rewrite Or in ZVector. move/andP:ZVector=>[ZCSR Z43277].
 have Cat43277:=NutProof.DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43277%num 43280%num 43279%num 8 8 ltac:(member)(NutProof.DUTMisalignmentException.DUTMisalignmentException.type8 view 43280%num ltac:(reflexivity)) (NutProof.DUTMisalignmentException.DUTMisalignmentException.type8 view 43279%num ltac:(reflexivity)) W43280 W43279.
 rewrite Cat43277 in Z43277. move/andP:Z43277=>[Z43279 Z43280].
 have Cat43280:=NutProof.DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43280%num 43282%num 43281%num 4 4 ltac:(member)(type4 43282%num ltac:(reflexivity)) (type4 43281%num ltac:(reflexivity)) W43282 W43281.
 rewrite Cat43280 in Z43280. move/andP:Z43280=>[Z43281 Z43282].
 have Cat43282:=NutProof.DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43282%num 43284%num 43283%num 2 2 ltac:(member)(type2 43284%num ltac:(reflexivity)) (type2 43283%num ltac:(reflexivity)) W43284 W43283.
 rewrite Cat43282 in Z43282. move/andP:Z43282=>[Z43283 Z43284].
 have Cat43283:=NutProof.DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43283%num 41516%num 41517%num 1 1 ltac:(member)T41516 T41517 W41516 W41517.
 rewrite Cat43283 in Z43283. move/andP:Z43283=>[Z41517 Z41516].
 have Cat43279:=NutProof.DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43279%num 43288%num 43287%num 4 4 ltac:(member)(type4 43288%num ltac:(reflexivity)) (type4 43287%num ltac:(reflexivity)) W43288 W43287.
 rewrite Cat43279 in Z43279. move/andP:Z43279=>[Z43287 Z43288].
 have Cat43287:=NutProof.DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43287%num 43292%num 43291%num 2 2 ltac:(member)(type2 43292%num ltac:(reflexivity)) (type2 43291%num ltac:(reflexivity)) W43292 W43291.
 rewrite Cat43287 in Z43287. move/andP:Z43287=>[Z43291 Z43292].
 have Cat43291:=NutProof.DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43291%num 41530%num 41531%num 1 1 ltac:(member)T41530 T41531 W41530 W41531.
 rewrite Cat43291 in Z43291. move/andP:Z43291=>[Z41531 Z41530].
 exact(conj Z41517 Z41530).
Qed.
End Actual.
Print Assumptions frontend_fault_ports_clear.
End DUTExceptionPayloadFaultInverse.
