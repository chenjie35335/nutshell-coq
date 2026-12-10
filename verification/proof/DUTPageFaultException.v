From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTPageFaultExceptionBindings DUTPageFaultSources DUTMisalignmentException.
Module DUTPageFaultException.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member := apply DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.control_equation_pending;cbn[DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.control_equation_statements List.In];tauto.
Ltac old_member := apply DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.control_equation_pending;cbn[DUTMisalignmentExceptionBindings.DUTMisalignmentExceptionBindings.control_equation_statements List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma type1 id : id \in DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.targets1=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(DUTMisalignmentException.DUTMisalignmentException.actual_type view 1 _ DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.type_flow1 id). Qed.
Lemma type2 id : id \in DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.targets2=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2.
Proof. exact(DUTMisalignmentException.DUTMisalignmentException.actual_type view 2 _ DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.type_flow2 id). Qed.
Lemma type4 id : id \in DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.targets4=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 4.
Proof. exact(DUTMisalignmentException.DUTMisalignmentException.actual_type view 4 _ DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.type_flow4 id). Qed.
Lemma type8 id : id \in DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.targets8=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 8.
Proof. exact(DUTMisalignmentException.DUTMisalignmentException.actual_type view 8 _ DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.type_flow8 id). Qed.
Lemma type16 id : id \in DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.targets16=true -> TE.vtyp id(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 16.
Proof. exact(DUTMisalignmentException.DUTMisalignmentException.actual_type view 16 _ DUTPageFaultExceptionBindings.DUTPageFaultExceptionBindings.type_flow16 id). Qed.
Theorem pagefault_exception : Store.acc 44973%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 42038%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 intro Fault.
 have [load_pf[store_pf[Load[Store[Combined[LoadVector StoreVector]]]]]]:=DUTPageFaultSources.DUTPageFaultSources.shared_sources view.
 have W43204:size(Store.acc 43204%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite LoadVector.
 have W43202:size(Store.acc 43202%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite StoreVector.
 have W43203:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43203%num (@Econst VarOrder.T (Fuint 1) [:: false]) 1 ltac:(old_member)(type1 43203%num (erefl true)).
 have W43201:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43201%num (@Econst VarOrder.T (Fuint 1) [:: false]) 1 ltac:(old_member)(type1 43201%num (erefl true)).
 have W43297:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43297%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43204%num)) (@Eref VarOrder.T (43203%num))) 2 ltac:(old_member)(type2 43297%num (erefl true)).
 have W43298:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43298%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43202%num)) (@Eref VarOrder.T (43201%num))) 2 ltac:(old_member)(type2 43298%num (erefl true)).
 have W43296:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43296%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43298%num)) (@Eref VarOrder.T (43297%num))) 4 ltac:(old_member)(type4 43296%num (erefl true)).
 have W43295:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43295%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43300%num)) (@Eref VarOrder.T (43299%num))) 4 ltac:(old_member)(type4 43295%num (erefl true)).
 have W43294:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43294%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43296%num)) (@Eref VarOrder.T (43295%num))) 8 ltac:(old_member)(type8 43294%num (erefl true)).
 have W43293:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43293%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43305%num)) (@Eref VarOrder.T (43304%num))) 8 ltac:(old_member)(type8 43293%num (erefl true)).
 have W43278:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43278%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43294%num)) (@Eref VarOrder.T (43293%num))) 16 ltac:(old_member)(type16 43278%num (erefl true)).
 have W43277:=DUTMisalignmentException.DUTMisalignmentException.node_width view 43277%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (43280%num)) (@Eref VarOrder.T (43279%num))) 16 ltac:(old_member)(type16 43277%num (erefl true)).
 have Z43297:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43297%num 43204%num 43203%num 1 1 ltac:(member)(type1 43204%num (erefl true))(type1 43203%num (erefl true))W43204 W43203.
 have Z43298:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43298%num 43202%num 43201%num 1 1 ltac:(member)(type1 43202%num (erefl true))(type1 43201%num (erefl true))W43202 W43201.
 have Z43296:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43296%num 43298%num 43297%num 2 2 ltac:(member)(type2 43298%num (erefl true))(type2 43297%num (erefl true))W43298 W43297.
 have Z43294:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43294%num 43296%num 43295%num 4 4 ltac:(member)(type4 43296%num (erefl true))(type4 43295%num (erefl true))W43296 W43295.
 have Z43278:=DUTMisalignmentException.DUTMisalignmentException.cat_zero view 43278%num 43294%num 43293%num 8 8 ltac:(member)(type8 43294%num (erefl true))(type8 43293%num (erefl true))W43294 W43293.
 have Z43251:=DUTMisalignmentException.DUTMisalignmentException.or_zero16 view 43251%num 43278%num 43277%num ltac:(member)(type16 43278%num (erefl true))(type16 43277%num (erefl true))W43278 W43277.
 have Cases:load_pf=true \/ store_pf=true.
 { rewrite Combined in Fault. destruct load_pf,store_pf;try discriminate Fault;[left|left|right];reflexivity. }
 have Nonzero:is_zero(Store.acc 43278%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { destruct Cases as[IsLoad|IsStore].
   - rewrite IsLoad in LoadVector. by rewrite Z43278 Z43294 Z43296 Z43297 LoadVector /= ?andbF.
   - rewrite IsStore in StoreVector. by rewrite Z43278 Z43294 Z43296 Z43298 StoreVector /= ?andbF. }
 have Eq:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 42038%num (@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 43251%num))ltac:(member).
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ 42038%num _ Eq (erefl true).
 change(Store.acc 42038%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)[::foldr orb false(Store.acc 43251%num(ActualRegisterLane.ActualRegisterLane.lane_store view))])in Value.
 by rewrite DUTMisalignmentException.DUTMisalignmentException.fold_or_zero Z43251 Nonzero in Value.
Qed.
End Actual.
Print Assumptions pagefault_exception.
End DUTPageFaultException.
