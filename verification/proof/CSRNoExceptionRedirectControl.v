From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics.
Module CSRNoExceptionRedirectControl.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module M:=ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.
Module F:=ValueFlowCertificates.ValueFlowCertificates.
Module T:=ValueFlowTypedTargets.ValueFlowTypedTargets.
Definition nodes:seq C.stmt :=[::lo_module_0_stmt_19708;lo_module_0_stmt_19710;lo_module_0_stmt_19711;lo_module_0_stmt_19712;lo_module_0_stmt_19713;lo_module_0_stmt_19715;lo_module_0_stmt_19716;lo_module_0_stmt_19717;lo_module_0_stmt_20092;lo_module_0_stmt_20093;lo_module_0_stmt_20094;lo_module_0_stmt_20095;lo_module_0_stmt_20096;lo_module_0_stmt_20097;lo_module_0_stmt_20098;lo_module_0_stmt_20099;lo_module_0_stmt_20100;lo_module_0_stmt_20101;lo_module_0_stmt_20190].
Definition front (br:bool)(priv:nat)(port guard:bool):seq(VarOrder.T*(fgtyp*bits)):=
[::(43683%num,(Fuint 12,if br then from_N 12 1 else from_N 12 0));(41960%num,(Fuint 2,from_nat 2 priv));(41494%num,(Fuint 1,[::false]));(41543%num,(Fuint 1,[::port]));(43698%num,(Fuint 1,[::guard]));(43694%num,(Fuint 1,[::guard]));(43245%num,(Fuint 1,[::guard]))].
Definition outputs(br:bool)(priv:nat)(port guard:bool):seq(VarOrder.T*(fgtyp*bits)):=
[::(43311%num,(Fuint 1,[::br&&port&&guard]));(43301%num,(Fuint 1,[::(priv==3)&& ~~br&&port&&guard]));(43303%num,(Fuint 1,[::(priv==1)&& ~~br&&port&&guard]));(43302%num,(Fuint 1,[::(priv==0)&& ~~br&&port&&guard]));(43244%num,(Fuint 1,[::port&&guard]))].
Lemma certificate br priv port guard:List.In priv[::0;1;3] ->
 all(fun target=>T.check_typed_value_target target.1 target.2.1 target.2.2(F.run_value_flow(front br priv port guard)nodes))(outputs br priv port guard)=true.
Proof. move=>[<-|[<-|[<-|Bad]]];try contradiction;destruct br,port,guard;vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp F.run_value_flow T.check_typed_value_target.
Section Actual.
Context{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma equations:List.Forall(F.actual_node_equation choices phase[::](V.view_types view)(A.lane_store view))nodes.
Proof.
 constructor;[exact(M.equation view(153,124) _ _ (erefl _)(erefl true))|].
 constructor;[exact(M.equation view(153,126) _ _ (erefl _)(erefl true))|].
 constructor;[exact(M.equation view(153,127) _ _ (erefl _)(erefl true))|].
 constructor;[exact(M.equation view(154,0) _ _ (erefl _)(erefl true))|].
 constructor;[exact(M.equation view(154,1) _ _ (erefl _)(erefl true))|].
 constructor;[exact(M.equation view(154,3) _ _ (erefl _)(erefl true))|].
 constructor;[exact(M.equation view(154,4) _ _ (erefl _)(erefl true))|].
 constructor;[exact(M.equation view(154,5) _ _ (erefl _)(erefl true))|].
 constructor;[exact(M.equation view(156,124) _ _ (erefl _)(erefl true))|].
 constructor;[exact(M.equation view(156,125) _ _ (erefl _)(erefl true))|].
 constructor;[exact(M.equation view(156,126) _ _ (erefl _)(erefl true))|].
 constructor;[exact(M.equation view(156,127) _ _ (erefl _)(erefl true))|].
 constructor;[exact(M.equation view(157,0) _ _ (erefl _)(erefl true))|].
 constructor;[exact(M.equation view(157,1) _ _ (erefl _)(erefl true))|].
 constructor;[exact(M.equation view(157,2) _ _ (erefl _)(erefl true))|].
 constructor;[exact(M.equation view(157,3) _ _ (erefl _)(erefl true))|].
 constructor;[exact(M.equation view(157,4) _ _ (erefl _)(erefl true))|].
 constructor;[exact(M.equation view(157,5) _ _ (erefl _)(erefl true))|].
 constructor;[exact(M.equation view(157,94) _ _ (erefl _)(erefl true))|].
 constructor.
Qed.
Theorem actual_clear br priv port guard:
 List.In priv[::0;1;3] ->F.frontier_facts(V.view_types view)(A.lane_store view)(front br priv port guard) ->
 is_zero(Store.acc 43311%num(A.lane_store view))=true ->
 is_zero(Store.acc 43301%num(A.lane_store view))=true ->
 is_zero(Store.acc 43303%num(A.lane_store view))=true ->
 is_zero(Store.acc 43302%num(A.lane_store view))=true ->
 Store.acc 43244%num(A.lane_store view)=[::false].
Proof.
 move=>Kind Front Break CallM CallS CallU.
 have Values:forall id word,List.In(id,(Fuint 1,word))(outputs br priv port guard) ->Store.acc id(A.lane_store view)=word.
 { move=>id word Member.
   have Check:T.check_typed_value_target id(Fuint 1)word(F.run_value_flow(front br priv port guard)nodes)=true.
   { exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (certificate br priv port guard Kind)Member). }
   exact(proj2(T.checked_typed_value_target_sound (front br priv port guard)nodes id(Fuint 1)word choices phase[::](V.view_types view)(A.lane_store view) Front equations Check)). }
 have B:=Values 43311%num _ ltac:(cbn[outputs List.In];tauto).
 have CM:=Values 43301%num _ ltac:(cbn[outputs List.In];tauto).
 have CS:=Values 43303%num _ ltac:(cbn[outputs List.In];tauto).
 have CU:=Values 43302%num _ ltac:(cbn[outputs List.In];tauto).
 have Out:=Values 43244%num _ ltac:(cbn[outputs List.In];tauto).
 rewrite B in Break. rewrite CM in CallM. rewrite CS in CallS. rewrite CU in CallU.
 destruct Kind as[Equal|[Equal|[Equal|Bad]]];try contradiction;subst priv;destruct br,port,guard;try discriminate;exact Out.
Qed.
End Actual.
Print Assumptions actual_clear.
End CSRNoExceptionRedirectControl.
