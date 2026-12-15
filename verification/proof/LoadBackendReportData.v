From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require LoadDataQueueDriverBindings LoadDataQueueDriverView DUTLSUResponseRoute.
Module LoadBackendReportData.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=unfold NutProof.LoadDataQueueDriverBindings.LoadDataQueueDriverBindings.statements;repeat(first[left;reflexivity|right]).
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view.
Lemma mux_zero64 sink condition source:
 List.In(@Snode VarOrder.T sink(@Emux VarOrder.T(@Eref VarOrder.T condition)(@Eref VarOrder.T source)(@Econst VarOrder.T(Fuint 1)[::false])))NutProof.LoadDataQueueDriverBindings.LoadDataQueueDriverBindings.statements ->
 TE.vtyp source(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 ->
 TE.vtyp sink(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 /\
 Store.acc sink store=(if is_zero(Store.acc condition store)then zeros 64 else firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc source store)).
Proof.
 move=>Member SourceType.
 have N:=NutProof.LoadDataQueueDriverView.LoadDataQueueDriverView.equation view sink _ Member.
 have[WireType Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ N Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr]in WireType.
 rewrite SourceType in WireType. split;first exact WireType.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite SourceType !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 change(Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(if ~~is_zero(Store.acc condition store)then zext 0(Store.acc source store)else zext 63(zext 0[::false])))in Value.
 rewrite !zext0 in Value.
 case Gate:(is_zero(Store.acc condition store))in Value|-*;exact Value.
Qed.
Theorem actual_report_cases:
 Store.acc 1791%num store=
 if is_zero(Store.acc 1808%num store)then zeros 64 else
 if is_zero(Store.acc 13%num store)then zeros 64 else firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1064%num store).
Proof.
 have RawType:TE.vtyp 1064%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
 { apply NutProof.LoadDataQueueDriverBindings.LoadDataQueueDriverBindings.wire_type;unfold NutProof.LoadDataQueueDriverBindings.LoadDataQueueDriverBindings.wires;cbn[List.In];tauto. }
 have[ReadType Read]:=mux_zero64 1815%num 13%num 1064%num ltac:(member)RawType.
 have[ReportType Report]:=mux_zero64 1792%num 1808%num 1815%num ltac:(member)ReadType.
 have Alias:=NutProof.LoadDataQueueDriverView.LoadDataQueueDriverView.node_alias view 1791%num 1792%num 64 ltac:(member)ReportType.
 rewrite Alias Report.
 case:(is_zero(Store.acc 1808%num store));first reflexivity.
 rewrite Read. case:(is_zero(Store.acc 13%num store));first reflexivity.
 by rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
(* This local classification retains the actual non-read and no-response
   branches. Accepted queue ownership is established separately by history. *)
Theorem response_report_cases:
 Store.acc 1791%num store=
 if is_zero(Store.acc 44946%num store)then zeros 64 else
 if is_zero(Store.acc 13%num store)then zeros 64 else firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1064%num store).
Proof. rewrite actual_report_cases DUTLSUResponseRoute.DUTLSUResponseRoute.report_fire_is_inner_response. reflexivity. Qed.
End Actual.
Print Assumptions response_report_cases.
End LoadBackendReportData.
