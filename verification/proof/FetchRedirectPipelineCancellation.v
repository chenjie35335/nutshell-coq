From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require WBRedirectBindings FetchRedirectLiveWBTypes ReferenceRFActiveEffectBindings PipelineEmptyWBNoFlushBindings WBRedirectFlush EffectiveWriteIntent ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone EXWBCheckerTokenStep.
Module FetchRedirectPipelineCancellation.






Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending.
Local Lemma raw_port_pending:List.In NutCoreModel.lo_module_0_stmt_56561(LoCircuit.LoCircuit.pending NutCoreModel.lo_module_0_stmts).
Proof.
 apply WBRedirectBindings.WBRedirectBindings.control_equation_pending.
 cbn [WBRedirectBindings.WBRedirectBindings.control_equation_statements List.In].
 right. right. left. reflexivity.
Qed.
Local Opaque NutCoreModel.lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.control_equation_pending;cbn[PipelineEmptyWBNoFlushBindings.PipelineEmptyWBNoFlushBindings.control_equation_statements List.In];tauto.
Ltac typ:=apply FetchRedirectLiveWBTypes.FetchRedirectLiveWBTypes.field_type;cbn[FetchRedirectLiveWBTypes.FetchRedirectLiveWBTypes.fields List.In];tauto.
Theorem redirect_sources{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 7915%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.active(ActualRegisterLane.ActualRegisterLane.lane_store view)7921%num=true.
Proof.
 move=>Redirect.
 have[raw Raw]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 7915%num 7556%num raw_port_pending ltac:(typ).
 have Gate:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 8609%num 7915%num 7921%num raw(EXWBCheckerTokenStep.EXWBCheckerTokenStep.active(ActualRegisterLane.ActualRegisterLane.lane_store view)7921%num)ltac:(member)ltac:(typ)ltac:(typ)Raw(EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_valid_boolean view).
 have Route:Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 8609%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 46584%num 1324%num 1 ltac:(member)ltac:(typ))
   (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1324%num 1323%num 1 ltac:(member)ltac:(typ))
   (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1323%num 8159%num 1 ltac:(member)ltac:(typ))
   (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 8159%num 8609%num 1 ltac:(member)ltac:(typ))!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity. }
 rewrite Route Gate in Redirect.
 destruct raw;case Active:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.active(ActualRegisterLane.ActualRegisterLane.lane_store view)7921%num)in Redirect;try discriminate Redirect;exact(conj Raw Active).
Qed.
Theorem next_slots_empty{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k tokens:
 Store.acc 46584%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=None /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=None.
Proof.
 move=>Redirect. have[Raw Active]:=redirect_sources view Redirect.
 have[_[EX WB]]:=WBRedirectFlush.WBRedirectFlush.redirected_wb_flush view Raw.
 change(Store.acc 8381%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::EXWBCheckerTokenStep.EXWBCheckerTokenStep.active(ActualRegisterLane.ActualRegisterLane.lane_store view)7921%num])in EX.
 change(Store.acc 8320%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::EXWBCheckerTokenStep.EXWBCheckerTokenStep.active(ActualRegisterLane.ActualRegisterLane.lane_store view)7921%num])in WB.
 rewrite Active in EX.
 rewrite Active in WB.
 unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. rewrite EX WB /= ?andbF.
 case:(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));split;reflexivity.
Qed.
Print Assumptions redirect_sources.
Print Assumptions next_slots_empty.
End FetchRedirectPipelineCancellation.
