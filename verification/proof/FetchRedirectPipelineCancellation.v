From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FetchRedirectLiveWBOwner WBRedirectFlush EffectiveWriteIntent ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone EXWBCheckerTokenStep.
Module FetchRedirectPipelineCancellation.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module B:=FetchRedirectLiveWBOwner.FetchRedirectLiveWBOwner.
Local Opaque NutCoreModel.lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.pending;cbn[B.statements List.In];tauto.
Ltac typ:=apply B.field_type;cbn[B.fields List.In];tauto.
Theorem redirect_sources{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 Store.acc 46584%num(A.lane_store view)=[::true] ->
 Store.acc 7915%num(A.lane_store view)=[::true] /\T.active(A.lane_store view)7921%num=true.
Proof.
 move=>Redirect. have Active:=B.actual_redirect_valid view Redirect.
 have[raw Raw]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit view 7915%num 7556%num ltac:(member)ltac:(typ).
 have Gate:=EffectiveWriteIntent.EffectiveWriteIntent.band_value view 8609%num 7915%num 7921%num raw(T.active(A.lane_store view)7921%num)ltac:(member)ltac:(typ)ltac:(typ)Raw(T.wb_valid_boolean view).
 have Route:Store.acc 46584%num(A.lane_store view)=C.fit(Fuint 1)(Store.acc 8609%num(A.lane_store view)).
 { rewrite(A.lane_reference_connection view 46584%num 1324%num 1 ltac:(member)ltac:(typ))
   (A.lane_reference_connection view 1324%num 1323%num 1 ltac:(member)ltac:(typ))
   (A.lane_reference_connection view 1323%num 8159%num 1 ltac:(member)ltac:(typ))
   (A.lane_reference_connection view 8159%num 8609%num 1 ltac:(member)ltac:(typ))!P.fit_idempotent. reflexivity. }
 rewrite Route Gate Active in Redirect. destruct raw;last discriminate Redirect. exact(conj Raw Active).
Qed.
Theorem next_slots_empty{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)k tokens:
 Store.acc 46584%num(A.lane_store view)=[::true] ->
 T.ex_token(T.advance_tokens k(A.lane_store view)tokens)=None /\
 T.wb_token(T.advance_tokens k(A.lane_store view)tokens)=None.
Proof.
 move=>Redirect. have[Raw Active]:=redirect_sources view Redirect.
 have[_[EX WB]]:=WBRedirectFlush.WBRedirectFlush.redirected_wb_flush view Raw.
 change(Store.acc 8381%num(A.lane_store view)=[::T.active(A.lane_store view)7921%num])in EX.
 change(Store.acc 8320%num(A.lane_store view)=[::T.active(A.lane_store view)7921%num])in WB.
 rewrite Active in EX.
 rewrite Active in WB.
 unfold T.advance_tokens. cbn[T.ex_token T.wb_token]. rewrite EX WB /= ?andbF.
 case:(is_zero(Store.acc 1297%num(A.lane_store view)));split;reflexivity.
Qed.
Print Assumptions redirect_sources.
Print Assumptions next_slots_empty.
End FetchRedirectPipelineCancellation.
