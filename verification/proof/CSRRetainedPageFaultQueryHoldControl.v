From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CSRRetainedPageFaultQueryHoldBindings DUTMemoryRequestPipelineReturnValueBase BooleanNodeInactive BooleanNodeZero RFWriteCone ParameterizedRFTransitionCone.
Module CSRRetainedPageFaultQueryHoldControl.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env firrtl.LoCircuit.LoCircuit.reg_ids Store.acc TE.vtyp.
Lemma fit_inactive word:is_zero word=true ->firrtl.LoCircuit.LoCircuit.fit(Fuint 1)word=[::false].
Proof.
 move=>Zero. rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. destruct word as[|bit tail];first reflexivity.
 rewrite is_zero_cons in Zero. move/andP:Zero=>[/eqP Same _]. subst bit. by rewrite low_cons low0.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac pending:=apply NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.statement_pending;cbn[NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.statements List.In];tauto.
Ltac field:=apply NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.field_type;cbn[NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.typed_fields List.In];tauto.
Let N4959:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4959%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4947%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(pending).
Let N4955:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4955%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (4936%num)) (@Eref VarOrder.T (4959%num))) ltac:(pending).
Let N4954:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4954%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4956%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(pending).
Let N4953:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4953%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (4298%num)) (@Econst VarOrder.T (Fuint 3) [:: false; false; true])) ltac:(pending).
Let N4952:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4952%num (@Emux VarOrder.T (@Eref VarOrder.T (4955%num)) (@Eref VarOrder.T (4954%num)) (@Eref VarOrder.T (4953%num))) ltac:(pending).
Let N4325:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4325%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3622%num)) (@Eref VarOrder.T (4952%num))) ltac:(pending).
Let N4934:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4934%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3616%num)) (@Eref VarOrder.T (3700%num))) ltac:(pending).
Let N4933:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4933%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (3643%num)) (@Eref VarOrder.T (3642%num))) ltac:(pending).
Let N4316:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4316%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (4934%num)) (@Eref VarOrder.T (4933%num))) ltac:(pending).
Theorem query_reset_alias:
 Store.acc 3623%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 107%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have Alias:=NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.reference view 3623%num 107%num 1 ltac:(cbn[NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.statements List.In];tauto)ltac:(cbn[NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.typed_fields List.In];tauto).
 have Input:=NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.reference view 107%num 2%num 1 ltac:(cbn[NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.statements List.In];tauto)ltac:(cbn[NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.typed_fields List.In];tauto).
 by rewrite Alias Input NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
Qed.
Theorem query_reset_off:
 is_zero(Store.acc 3623%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 107%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof. by rewrite query_reset_alias. Qed.
Theorem no_hit_non_return_query_hold mode:
 List.In mode[::0;1;2;3;5;6;7] ->
 Store.acc 4298%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 mode ->
 is_zero(Store.acc 4936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 4302%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 4300%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3731%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>Mode State NoHit LoadClear StoreClear.
 have[T59 _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)4959%num _ N4959(erefl true).
 change(TE.vtyp 4959%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T59.
 have[T54 _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)4954%num _ N4954(erefl true).
 change(TE.vtyp 4954%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T54.
 have[T53 Value53]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)4953%num _ N4953(erefl true).
 change(TE.vtyp 4953%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T53.
 have Zero53:Store.acc 4953%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { rewrite LoExpressionFacts.value_binary in Value53. cbn[LoFirrtl.type_of_fexpr]in Value53.
   rewrite(NutProof.DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4298 view)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref State in Value53.
   cbn[List.In]in Mode. repeat destruct Mode as[Same|Mode];try contradiction;subst mode;exact Value53. }
 have Zero55:=BooleanNodeInactive.BooleanNodeInactive.and_inactive choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)4955%num 4936%num 4959%num(NutProof.DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4936 view)T59 NoHit N4955.
 have[T52 Value52]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)4952%num _ N4952(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in T52. rewrite T54 T53 in T52.
 change(TE.vtyp 4952%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T52.
 have Zero52:Store.acc 4952%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { rewrite RFWriteCone.RFWriteCone.value_mux in Value52. cbn[LoFirrtl.type_of_fexpr]in Value52.
   rewrite T54 T53 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Zero55 Zero53 in Value52.
   change(Store.acc 4952%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in Value52.
   exact Value52. }

 have T22:TE.vtyp 3622%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have Zero25:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)4325%num 3622%num 4952%num T22 T52(or_intror Zero52)N4325.
 have Out:=NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.reference view 3700%num 4325%num 1 ltac:(cbn[NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.statements List.In];tauto)ltac:(cbn[NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.typed_fields List.In];tauto).
 have OutZero:Store.acc 3700%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite Out Zero25.
 have T16:TE.vtyp 3616%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have TOut:TE.vtyp 3700%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have Zero34:=BooleanNodeZero.BooleanNodeZero.and_zero choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)4934%num 3616%num 3700%num T16 TOut(or_intror OutZero)N4934.
 have TL:TE.vtyp 3643%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have TS:TE.vtyp 3642%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by field.
 have Load:=NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.reference view 3643%num 4302%num 1 ltac:(cbn[NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.statements List.In];tauto)ltac:(cbn[NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.typed_fields List.In];tauto).
 have StoreAlias:=NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.reference view 3642%num 4300%num 1 ltac:(cbn[NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.statements List.In];tauto)ltac:(cbn[NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.typed_fields List.In];tauto).
 have ZL:Store.acc 3643%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite Load(fit_inactive _ LoadClear).
 have ZS:Store.acc 3642%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] by rewrite StoreAlias(fit_inactive _ StoreClear).
 have Zero33:=BooleanNodeZero.BooleanNodeZero.or_zero choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)4933%num 3643%num 3642%num TL TS ZL ZS N4933.
 have[T34 _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)4934%num _ N4934(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in T34. rewrite T16 TOut in T34.
 have[T33 _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)4933%num _ N4933(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in T33. rewrite TL TS in T33.
 have Zero16:=BooleanNodeZero.BooleanNodeZero.or_zero choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)4316%num 4934%num 4933%num T34 T33 Zero34 Zero33 N4316.
 have Drop:=NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.reference view 3731%num 4316%num 1 ltac:(cbn[NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.statements List.In];tauto)ltac:(cbn[NutProof.CSRRetainedPageFaultQueryHoldBindings.CSRRetainedPageFaultQueryHoldBindings.typed_fields List.In];tauto).
 by rewrite Drop Zero16.
Qed.
End Actual.
Print Assumptions query_reset_alias.
Print Assumptions query_reset_off.
Print Assumptions no_hit_non_return_query_hold.
End CSRRetainedPageFaultQueryHoldControl.
