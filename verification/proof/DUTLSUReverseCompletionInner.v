From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel LoExpressionFacts DUTLSExecIncompleteBindings ParameterizedRFTransitionCone BooleanNodeZero ActualRegisterLane.
From NutProof Require DUTMemoryArbiterHandshake DUTLSUResponseRoute DUTLSUOuterCompletion DUTMemoryPrelaunchNoTrap EXMemoryNormalPendingOwnerMinimalFacts DUTLSUNonAtomicInput DUTLSURequestProperties DUTLSExecIncomplete.
Module DUTLSUReverseCompletionInner.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply DUTLSExecIncompleteBindings.DUTLSExecIncompleteBindings.member_pending;cbn[DUTLSExecIncompleteBindings.DUTLSExecIncompleteBindings.statements List.In];tauto.
Ltac typ:=apply DUTLSExecIncompleteBindings.DUTLSExecIncompleteBindings.wire_type;cbn[DUTLSExecIncompleteBindings.DUTLSExecIncompleteBindings.wires List.In];tauto.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma early_incomplete mode : List.In mode [::0;1] ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 mode ->
 Store.acc 45249%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 45257%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 intros Member Word PF Load Store.
 have T45243:TE.vtyp 45243%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 by typ.
 have T44943:TE.vtyp 44943%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T44972:TE.vtyp 44972%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T44971:TE.vtyp 44971%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T44975:TE.vtyp 44975%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T44946:TE.vtyp 44946%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have N45249:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45249%num ((@Eref VarOrder.T (44943%num))) ltac:(member).
 have T45249:=proj1 N45249. cbn[LoFirrtl.type_of_fexpr] in T45249.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 in T45249.
 have N45426:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45426%num ((@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (45243%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]))) ltac:(member).
 have T45426:=proj1 N45426. cbn[LoFirrtl.type_of_fexpr] in T45426.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 in T45426.
 have N45425:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45425%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45249%num)) (@Eref VarOrder.T (45426%num)))) ltac:(member).
 have T45425:=proj1 N45425. cbn[LoFirrtl.type_of_fexpr] in T45425.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 in T45425.
 have N45424:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45424%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45425%num)) (@Eref VarOrder.T (44972%num)))) ltac:(member).
 have T45424:=proj1 N45424. cbn[LoFirrtl.type_of_fexpr] in T45424.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 in T45424.
 have N45419:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45419%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45424%num)) (@Eref VarOrder.T (44971%num)))) ltac:(member).
 have T45419:=proj1 N45419. cbn[LoFirrtl.type_of_fexpr] in T45419.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 in T45419.
 have N45421:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45421%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45243%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]))) ltac:(member).
 have T45421:=proj1 N45421. cbn[LoFirrtl.type_of_fexpr] in T45421.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 in T45421.
 have N45422:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45422%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45243%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]))) ltac:(member).
 have T45422:=proj1 N45422. cbn[LoFirrtl.type_of_fexpr] in T45422.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 in T45422.
 have N45423:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45423%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44975%num)) (@Eref VarOrder.T (44946%num)))) ltac:(member).
 have T45423:=proj1 N45423. cbn[LoFirrtl.type_of_fexpr] in T45423.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 in T45423.
 have N45420:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45420%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45423%num)) (@Eref VarOrder.T (45422%num)))) ltac:(member).
 have T45420:=proj1 N45420. cbn[LoFirrtl.type_of_fexpr] in T45420.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 in T45420.
 have N45418:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45418%num ((@Emux VarOrder.T (@Eref VarOrder.T (45304%num)) (@Eref VarOrder.T (45421%num)) (@Eref VarOrder.T (45420%num)))) ltac:(member).
 have T45418:=proj1 N45418. cbn[LoFirrtl.type_of_fexpr] in T45418.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 ?T45420 in T45418.
 have N45257:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45257%num ((@Emux VarOrder.T (@Eref VarOrder.T (45419%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (45418%num)))) ltac:(member).
 have T45257:=proj1 N45257. cbn[LoFirrtl.type_of_fexpr] in T45257.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 ?T45420 ?T45418 in T45257.

 have [_ E45426]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N45426 Logic.eq_refl.
 rewrite value_binary in E45426. cbn[LoFirrtl.type_of_fexpr]in E45426.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 ?T45420 ?T45418 ?T45257 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E45426.
 rewrite ?Word ?PF ?Load ?Store in E45426.
 have [_ E45425]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N45425 Logic.eq_refl.
 rewrite value_binary in E45425. cbn[LoFirrtl.type_of_fexpr]in E45425.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 ?T45420 ?T45418 ?T45257 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E45425.
 rewrite ?Word ?PF ?Load ?Store ?E45426 in E45425.
 have [_ E45424]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N45424 Logic.eq_refl.
 rewrite value_binary in E45424. cbn[LoFirrtl.type_of_fexpr]in E45424.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 ?T45420 ?T45418 ?T45257 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E45424.
 rewrite ?Word ?PF ?Load ?Store ?E45426 ?E45425 in E45424.
 have [_ E45419]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N45419 Logic.eq_refl.
 rewrite value_binary in E45419. cbn[LoFirrtl.type_of_fexpr]in E45419.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 ?T45420 ?T45418 ?T45257 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E45419.
 rewrite ?Word ?PF ?Load ?Store ?E45426 ?E45425 ?E45424 in E45419.
 have [_ E45421]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N45421 Logic.eq_refl.
 rewrite value_binary in E45421. cbn[LoFirrtl.type_of_fexpr]in E45421.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 ?T45420 ?T45418 ?T45257 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E45421.
 rewrite ?Word ?PF ?Load ?Store ?E45426 ?E45425 ?E45424 ?E45419 in E45421.
 have [_ E45422]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N45422 Logic.eq_refl.
 rewrite value_binary in E45422. cbn[LoFirrtl.type_of_fexpr]in E45422.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 ?T45420 ?T45418 ?T45257 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E45422.
 rewrite ?Word ?PF ?Load ?Store ?E45426 ?E45425 ?E45424 ?E45419 ?E45421 in E45422.
 have [_ E45423]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 45423%num 44975%num 44946%num T44975 T44946 N45423.
 have [_ E45420]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N45420 Logic.eq_refl.
 rewrite value_binary in E45420. cbn[LoFirrtl.type_of_fexpr]in E45420.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 ?T45420 ?T45418 ?T45257 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E45420.
 rewrite ?Word ?PF ?Load ?Store ?E45426 ?E45425 ?E45424 ?E45419 ?E45421 ?E45422 ?E45423 in E45420.
 have [_ E45418]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N45418 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E45418. cbn[LoFirrtl.type_of_fexpr]in E45418.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 ?T45420 ?T45418 ?T45257 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E45418.
 rewrite ?Word ?PF ?Load ?Store ?E45426 ?E45425 ?E45424 ?E45419 ?E45421 ?E45422 ?E45423 ?E45420 in E45418.
 have [_ E45257]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ _ _ N45257 Logic.eq_refl.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in E45257. cbn[LoFirrtl.type_of_fexpr]in E45257.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 ?T45420 ?T45418 ?T45257 !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E45257.
 rewrite ?Word ?PF ?Load ?Store ?E45426 ?E45425 ?E45424 ?E45419 ?E45421 ?E45422 ?E45423 ?E45420 ?E45418 in E45257.
 destruct Member as [Mode|[Mode|Impossible]];[subst mode|subst mode|contradiction].
 - cbn in E45257. rewrite !andbF in E45257. destruct(is_zero(Store.acc 45304%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));exact E45257.
 - cbn in E45257. rewrite !andbF in E45257. destruct(is_zero(Store.acc 45304%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));exact E45257.
Qed.
Theorem inner_completion_phase :
 size(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 ->
 Store.acc 45249%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 44972%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 44971%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 45257%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 (Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 /\
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false) \/
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3.
Proof.
 intros Width PF Load Store Complete.
 destruct(EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.two_bits _ Width) as [a [b Word]].
 destruct a,b.
 - right. exact Word.
 - exfalso. have Zero:=early_incomplete 1 (or_intror(or_introl Logic.eq_refl)) Word PF Load Store.
   rewrite Zero in Complete. discriminate Complete.
 - left. split;first exact Word.
   case Response:(is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
   have Alias:=DUTLSUResponseRoute.DUTLSUResponseRoute.alias_1068 view.
   have Size:size(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite Alias ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
   destruct(EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Size) as [bit RWord].
   destruct bit;first(rewrite RWord in Response;discriminate Response).
   have InnerResponse:Store.acc 44946%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
   { rewrite(DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid view). exact RWord. }
   have Zero:=DUTLSExecIncomplete.DUTLSExecIncomplete.before_partial_incomplete view 2 (or_intror(or_intror(or_introl Logic.eq_refl))) Word PF Load Store InnerResponse.
   rewrite Zero in Complete. discriminate Complete.
 - exfalso. have Zero:=early_incomplete 0 (or_introl Logic.eq_refl) Word PF Load Store.
   rewrite Zero in Complete. discriminate Complete.
Qed.
Lemma inner_complete_width :size(Store.acc 45257%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1.
Proof.
 have T45243:TE.vtyp 45243%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 2 by typ.
 have T44943:TE.vtyp 44943%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T44972:TE.vtyp 44972%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T44971:TE.vtyp 44971%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T44975:TE.vtyp 44975%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have T44946:TE.vtyp 44946%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have N45249:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45249%num ((@Eref VarOrder.T (44943%num))) ltac:(member).
 have T45249:=proj1 N45249. cbn[LoFirrtl.type_of_fexpr] in T45249.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 in T45249.
 have N45426:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45426%num ((@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T (45243%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false]))) ltac:(member).
 have T45426:=proj1 N45426. cbn[LoFirrtl.type_of_fexpr] in T45426.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 in T45426.
 have N45425:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45425%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45249%num)) (@Eref VarOrder.T (45426%num)))) ltac:(member).
 have T45425:=proj1 N45425. cbn[LoFirrtl.type_of_fexpr] in T45425.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 in T45425.
 have N45424:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45424%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45425%num)) (@Eref VarOrder.T (44972%num)))) ltac:(member).
 have T45424:=proj1 N45424. cbn[LoFirrtl.type_of_fexpr] in T45424.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 in T45424.
 have N45419:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45419%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (45424%num)) (@Eref VarOrder.T (44971%num)))) ltac:(member).
 have T45419:=proj1 N45419. cbn[LoFirrtl.type_of_fexpr] in T45419.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 in T45419.
 have N45421:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45421%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45243%num)) (@Econst VarOrder.T (Fuint 2) [:: true; true]))) ltac:(member).
 have T45421:=proj1 N45421. cbn[LoFirrtl.type_of_fexpr] in T45421.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 in T45421.
 have N45422:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45422%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45243%num)) (@Econst VarOrder.T (Fuint 2) [:: false; true]))) ltac:(member).
 have T45422:=proj1 N45422. cbn[LoFirrtl.type_of_fexpr] in T45422.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 in T45422.
 have N45423:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45423%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (44975%num)) (@Eref VarOrder.T (44946%num)))) ltac:(member).
 have T45423:=proj1 N45423. cbn[LoFirrtl.type_of_fexpr] in T45423.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 in T45423.
 have N45420:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45420%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45423%num)) (@Eref VarOrder.T (45422%num)))) ltac:(member).
 have T45420:=proj1 N45420. cbn[LoFirrtl.type_of_fexpr] in T45420.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 in T45420.
 have N45418:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45418%num ((@Emux VarOrder.T (@Eref VarOrder.T (45304%num)) (@Eref VarOrder.T (45421%num)) (@Eref VarOrder.T (45420%num)))) ltac:(member).
 have T45418:=proj1 N45418. cbn[LoFirrtl.type_of_fexpr] in T45418.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 ?T45420 in T45418.
 have N45257:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45257%num ((@Emux VarOrder.T (@Eref VarOrder.T (45419%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (45418%num)))) ltac:(member).
 have T45257:=proj1 N45257. cbn[LoFirrtl.type_of_fexpr] in T45257.
 rewrite ?T45243 ?T44943 ?T44972 ?T44971 ?T44975 ?T44946 ?T45249 ?T45426 ?T45425 ?T45424 ?T45419 ?T45421 ?T45422 ?T45423 ?T45420 ?T45418 in T45257.

 exact(LoTypedNodeWidth.typed_node_value_width choices phase [::] _ _ _ _ 1 N45257 T45257).
Qed.
Theorem selected_completion_phase b0 b1 b2 b3 b4 b6 :
 size(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 ->
 Store.acc 44938%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false;false;false] ->
 Store.acc 41569%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::b0;b1;b2;b3;b4;false;b6] ->
 is_zero(Store.acc 41573%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 41741%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 (Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 /\
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false) \/
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3.
Proof.
 intros Width Outer Function Input NoTrap Complete.
 have Live:=DUTMemoryPrelaunchNoTrap.DUTMemoryPrelaunchNoTrap.input_live view Input.
 have Flush:=DUTLSUInputNoFlush.DUTLSUInputNoFlush.active_input_no_flush choices phase previous inputs states view Input.
 have [Load Store]:=DUTMemoryPrelaunchNoTrap.DUTMemoryPrelaunchNoTrap.input_no_trap_alignment view Input NoTrap.
 have PF:=EXMemoryNormalPendingOwnerMinimalFacts.EXMemoryNormalPendingOwnerMinimalFacts.page_fault_clear view Live Flush NoTrap.
 have InnerPF:=DUTLSURequestProperties.DUTLSURequestProperties.page_fault_zero view PF.
 have [_ [_ NoSC]]:=DUTLSUNonAtomicInput.DUTLSUNonAtomicInput.non_atomic_requests choices phase previous inputs states view b0 b1 b2 b3 b4 b6 Function.
 have InnerActive:is_zero(Store.acc 45257%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case Active:(is_zero(Store.acc 45257%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
   destruct(EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ inner_complete_width) as [bit Word].
   destruct bit;first(rewrite Word in Active;discriminate Active).
   have Disabled:=DUTLSUOuterCompletion.DUTLSUOuterCompletion.idle_incomplete view Outer NoSC PF Load Store Word.
   rewrite Disabled in Complete. discriminate Complete. }
 exact(inner_completion_phase Width InnerPF Load Store InnerActive).
Qed.
End Actual.
Print Assumptions early_incomplete.
Print Assumptions inner_completion_phase.
Print Assumptions selected_completion_phase.
End DUTLSUReverseCompletionInner.
