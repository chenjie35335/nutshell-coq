From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts.
From NutProof Require DUTMemoryQueryAlreadyOutFinishBindings DUTMemoryArbiterHandshake DUTLSExecMisaligned DUTLSUInnerStateCases DUTLSUInnerStateTransition MemoryQueueStateCarry.
Module DUTMemoryQueryAlreadyOutFinish.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Ltac typ:=apply DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.wire_type;cbn[DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.wires List.In];tauto.
Let T3542:TE.vtyp 3542%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3700:TE.vtyp 3700%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3643:TE.vtyp 3643%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T3642:TE.vtyp 3642%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T1780:TE.vtyp 1780%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T996:TE.vtyp 996%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T7928:TE.vtyp 7928%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T41556:TE.vtyp 41556%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T44939:TE.vtyp 44939%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let T44943:TE.vtyp 44943%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. typ. Qed.
Let N3699:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3699%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (3542%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.statement_by_index 0(erefl true)).
Let N3698:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3698%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (3700%num)) (@Eref VarOrder.T (3699%num))))(DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.statement_by_index 1(erefl true)).
Let N3697:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3697%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (3643%num)) (@Eref VarOrder.T (3642%num))))(DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.statement_by_index 2(erefl true)).
Let N3625:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 3625%num ((@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (3698%num)) (@Eref VarOrder.T (3697%num))))(DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.statement_by_index 3(erefl true)).
Let N995:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 995%num ((@Eref VarOrder.T (1780%num)))(DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.statement_by_index 5(erefl true)).
Let N45475:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45475%num ((@Eref VarOrder.T (44939%num)))(DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.statement_by_index 10(erefl true)).
Let N45249:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45249%num ((@Eref VarOrder.T (44943%num)))(DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.statement_by_index 11(erefl true)).
Let N45510:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45510%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45475%num)) (@Eref VarOrder.T (45249%num))))(DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.statement_by_index 12(erefl true)).
Let N45509:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45509%num ((@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (45249%num)) (@Econst VarOrder.T (Fuint 1) [:: false])))(DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.statement_by_index 13(erefl true)).
Let N45508:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45508%num ((@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (45475%num)) (@Eref VarOrder.T (45509%num))))(DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.statement_by_index 14(erefl true)).
Lemma A1780:Store.acc 1780%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3625%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1780%num 3625%num 1(DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.statement_by_index 4(erefl true))T1780). Qed.
Lemma A996:Store.acc 996%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 995%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 996%num 995%num 1(DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.statement_by_index 6(erefl true))T996). Qed.
Lemma A7928:Store.acc 7928%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 996%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 7928%num 996%num 1(DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.statement_by_index 7(erefl true))T7928). Qed.
Lemma A41556:Store.acc 41556%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 7928%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41556%num 7928%num 1(DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.statement_by_index 8(erefl true))T41556). Qed.
Lemma A44939:Store.acc 44939%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 41556%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. exact(ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 44939%num 41556%num 1(DUTMemoryQueryAlreadyOutFinishBindings.DUTMemoryQueryAlreadyOutFinishBindings.statement_by_index 9(erefl true))T44939). Qed.
Let T3699:TE.vtyp 3699%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. have Ty:=proj1 N3699. cbn[LoFirrtl.type_of_fexpr]in Ty. exact Ty. Qed.
Let T3697:TE.vtyp 3697%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. have Ty:=proj1 N3697. cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite T3643 T3642 in Ty. exact Ty. Qed.
Let T45475:TE.vtyp 45475%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. have Ty:=proj1 N45475. cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite ?T44939 in Ty. exact Ty. Qed.
Let T45249:TE.vtyp 45249%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. have Ty:=proj1 N45249. cbn[LoFirrtl.type_of_fexpr]in Ty. rewrite ?T44943 in Ty. exact Ty. Qed.
Let T45509:TE.vtyp 45509%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. have Ty:=proj1 N45509. cbn[LoFirrtl.type_of_fexpr]in Ty. exact Ty. Qed.
Let T3698:TE.vtyp 3698%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof. exact(proj1(DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 3698%num 3700%num 3699%num T3700 T3699 N3698)). Qed.
Lemma A995:Store.acc 995%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 1780%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)995%num _ N995(erefl true). rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. cbn[LoFirrtl.type_of_fexpr]in Value. by rewrite T1780 in Value. Qed.
Theorem finish_when_first_output:
 Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc 44939%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Old Out.
 have[_ First]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3699%num _ N3699(erefl true).
 rewrite value_binary in First. cbn[LoFirrtl.type_of_fexpr]in First.
 rewrite T3542 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Old in First.
 change(Store.acc 3699%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in First.
 have[_ Valid]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 3698%num 3700%num 3699%num T3700 T3699 N3698.
 rewrite Out First in Valid.
 have Finish:=DUTLSExecMisaligned.DUTLSExecMisaligned.or_one choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)3625%num 3698%num 3697%num T3698 T3697(or_introl Valid)N3625.
 by rewrite A44939 A41556 A7928 A996 A995 A1780 Finish.
Qed.
Theorem first_output_next_inner:
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 1 ->
 Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->Store.acc 3700%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 if is_zero(Store.acc 44960%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then
 (if is_zero(Store.acc 45249%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 2 2 else from_nat 2 0)else from_nat 2 0.
Proof.
 move=> Word Old Out.
 have Finish:=finish_when_first_output Old Out.
 have[_ Input]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45475%num _ N45475(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Input. cbn[LoFirrtl.type_of_fexpr]in Input. rewrite T44939 Finish in Input.
 change(Store.acc 45475%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Input.
 have[_ PF]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45249%num _ N45249(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in PF. cbn[LoFirrtl.type_of_fexpr]in PF. rewrite T44943 in PF.
 have PFWidth:size(Store.acc 45249%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 by rewrite PF ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have[pf PFWord]:=MemoryQueueStateCarry.MemoryQueueStateCarry.singleton_of_size _ PFWidth.
 have[_ FaultBranch]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 45510%num 45475%num 45249%num T45475 T45249 N45510.
 rewrite Input PFWord !DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.singleton_lsb in FaultBranch.
 have[_ NotFault]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45509%num _ N45509(erefl true).
 rewrite value_binary in NotFault. cbn[LoFirrtl.type_of_fexpr]in NotFault.
 rewrite T45249 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal PFWord in NotFault.
 have NotFaultWord:Store.acc 45509%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::~~pf].
 { destruct pf;exact NotFault. }
 have[_ ResponseBranch]:=DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.band_value choices phase _ _ 45508%num 45475%num 45509%num T45475 T45509 N45508.
 rewrite Input NotFaultWord !DUTMemoryArbiterHandshake.DUTMemoryArbiterHandshake.singleton_lsb in ResponseBranch.
 have Cases:=DUTLSUInnerStateCases.DUTLSUInnerStateCases.mode_1 view Word.
 rewrite ResponseBranch FaultBranch in Cases.
 have Width:size(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 2 by rewrite Word size_from_nat.
 have Next:=DUTLSUInnerStateTransition.DUTLSUInnerStateTransition.next_state view Width.
 rewrite Cases in Next. rewrite PFWord.
 destruct pf;exact Next.
Qed.
End Actual.
Print Assumptions finish_when_first_output.
Print Assumptions first_output_next_inner.
End DUTMemoryQueryAlreadyOutFinish.
