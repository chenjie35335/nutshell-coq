From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTLSUPartialFlagBindings DUTLSUPartialFlagTypes DUTLSUMisalignmentStable DUTLoadFormatGuards UIntForwardingFacts.
Module LoadNarrowFunctionPartial.







Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac member:=apply NutProof.DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.member_pending;cbn[NutProof.DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.statements List.In];tauto.
Ltac typ:=apply NutProof.DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.node_type_1;cbn[NutProof.DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.targets_1 List.In];tauto.
Theorem actual_narrow_function_is_partial {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)kind:
 Store.acc 44954%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.code kind) ->Store.acc 45304%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=>Function.
 have TF:TE.vtyp 44954%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7.
 { apply NutProof.DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.wire_type;cbn[NutProof.DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.wires List.In];tauto. }
 have TV:TE.vtyp 44959%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply NutProof.DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.wire_type;cbn[NutProof.DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.wires List.In];tauto. }
 have NW:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45519%num(@Eprim_unop VarOrder.T(Uextr 3 3)(@Eref VarOrder.T 44954%num))ltac:(member).
 have[_ Write]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NW erefl.
 rewrite DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Write.
 cbn[LoFirrtl.type_of_fexpr]in Write. rewrite TF Function in Write.
 have WriteZero:Store.acc 45519%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
 { destruct kind;exact Write. }
 have TW:TE.vtyp 45519%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have NN:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45295%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 44959%num)(@Eref VarOrder.T 45519%num))ltac:(member).
 have[_ Narrow]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NN erefl.
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Narrow. cbn[LoFirrtl.type_of_fexpr]in Narrow.
 rewrite TV TW WriteZero in Narrow. cbn[LoFirrtl.ebinop_op]in Narrow.
 rewrite ?maxnn ?subnn ?zext0 in Narrow.
 change(Store.acc 45295%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc 44959%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))[::false]))in Narrow.
 rewrite UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB andbF in Narrow.
 have TN:TE.vtyp 45295%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have NC:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45518%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 45295%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member).
 have[_ Compare]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NC erefl.
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Compare. cbn[LoFirrtl.type_of_fexpr]in Compare. rewrite TN Narrow in Compare.
 have CTrue:Store.acc 45518%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true]by exact Compare.
 have ND:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45517%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 44954%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))ltac:(member).
 have[_ Different]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ ND erefl.
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Different. cbn[LoFirrtl.type_of_fexpr]in Different. rewrite TF Function in Different.
 have DTrue:Store.acc 45517%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
 { destruct kind;exact Different. }
 have TC:TE.vtyp 45518%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have TD:TE.vtyp 45517%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 by typ.
 have NP:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45304%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45518%num)(@Eref VarOrder.T 45517%num))ltac:(member).
 have[_ Partial]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ NP erefl.
 rewrite value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Partial. cbn[LoFirrtl.type_of_fexpr]in Partial. rewrite TC TD CTrue DTrue in Partial.
 exact Partial.
Qed.
End LoadNarrowFunctionPartial.
Print Assumptions LoadNarrowFunctionPartial.actual_narrow_function_is_partial.
