From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel LoExpressionFacts ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require DUTLSUPartialFlagBindings DUTLSUPartialFlagTypes DUTLSUMisalignmentStable DUTLoadFormatGuards UIntForwardingFacts.
Module LoadNarrowFunctionPartial.
Module B:=DUTLSUPartialFlagBindings.DUTLSUPartialFlagBindings.
Module T:=DUTLSUPartialFlagTypes.DUTLSUPartialFlagTypes.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module K:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Ltac member:=apply B.member_pending;cbn[B.statements List.In];tauto.
Ltac typ:=apply T.node_type_1;cbn[T.targets_1 List.In];tauto.
Theorem actual_narrow_function_is_partial {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states)kind:
 Store.acc 44954%num(A.lane_store view)=from_nat 7(K.code kind) ->Store.acc 45304%num(A.lane_store view)=[::true].
Proof.
 move=>Function.
 have TF:TE.vtyp 44954%num(V.view_types view)=Fuint 7.
 { apply B.wire_type;cbn[B.wires List.In];tauto. }
 have TV:TE.vtyp 44959%num(V.view_types view)=Fuint 1.
 { apply B.wire_type;cbn[B.wires List.In];tauto. }
 have NW:=V.view_nodes view 45519%num(@Eprim_unop VarOrder.T(Uextr 3 3)(@Eref VarOrder.T 44954%num))ltac:(member).
 have[_ Write]:=P.node_legacy choices phase[::]_ _ _ _ NW erefl.
 rewrite DUTLSUMisalignmentStable.DUTLSUMisalignmentStable.value_unary P.value_ref in Write.
 cbn[LoFirrtl.type_of_fexpr]in Write. rewrite TF Function in Write.
 have WriteZero:Store.acc 45519%num(A.lane_store view)=[::false].
 { destruct kind;exact Write. }
 have TW:TE.vtyp 45519%num(V.view_types view)=Fuint 1 by typ.
 have NN:=V.view_nodes view 45295%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 44959%num)(@Eref VarOrder.T 45519%num))ltac:(member).
 have[_ Narrow]:=P.node_legacy choices phase[::]_ _ _ _ NN erefl.
 rewrite value_binary !P.value_ref in Narrow. cbn[LoFirrtl.type_of_fexpr]in Narrow.
 rewrite TV TW WriteZero in Narrow. cbn[LoFirrtl.ebinop_op]in Narrow.
 rewrite ?maxnn ?subnn ?zext0 in Narrow.
 change(Store.acc 45295%num(A.lane_store view)=C.fit(Fuint 1)(andB(Store.acc 44959%num(A.lane_store view))[::false]))in Narrow.
 rewrite UIntForwardingFacts.UIntForwardingFacts.fit_one_head UIntForwardingFacts.UIntForwardingFacts.head_andB andbF in Narrow.
 have TN:TE.vtyp 45295%num(V.view_types view)=Fuint 1 by typ.
 have NC:=V.view_nodes view 45518%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 45295%num)(@Econst VarOrder.T(Fuint 1)[::false]))ltac:(member).
 have[_ Compare]:=P.node_legacy choices phase[::]_ _ _ _ NC erefl.
 rewrite value_binary !P.value_ref !P.value_literal in Compare. cbn[LoFirrtl.type_of_fexpr]in Compare. rewrite TN Narrow in Compare.
 have CTrue:Store.acc 45518%num(A.lane_store view)=[::true]by exact Compare.
 have ND:=V.view_nodes view 45517%num(@Eprim_binop VarOrder.T(Bcomp Bneq)(@Eref VarOrder.T 44954%num)(@Econst VarOrder.T(Fuint 2)[::true;true]))ltac:(member).
 have[_ Different]:=P.node_legacy choices phase[::]_ _ _ _ ND erefl.
 rewrite value_binary !P.value_ref !P.value_literal in Different. cbn[LoFirrtl.type_of_fexpr]in Different. rewrite TF Function in Different.
 have DTrue:Store.acc 45517%num(A.lane_store view)=[::true].
 { destruct kind;exact Different. }
 have TC:TE.vtyp 45518%num(V.view_types view)=Fuint 1 by typ.
 have TD:TE.vtyp 45517%num(V.view_types view)=Fuint 1 by typ.
 have NP:=V.view_nodes view 45304%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 45518%num)(@Eref VarOrder.T 45517%num))ltac:(member).
 have[_ Partial]:=P.node_legacy choices phase[::]_ _ _ _ NP erefl.
 rewrite value_binary !P.value_ref in Partial. cbn[LoFirrtl.type_of_fexpr]in Partial. rewrite TC TD CTrue DTrue in Partial.
 exact Partial.
Qed.
End LoadNarrowFunctionPartial.
Print Assumptions LoadNarrowFunctionPartial.actual_narrow_function_is_partial.
