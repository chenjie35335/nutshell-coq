From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTAdd64Cone DUTAdd64Types DUTAdd64OutputTypes DUTAdd64Connections DUTAdd64SelectionTypes.
From NutProof Require DUTComparisonCore DUTComparisonViewOutput DUTComparisonNodeEvaluation DUTBranchResolvedTarget ActualFlatEdgeView ActualRegisterLane.
Module DUTBranchComparisonCore.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.
Theorem actual_core {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)n:
 n<6 ->Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n) ->
 Store.acc 45801%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(to_Zpos(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) <?to_Zpos(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))%Z] /\
 Store.acc 45803%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(to_Z(Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) <?to_Z(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))%Z].
Proof.
 move=>Bound Function.
 have FuncType:=NutProof.DUTComparisonViewOutput.DUTComparisonViewOutput.wire_type view 41617%num(Fuint 7)ltac:(cbn[add64_runtime_wires add64_output_wires List.In cat];tauto).
 have LeftType:=NutProof.DUTComparisonViewOutput.DUTComparisonViewOutput.wire_type view 41619%num(Fuint 64)ltac:(cbn[add64_runtime_wires add64_output_wires List.In cat];tauto).
 have RightType:=NutProof.DUTComparisonViewOutput.DUTComparisonViewOutput.wire_type view 41618%num(Fuint 64)ltac:(cbn[add64_runtime_wires add64_output_wires List.In cat];tauto).
 have Types:=NutProof.DUTComparisonViewOutput.DUTComparisonViewOutput.required_types view.
 have AdderType:TE.vtyp 45791%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 65.
 { unfold DUTAdd64SelectionTypes.DUTAdd64SelectionTypes.add64_required_types in Types.
   do 10(apply proj2 in Types). exact(proj1 Types). }
 have LeftConnection:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41619%num(@Eref VarOrder.T 41415%num)ltac:(apply add64_connection_pending;cbn[add64_connections List.In];tauto).
 have RightConnection:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view 41618%num(@Eref VarOrder.T 41413%num)ltac:(apply add64_connection_pending;cbn[add64_connections List.In];tauto).
 have LeftSize:=add64_connection_width _ _ _ _ _ _ _ _ LeftConnection LeftType.
 have RightSize:=add64_connection_width _ _ _ _ _ _ _ _ RightConnection RightType.
 have Bit:extract 6 6(from_nat 7(DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n))=[::false].
 { destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity. }
 exact(DUTComparisonCore.DUTComparisonCore.comparison_core choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)
 (Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(from_nat 7(DUTBranchResolvedTarget.DUTBranchResolvedTarget.function_code n))
 (NutProof.DUTComparisonViewOutput.DUTComparisonViewOutput.driver_equations view)(DUTComparisonNodeEvaluation.DUTComparisonNodeEvaluation.core_equations view)
 FuncType LeftType RightType AdderType Function Bit Logic.eq_refl Logic.eq_refl LeftSize RightSize).
Qed.
Print Assumptions actual_core.
End DUTBranchComparisonCore.
