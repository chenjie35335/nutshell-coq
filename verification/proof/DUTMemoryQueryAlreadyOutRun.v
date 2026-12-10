From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require DUTMemoryQueryAlreadyOutObserve EXMemoryRequestPipelineTrace.
Module DUTMemoryQueryAlreadyOutRun.
Theorem query_none_false_next_false q choices initial whole k states tokens stores entry labels cache query output phase previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 query=None ->Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 3542%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=> History Empty Old.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have[state[Root[QueryWidth[OutputWidth[QueryCredit OutputCredit]]]]]:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.current_credits _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Same. subst state.
 have QueryZero:is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit in QueryCredit. rewrite Empty in QueryCredit.
   case Flag:(is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in QueryCredit;first exact Flag.
   destruct QueryCredit as[c Impossible]. discriminate Impossible. }
 exact(DUTMemoryQueryAlreadyOutObserve.DUTMemoryQueryAlreadyOutObserve.empty_false_next_false view QueryZero Old).
Qed.
Print Assumptions query_none_false_next_false.
End DUTMemoryQueryAlreadyOutRun.
