From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 PipelineValidInitialization ScoreboardBusyTransition ScoreboardBusyBindings
 EXValidBindings WBUControlBindings ScoreboardCoverageBase.
Module ScoreboardFirstEdgeBase.





Theorem first_edge_base choices initial_inputs initial phase inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true = Some initial ->
 Store.acc (7680%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] /\
 Store.acc (7568%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] /\
 Store.acc (45968%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 32 false.
Proof.
 move=> Initialize.
 have [exstate [EXRoot [_ EXNext]]] := PipelineValidInitialization.PipelineValidInitialization.initial_ex_valid_zero
   choices initial_inputs initial Initialize.
 have [wbstate [WBRoot [_ WBNext]]] := PipelineValidInitialization.PipelineValidInitialization.initial_wb_valid_zero
   choices initial_inputs initial Initialize.
 have [busystate [BusyRoot [_ BusyNext]]] := ScoreboardBusyTransition.ScoreboardBusyTransition.initial_busy_zero
   choices initial_inputs initial Initialize.
 have EXCarry := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (7680%num) 1 (1298%num)
   EXValidBindings.EXValidBindings.valid_decl_prefix EXValidBindings.EXValidBindings.valid_decl_suffix
   exstate EXRoot EXValidBindings.EXValidBindings.valid_decl_split
   EXValidBindings.EXValidBindings.valid_decl_after EXValidBindings.EXValidBindings.valid_pending_frame.
 have WBCarry := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (7568%num) 1 (1298%num)
   WBUControlBindings.WBUControlBindings.valid_decl_prefix WBUControlBindings.WBUControlBindings.valid_decl_suffix
   wbstate WBRoot WBUControlBindings.WBUControlBindings.valid_decl_split
   WBUControlBindings.WBUControlBindings.valid_decl_after WBUControlBindings.WBUControlBindings.valid_pending_frame.
 have BusyCarry := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (45968%num) 32 (8145%num)
   ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_prefix ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_suffix
   busystate BusyRoot ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_split
   ScoreboardBusyBindings.ScoreboardBusyBindings.busy_decl_after ScoreboardBusyBindings.ScoreboardBusyBindings.busy_pending_frame.
 exact (conj (Logic.eq_trans EXCarry EXNext)
   (conj (Logic.eq_trans WBCarry WBNext) (Logic.eq_trans BusyCarry BusyNext))).
Qed.
Theorem first_edge_coverage choices initial_inputs initial phase inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true = Some initial ->
 ScoreboardCoverageBase.ScoreboardCoverageBase.pipeline_busy_coverage (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=> Initialize.
 have [EX [WB Busy]] := first_edge_base choices initial_inputs initial phase inputs states view Initialize.
 move=> index Positive Bound Writer.
 destruct Writer as [[Live _]|[Live _]].
 - rewrite EX in Live. discriminate Live.
 - rewrite WB in Live. discriminate Live.
Qed.
Print Assumptions first_edge_base.
Print Assumptions first_edge_coverage.
End ScoreboardFirstEdgeBase.
