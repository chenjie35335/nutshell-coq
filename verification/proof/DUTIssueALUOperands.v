From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane DUTIssueOperandContract DUTOperandRegisterContract DUTAdd64Cone ALUWritebackPipelineContracts.
Module IV := ActualFlatEdgeView.ActualFlatEdgeView.
Module IL := ActualRegisterLane.ActualRegisterLane.
Module IC := DUTIssueOperandContract.DUTIssueOperandContract.
Module IP := ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.
Theorem issue_left_alu_two_views choices first_phase phase older first_inputs middle inputs states
 (before:IV.edge_view choices first_phase older first_inputs middle)
 (after:IV.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(IL.lane_store before))=false ->
 Store.acc (41619%num)(IL.lane_store after)=DAC.fit(Fuint 64)(Store.acc (8326%num)(IL.lane_store before)).
Proof.
 move=> Enable.
 rewrite (dut_left_operand_register choices phase middle inputs states after).
 rewrite (IC.issue_left_two_views choices first_phase phase older first_inputs middle inputs states before after Enable).
 exact (IP.uint_fit_idempotent _ _).
Qed.
Print Assumptions issue_left_alu_two_views.
Theorem issue_right_alu_two_views choices first_phase phase older first_inputs middle inputs states
 (before:IV.edge_view choices first_phase older first_inputs middle)
 (after:IV.edge_view choices phase middle inputs states) :
 is_zero(Store.acc (8324%num)(IL.lane_store before))=false ->
 Store.acc (41618%num)(IL.lane_store after)=DAC.fit(Fuint 64)(Store.acc (8325%num)(IL.lane_store before)).
Proof.
 move=> Enable.
 rewrite (dut_right_operand_register choices phase middle inputs states after).
 rewrite (IC.issue_right_two_views choices first_phase phase older first_inputs middle inputs states before after Enable).
 exact (IP.uint_fit_idempotent _ _).
Qed.
Print Assumptions issue_right_alu_two_views.
