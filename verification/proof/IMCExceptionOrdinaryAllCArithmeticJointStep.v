From NutProof Require IMCExceptionOrdinaryCADDI16SPJointStep IMCExceptionOrdinaryCADDI4SPNJointStep IMCExceptionOrdinaryCSelectedJointStep IMCExceptionOrdinaryCWordJointStep IMCExceptionOrdinaryExistingArithmeticJointStep.
From NutProof Require FrontendIMCLegalInstructionDomain.

From NutProof Require Import NutCoreModel.
From NutProof Require RVCFamilyGuards ReferenceFrontendIMCActualSelection IMCNoExceptionCNOPJointStep.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
Module IMCExceptionOrdinaryAllCArithmeticJointStep.
Import RVCFamilyGuards.RVCFamilyGuards.
Definition families:=[::C_ADDI4SPN;C_NOP;C_ADDI;C_ADDIW;C_LI;C_ADDI16SP;C_LUI;C_SRLI;C_SRAI;C_ANDI;C_SUB;C_XOR;C_OR;C_AND;C_SUBW;C_ADDW;C_SLLI;C_MV;C_ADD].
Lemma family_count:size families = 19.
Proof. reflexivity. Qed.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Section Actual.
Context choices inputs initial current records
 (Execution:LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records).
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial.
Hypothesis Domain:(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) /\
 is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true).
Let dut:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current.
Let k:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current.
Let tokens:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current.
Let stores:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current.
Let states:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current.
Let previous:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.previous choices current.
Let edge_inputs:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices current.
Theorem selected_joint_step middle_inputs middle_states reference_inputs reference_states
 (middle:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states middle_inputs middle_states)
 (reference:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)middle_states reference_inputs reference_states)owner f:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]states middle_inputs false=Some middle_states ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)1[::lo_module_0]0%num[::]middle_states reference_inputs false=Some reference_states ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(ActualRegisterLane.ActualRegisterLane.lane_store middle)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store dut)tokens))=Some owner ->
 List.In f families ->
 is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id(ReferenceFrontendIMCActualSelection.ReferenceFrontendIMCActualSelection.reference_row f))(ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store reference))=true ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store middle))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state middle)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state reference).
Proof.
 move=>E1 E2 Checker Member Selected Reset IH.
 destruct f.
 all:try solve[exfalso;clear -Member;cbn[families List.In]in Member;intuition discriminate].
 - exact(@IMCExceptionOrdinaryCADDI4SPNJointStep.IMCExceptionOrdinaryCADDI4SPNJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner E1 E2 Checker Selected Reset IH).
 - exact(@IMCNoExceptionCNOPJointStep.IMCNoExceptionCNOPJointStep.selected_joint_step choices inputs initial current records Execution middle_inputs middle_states reference_inputs reference_states middle reference owner E1 E2 Checker Selected Reset IH).
 - exact(@IMCExceptionOrdinaryExistingArithmeticJointStep.IMCExceptionOrdinaryExistingArithmeticJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner IMCExistingArithmeticRows.IMCExistingArithmeticRows.CADDI E1 E2 Checker Selected Reset IH).
 - exact(@IMCExceptionOrdinaryCSelectedJointStep.IMCExceptionOrdinaryCSelectedJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner (IMCExceptionOrdinaryCSelectedJointStep.IMCExceptionOrdinaryCSelectedJointStep.Arithmetic IMCCArithmeticCapture.IMCCArithmeticCapture.CAddiw) E1 E2 Checker Selected Reset IH).
 - exact(@IMCExceptionOrdinaryExistingArithmeticJointStep.IMCExceptionOrdinaryExistingArithmeticJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner IMCExistingArithmeticRows.IMCExistingArithmeticRows.CLI E1 E2 Checker Selected Reset IH).
 - exact(@IMCExceptionOrdinaryCADDI16SPJointStep.IMCExceptionOrdinaryCADDI16SPJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner E1 E2 Checker Selected Reset IH).
 - exact(@IMCExceptionOrdinaryExistingArithmeticJointStep.IMCExceptionOrdinaryExistingArithmeticJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner IMCExistingArithmeticRows.IMCExistingArithmeticRows.CLUI E1 E2 Checker Selected Reset IH).
 - exact(@IMCExceptionOrdinaryExistingArithmeticJointStep.IMCExceptionOrdinaryExistingArithmeticJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner IMCExistingArithmeticRows.IMCExistingArithmeticRows.CSRLI E1 E2 Checker Selected Reset IH).
 - exact(@IMCExceptionOrdinaryExistingArithmeticJointStep.IMCExceptionOrdinaryExistingArithmeticJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner IMCExistingArithmeticRows.IMCExistingArithmeticRows.CSRAI E1 E2 Checker Selected Reset IH).
 - exact(@IMCExceptionOrdinaryExistingArithmeticJointStep.IMCExceptionOrdinaryExistingArithmeticJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner IMCExistingArithmeticRows.IMCExistingArithmeticRows.CANDI E1 E2 Checker Selected Reset IH).
 - exact(@IMCExceptionOrdinaryCSelectedJointStep.IMCExceptionOrdinaryCSelectedJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner (IMCExceptionOrdinaryCSelectedJointStep.IMCExceptionOrdinaryCSelectedJointStep.Arithmetic IMCCArithmeticCapture.IMCCArithmeticCapture.CSub) E1 E2 Checker Selected Reset IH).
 - exact(@IMCExceptionOrdinaryCSelectedJointStep.IMCExceptionOrdinaryCSelectedJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner (IMCExceptionOrdinaryCSelectedJointStep.IMCExceptionOrdinaryCSelectedJointStep.Bitwise ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F6) E1 E2 Checker (conj Logic.eq_refl Selected) Reset IH).
 - exact(@IMCExceptionOrdinaryCSelectedJointStep.IMCExceptionOrdinaryCSelectedJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner (IMCExceptionOrdinaryCSelectedJointStep.IMCExceptionOrdinaryCSelectedJointStep.Bitwise ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F7) E1 E2 Checker (conj Logic.eq_refl Selected) Reset IH).
 - exact(@IMCExceptionOrdinaryCSelectedJointStep.IMCExceptionOrdinaryCSelectedJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner (IMCExceptionOrdinaryCSelectedJointStep.IMCExceptionOrdinaryCSelectedJointStep.Bitwise ReferenceRFBitwiseBindings.ReferenceRFBitwiseBindings.F8) E1 E2 Checker (conj Logic.eq_refl Selected) Reset IH).
 - exact(@IMCExceptionOrdinaryCWordJointStep.IMCExceptionOrdinaryCWordJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner IMCCWordArithmeticCapture.IMCCWordArithmeticCapture.CSubw E1 E2 Checker Selected Reset IH).
 - exact(@IMCExceptionOrdinaryCWordJointStep.IMCExceptionOrdinaryCWordJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner IMCCWordArithmeticCapture.IMCCWordArithmeticCapture.CAddw E1 E2 Checker Selected Reset IH).
 - exact(@IMCExceptionOrdinaryExistingArithmeticJointStep.IMCExceptionOrdinaryExistingArithmeticJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner IMCExistingArithmeticRows.IMCExistingArithmeticRows.CSLLI E1 E2 Checker Selected Reset IH).
 - exact(@IMCExceptionOrdinaryExistingArithmeticJointStep.IMCExceptionOrdinaryExistingArithmeticJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner IMCExistingArithmeticRows.IMCExistingArithmeticRows.CMV E1 E2 Checker Selected Reset IH).
 - exact(@IMCExceptionOrdinaryExistingArithmeticJointStep.IMCExceptionOrdinaryExistingArithmeticJointStep.selected_joint_step choices inputs initial current records Execution Init Domain middle_inputs middle_states reference_inputs reference_states middle reference owner IMCExistingArithmeticRows.IMCExistingArithmeticRows.CADD E1 E2 Checker Selected Reset IH).
Qed.
End Actual.
End IMCExceptionOrdinaryAllCArithmeticJointStep.
