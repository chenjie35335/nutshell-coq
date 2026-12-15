From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceAUIPCInstructionFields ReferenceAUIPCArithmetic DUTAdd64HistoryOutput CheckerPastALUWriteback WBUALUContract WBUControlFields ALUWritebackPipelineContracts PCPipelineObservation CSRResetBubbles.
Module AUIPCThreeViewArithmeticBridge.




Definition dut_sum(store:Store.t):Z:=((to_Zpos(Store.acc 41619%num store)+to_Zpos(Store.acc 41618%num store))mod 2^64)%Z.
Definition reference_sum(store:Store.t):Z:=((to_Zpos(Store.acc 14718%num store)+to_Zpos(Store.acc 23896%num store))mod 2^64)%Z.
Lemma equal64_iff left right:size left=64 ->size right=64 ->
 (left=right <->to_Zpos left=to_Zpos right).
Proof.
 move=>Left Right. split.
 - move=>Same. by rewrite Same.
 - move=>Same. apply to_Zpos_inj_ss;first by rewrite Left Right. exact Same.
Qed.
(* A concrete actual arithmetic bridge, not yet AUIPC operand/decode closure.
   Function64 and FU0 remain explicit local control obligations. The real
   owner PC arrives at checker8601; it is not assumed equal to architectural
   reference PC14718. Arithmetic compatibility below is an iff CONCLUSION. *)
Theorem selected_three_view_arithmetic choices cycle older i0 s0 i1 s1 i2 s2 tokens stores
 (ex:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (wb:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 s1)
 (reference:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)s1 i2 s2):
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 is_zero(Store.acc 33911%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=false ->
 Store.acc 41617%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex)=from_nat 7 64 ->
 Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex)=from_nat 3 0 ->
 to_Zpos(Store.acc 8025%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store wb))=dut_sum(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex) /\
 to_Zpos(Store.acc 33976%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=reference_sum(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference) /\
 Store.acc 8601%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)=CommitPCContract.CommitPCContract.pc_sign_extension39(firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 7676%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex))) /\
 (Store.acc 8025%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store wb)=Store.acc 33976%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference) <->dut_sum(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex)=reference_sum(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference)).
Proof.
 move=>History Evaluate Active Function FU.
 have Valid:=ReferenceAUIPCInstructionFields.ReferenceAUIPCInstructionFields.valid_instruction reference Active.
 have Enc:=CSRResetBubbles.CSRResetBubbles.checker_valid_three_views choices _ _ _ _ _ _ _ _ _ _ ex wb reference.
 have Consume:is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex))=false.
 { case E:(is_zero(Store.acc 8256%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex)));last reflexivity.
   rewrite Enc E /= !andbF in Valid. discriminate Valid. }
 have[RunPrevious[RunInputs Run0]]:=CheckerPastALUWriteback.CheckerPastALUWriteback.history_run _ _ _ _ _ History.
 have[before[after[BeforeRoot[AfterRoot Carry]]]]:=ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.pipe_two_real_cycles choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)RunPrevious RunInputs s0 i1 s1 Run0 Evaluate.
 rewrite(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root ex)in BeforeRoot. inversion BeforeRoot;subst before.
 rewrite(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root wb)in AfterRoot. inversion AfterRoot;subst after.
 have[CapturedFU _]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)older i0 s0 i1 s1 ex wb Consume.
 have Selected:Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store wb)=from_nat 3 0 by rewrite CapturedFU FU.
 have[state[Root Data]]:=WBUALUContract.wbu_alu_successful_evaluation choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 false s1 Evaluate.
 rewrite(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root wb)in Root. inversion Root;subst state.
 have WBData:Store.acc 8025%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store wb)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 41695%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex)).
 { rewrite(Data Selected)(Carry Consume)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity. }
 have DUT:=DUTAdd64HistoryOutput.DUTAdd64HistoryOutput.actual_output choices cycle s0 tokens stores History older i0 ex Function.
 have Number:to_Zpos(Store.acc 8025%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store wb))=dut_sum(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex).
 { rewrite WBData NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
   rewrite -(@to_Zpos_mod_pow2 (Store.acc 41695%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex))64)DUT.
   unfold dut_sum. apply Z.mod_mod. discriminate. }
 have Ref:=ReferenceAUIPCArithmetic.ReferenceAUIPCArithmetic.actual_number reference.
 have PC:=PCPipelineObservation.PCPipelineObservation.ex_pc_to_checker_three_views choices _ _ _ _ _ _ _ _ _ _ ex wb reference Consume.
 split;first exact Number. split;first exact Ref. split;first exact PC.
 have WWidth:size(Store.acc 8025%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store wb))=64 by rewrite WBData NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have RWidth:size(Store.acc 33976%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store reference))=64 by rewrite(ReferenceAUIPCArithmetic.ReferenceAUIPCArithmetic.actual_value reference)size_low.
 rewrite(equal64_iff _ _ WWidth RWidth)Number Ref. reflexivity.
Qed.
End AUIPCThreeViewArithmeticBridge.
