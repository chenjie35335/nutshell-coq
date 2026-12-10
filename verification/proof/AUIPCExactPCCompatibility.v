From Coq Require Import List ZArith Ring.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require AUIPCSelectedPacketOperands IssuePacketPCOwnerChain ReferenceAUIPCImmediate ReferenceAUIPCThreeViewFields AUIPCThreeViewArithmeticBridge.
Module AUIPCExactPCCompatibility.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module C:=LoCircuit.LoCircuit.
Module U:=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.
Module A:=AUIPCThreeViewArithmeticBridge.AUIPCThreeViewArithmeticBridge.
Lemma add_mod_cancel a b immediate modulus:(modulus<>0)%Z ->
 (((a+immediate)mod modulus=(b+immediate)mod modulus)%Z <->(a mod modulus=b mod modulus)%Z).
Proof.
 move=>Nonzero. split.
 - move=>Same.
   have Back:=f_equal(fun x:Z=>((x+(-immediate))mod modulus)%Z)Same.
   rewrite(Z.add_mod_idemp_l (a+immediate)%Z(-immediate)%Z modulus Nonzero)
   (Z.add_mod_idemp_l (b+immediate)%Z(-immediate)%Z modulus Nonzero)in Back.
   replace(a+immediate+-immediate)%Z with a in Back by ring.
   replace(b+immediate+-immediate)%Z with b in Back by ring.
   exact Back.
 - move=>Same.
   rewrite -(Z.add_mod_idemp_l a immediate modulus Nonzero)
   -(Z.add_mod_idemp_l b immediate modulus Nonzero)Same. reflexivity.
Qed.
Lemma normal_u_low32 word:U.normal_u(low 32 word)=U.normal_u word.
Proof.
 unfold U.normal_u,U.normal_u_payload.
 rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 31 12 32 word Logic.eq_refl). reflexivity.
Qed.
(* Neither side's final result or PC agreement is an assumption. Real packet
   PC and shared U-immediate are recovered internally. This is the normal
   actual EXFU0 branch; actual fault alternatives remain separate and are not
   globally excluded. The remaining PC agreement is the exact iff conclusion. *)
Theorem selected_result_iff_pc choices cycle older i0 s0 i1 s1 i2 s2 tokens stores
 (ex:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle)older i0 s0)
 (wb:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)s0 i1 s1)
 (reference:V.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+2)s1 i2 s2)owner:
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle s0 tokens stores ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 is_zero(Store.acc 33911%num(L.lane_store reference))=false ->
 Store.acc 7967%num(L.lane_store ex)=from_nat 3 0 ->
 Store.acc 41619%num(L.lane_store ex)=Store.acc 8601%num(L.lane_store reference) /\
 Store.acc 41618%num(L.lane_store ex)=Store.acc 23896%num(L.lane_store reference) /\
 (Store.acc 8025%num(L.lane_store wb)=Store.acc 33976%num(L.lane_store reference) <->
 low 64(Store.acc 8601%num(L.lane_store reference))=low 64(Store.acc 14718%num(L.lane_store reference))).
Proof.
 move=>History Evaluate Slot Active FU.
 have[issue[enqueue[source[At[Earlier[Capture[Pattern[Clear[PacketPC[Function[Left Right]]]]]]]]]]]:=AUIPCSelectedPacketOperands.AUIPCSelectedPacketOperands.selected_normal_operands choices cycle older i0 s0 i1 s1 i2 s2 tokens stores ex wb reference owner History Slot Active FU.
 have[DUT[Ref[CheckerPC Compatible]]]:=A.selected_three_view_arithmetic choices cycle older i0 s0 i1 s1 i2 s2 tokens stores ex wb reference History Evaluate Active Function FU.
 have OwnerPC:=IssuePacketPCOwnerChain.IssuePacketPCOwnerChain.same_owner_ex_pc choices cycle s0 tokens stores older i0 ex owner issue History Slot At.
 have Width:size(Store.acc 8141%num issue)=39 by rewrite PacketPC P.fit_uint_low size_low.
 have NormalizedPC:C.fit(Fuint 39)(Store.acc 7676%num(L.lane_store ex))=Store.acc 8141%num issue.
 { rewrite OwnerPC P.fit_idempotent(P.fit_at_width 39 _ Width). reflexivity. }
 rewrite NormalizedPC in CheckerPC.
 have LeftChecker:Store.acc 41619%num(L.lane_store ex)=Store.acc 8601%num(L.lane_store reference) by rewrite Left CheckerPC.
 have Word:=ReferenceAUIPCThreeViewFields.ReferenceAUIPCThreeViewFields.selected_three_view_instruction choices _ _ _ _ _ _ _ _ _ _ ex wb reference Active.
 have[_[_ Decode]]:=ReferenceAUIPCInstructionFields.ReferenceAUIPCInstructionFields.active_instruction reference Active.
 have LowSame:low 32(Store.acc 9773%num(L.lane_store reference))=low 32(Store.acc 7678%num(L.lane_store ex)) by rewrite -Decode Word.
 have Common:Store.acc 23896%num(L.lane_store reference)=U.normal_u(Store.acc 7678%num(L.lane_store ex)).
 { rewrite(ReferenceAUIPCImmediate.ReferenceAUIPCImmediate.actual_immediate reference Active)
   -(normal_u_low32(Store.acc 9773%num(L.lane_store reference)))LowSame normal_u_low32. reflexivity. }
 split;first exact LeftChecker. split;first by rewrite Right Common.
 rewrite Compatible /A.dut_sum /A.reference_sum LeftChecker Right -Common.
 rewrite(add_mod_cancel _ _ _ (2^64)%Z ltac:(discriminate)).
 rewrite(A.equal64_iff _ _ (size_low 64 _)(size_low 64 _)).
 rewrite -(@to_Zpos_mod_pow2(Store.acc 8601%num(L.lane_store reference))64)
 -(@to_Zpos_mod_pow2(Store.acc 14718%num(L.lane_store reference))64).
 reflexivity.
Qed.
End AUIPCExactPCCompatibility.
