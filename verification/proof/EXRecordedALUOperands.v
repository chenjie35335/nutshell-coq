From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTAdd64Cone DUTOperandRegisterView.
From NutProof Require EXIssueOperandOrigin ActualRegisterLane.
Module EXRecordedALUOperands.



Lemma extract64_low word:extract 63 0 word=low 64 word.
Proof. unfold extract. change(high 64(low 64 word)=low 64 word). rewrite -{1}(size_low 64 word). exact(high_size _). Qed.
Theorem same_owner_operands choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 previous inputs(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 exists issue ex1 wb1 ex2 wb2,
 stores owner=Some issue /\
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue ex1 wb1 ex2 wb2 /\
 Store.acc 41619%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false ex1 wb1 issue) /\
 Store.acc 41618%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true ex2 wb2 issue).
Proof.
 move=>Slot.
 have Result:=EXIssueOperandOrigin.EXIssueOperandOrigin.same_owner_payload_origin choices k states tokens stores History _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view) owner Slot.
 destruct Result as[issue[enqueue[second[source[ex1[wb1[ex2[wb2 Rest]]]]]]]].
 destruct Rest as[At[Event[Earlier[Capture[Word[PC[Imm[Flags[Left Right]]]]]]]]].
 exists issue,ex1,wb1,ex2,wb2. split;first exact At. split;first exact Flags. split.
 - rewrite(dut_operand_41619_from_register choices _ _ _ _ view)Left extract64_low !dut_fit_uint_low !low_low;reflexivity.
 - rewrite(dut_operand_41618_from_register choices _ _ _ _ view)Right extract64_low !dut_fit_uint_low !low_low;reflexivity.
Qed.
Print Assumptions same_owner_operands.
End EXRecordedALUOperands.
