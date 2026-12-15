From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require IMCExistingArithmeticRows IMCCAndiSelectedFU CAddiSelectedWriteControls CLISelectedWriteControls CLUISelectedWriteControls CSLLISelectedWriteControls CSRLISelectedWriteControls CSRAISelectedWriteControls CRegisterAddSelectedWriteControls.
Module IMCExistingArithmeticSelectedFU.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem selected_fu choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)owner op:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc(IMCExistingArithmeticRows.IMCExistingArithmeticRows.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 exists source,Store.acc 7879%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=if is_zero(Store.acc 50659%num source)then from_nat 3 0 else from_nat 3 3.
Proof.
 move=>Evaluate Slot Selected. destruct op.
 - have[issue[enqueue[source[_[_[_[FU _]]]]]]]:=CAddiSelectedWriteControls.CAddiSelectedWriteControls.selected_controls choices k older i0 s0 i1 s1 tokens stores events Ledger before after owner Evaluate Slot Selected.
   exists source. exact FU.
 - have[issue[enqueue[source[_[_[_[FU _]]]]]]]:=CLISelectedWriteControls.CLISelectedWriteControls.selected_controls choices k older i0 s0 i1 s1 tokens stores events Ledger before after owner Evaluate Slot Selected.
   exists source. exact FU.
 - have[issue[enqueue[source[_[_[_[FU _]]]]]]]:=CLUISelectedWriteControls.CLUISelectedWriteControls.selected_controls choices k older i0 s0 i1 s1 tokens stores events Ledger before after owner Evaluate Slot Selected.
   exists source. exact FU.
 - have[issue[enqueue[source[_[_[_[FU _]]]]]]]:=CSRLISelectedWriteControls.CSRLISelectedWriteControls.selected_controls choices k older i0 s0 i1 s1 tokens stores events Ledger before after owner Evaluate Slot Selected.
   exists source. exact FU.
 - have[issue[enqueue[source[_[_[_[FU _]]]]]]]:=CSRAISelectedWriteControls.CSRAISelectedWriteControls.selected_controls choices k older i0 s0 i1 s1 tokens stores events Ledger before after owner Evaluate Slot Selected.
   exists source. exact FU.
 - exact(IMCCAndiSelectedFU.IMCCAndiSelectedFU.selected_fu choices k older i0 s0 i1 s1 tokens stores events Ledger before after owner Evaluate Slot Selected).
 - have[issue[enqueue[source[_[_[_[FU _]]]]]]]:=CSLLISelectedWriteControls.CSLLISelectedWriteControls.selected_controls choices k older i0 s0 i1 s1 tokens stores events Ledger before after owner Evaluate Slot Selected.
   exists source. exact FU.
 - have[issue[enqueue[source[_[_[_[FU _]]]]]]]:=CRegisterAddSelectedWriteControls.CRegisterAddSelectedWriteControls.selected_controls choices k older i0 s0 i1 s1 tokens stores events Ledger before after owner CRegisterAddSourceTags.CRegisterAddSourceTags.CMV Evaluate Slot Selected.
   exists source. exact FU.
 - have[issue[enqueue[source[_[_[_[FU _]]]]]]]:=CRegisterAddSelectedWriteControls.CRegisterAddSelectedWriteControls.selected_controls choices k older i0 s0 i1 s1 tokens stores events Ledger before after owner CRegisterAddSourceTags.CRegisterAddSourceTags.CADD Evaluate Slot Selected.
   exists source. exact FU.
Qed.
End IMCExistingArithmeticSelectedFU.
