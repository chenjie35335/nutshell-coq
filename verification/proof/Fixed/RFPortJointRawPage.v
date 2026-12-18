From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters RFPortJointTokenIdle RFPortJointTokenRoute RFPortJointTokenQuietTypes
 RFPortJointPageLoadPF RFPortJointPageStorePF.
From NutFixed Require Import RFPortJointFaultRisk RFPortJointTokenExitFacts
 RFPortJointReadReset RFPortJointTokenMiss RFPortJointWalkBranch.
Module RFJointRawPage.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane CheckerWiring.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma p3623:chain S.table S.base regs 1 3623%num 2%num [::99317;102825].
Proof. vm_compute;reflexivity. Qed.
Definition quiet s:=Store.acc 4300%num s=[::false] /\ Store.acc 4302%num s=[::false].
Definition low s:=Store.acc 4301%num s=[::false] /\ Store.acc 4299%num s=[::false].
Theorem transfer {choices p0 p1 prev i0 s0 i1 s1}
 (v:edge_view choices p0 prev i0 s0) (w:edge_view choices p1 s0 i1 s1):
 (is_zero (Store.acc 1297%num (lane_store v))=true -> low (lane_store v)) ->
 quiet (lane_store w).
Proof.
 move=> Allow. have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have X:=RFJointTokenQuietTypes.typed Snap 4301%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 have Y:=RFJointTokenQuietTypes.typed Snap 4299%num (Fuint 1) ltac:(unfold RFJointTokenQuietTypes.targets;cbn [List.In];tauto).
 unfold quiet.
 rewrite (RFJointPageLoadPF.current_carry w _ (view_root v)) (RFJointPageLoadPF.next_value v X)
   (RFJointPageStorePF.current_carry w _ (view_root v)) (RFJointPageStorePF.next_value v Y).
 case Rst:(is_zero (Store.acc 3623%num (lane_store v)));last by split.
 have Reset:is_zero (Store.acc 1297%num (lane_store v))=true.
 { unfold lane_store in Rst |- *.
   rewrite (path_value Snap _ _ _ _ p3623) in Rst.
   by rewrite (path_value Snap _ _ _ _ RFJointReadReset.p1297). }
 have [LD ST]:=Allow Reset. by rewrite LD ST.
Qed.
Theorem initial choices init start phase sample states (v:edge_view choices phase start sample states):
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 quiet (lane_store v).
Proof.
 move=> Init. have [a [Root [_ Val]]]:=RFJointPageLoadPF.initialized choices init start Init.
 have [b [R0 [_ W]]]:=RFJointPageStorePF.initialized choices init start Init.
 exact (conj (Logic.eq_trans (RFJointPageStorePF.current_carry v b R0) W)
             (Logic.eq_trans (RFJointPageLoadPF.current_carry v a Root) Val)).
Qed.
Theorem source {choices phase prev i states} (v:edge_view choices phase prev i states):
 low (lane_store v) \/ RFJointFaultRisk.risk (lane_store v).
Proof.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have [_ [h H]]:=RFJointTokenExitFacts.b4936 Snap.
 destruct h;first exact (or_intror (or_introl H)).
 case E:(is_zero (Store.acc 5059%num (lane_store v))).
 - left. exact (RFJointTokenMiss.miss Snap H E).
 - case Next:(RFJointWalkBranch.returned (lane_store v)).
   + exact (or_intror (or_intror (conj E Next))).
   + left. exact (RFJointWalkBranch.miss Snap H Next).
Qed.
Print Assumptions transfer.
Print Assumptions initial.
Print Assumptions source.
End RFJointRawPage.
