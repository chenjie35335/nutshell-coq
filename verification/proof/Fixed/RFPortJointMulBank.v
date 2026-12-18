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
 PCPortRegisters CSRPortCursorBase EventPortCommitRegisters.
From NutFixed Require Import EventPortCommit.
From NutFixed Require Import ForwardNodes CSRPortEntryRegister RFPortJointEntry.
From NutFixed Require Import RFPortJointNoAGates RFPortJointClockPins RFPortJointEntryHistory.
From NutFixed Require Import RFPortJointMulSignals RFPortJointMulBusy RFPortJointMulOutput
 RFPortJointReadReset RFPortJointMulStages RFPortJointMulReset.
Module RFJointMulBank.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane ForwardNodes RFJointMulSignals.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition bank (s:Store.t) (b x y z d m:bool):=
 Store.acc 80104%num s=[::b] /\ Store.acc 80108%num s=[::x] /\
 Store.acc 80107%num s=[::y] /\ Store.acc 80105%num s=[::z] /\
 Store.acc 80106%num s=[::d] /\ Store.acc 79598%num s=[::m].
Theorem initial {choices phase i0 start i1 s1}
 (v:edge_view choices phase start i1 s1):
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] i0 true=Some start ->
 bank (lane_store v) false false false false false false.
Proof.
 move=> Init. unfold bank. repeat split.
 - have [st [At [_ Zero]]]:=RFJointMulBusy.initialized choices _ _ Init.
   exact (Logic.eq_trans (RFJointMulBusy.current_carry v _ At) Zero).
 - have [st [At [_ Zero]]]:=RFJointMulStages.Launch.initialized choices _ _ Init.
   exact (Logic.eq_trans (RFJointMulStages.Launch.current_carry v _ At) Zero).
 - have [st [At [_ Zero]]]:=RFJointMulStages.First.initialized choices _ _ Init.
   exact (Logic.eq_trans (RFJointMulStages.First.current_carry v _ At) Zero).
 - have [st [At [_ Zero]]]:=RFJointMulStages.Second.initialized choices _ _ Init.
   exact (Logic.eq_trans (RFJointMulStages.Second.current_carry v _ At) Zero).
 - have [st [At [_ Zero]]]:=RFJointMulStages.Third.initialized choices _ _ Init.
   exact (Logic.eq_trans (RFJointMulStages.Third.current_carry v _ At) Zero).
 - have [st [At [_ Zero]]]:=RFJointMulStages.Mode.initialized choices _ _ Init.
   exact (Logic.eq_trans (RFJointMulStages.Mode.current_carry v _ At) Zero).
Qed.
Theorem cycle {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1)
 b x y z d m:
 bank (lane_store v) b x y z d m ->
 (occupied (lane_store v) b d=true -> is_zero (Store.acc 1297%num (lane_store v))=true) ->
 bank (lane_store w) (occupied (lane_store v) b d) (request (lane_store v) b) x y z (division (lane_store v)).
Proof.
 move=> [B [X [Y [Z [D M]]]]] Low.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have [Ty A]:=active Snap b d B D.
 have L:=launch Snap b B.
 have Op:=RFJointMulOutput.function Snap.
 unfold lane_store in A,L,Low,B,X,Y,Z,D,M |- *.
 unfold bank. repeat split.
 - rewrite (RFJointMulBusy.current_carry w _ (view_root v)) (RFJointMulBusy.next_value v Ty) /lane_store A (path_value Snap _ _ _ _ RFJointMulReset.reset_path) once.
   have Reset:size (Store.acc 1297%num (C.current_values (view_state v))) = 1
     by rewrite (path_value Snap _ _ _ _ RFJointReadReset.p1297) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
   rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Reset).
   case E:(occupied _ _ _) in Low |- *;first by rewrite (Low Logic.eq_refl).
   by case:is_zero.
 - rewrite (RFJointMulStages.Launch.current_carry w _ (view_root v)) (RFJointMulStages.Launch.next_value v) /lane_store L once. reflexivity.
 - rewrite (RFJointMulStages.First.current_carry w _ (view_root v)) (RFJointMulStages.First.next_value v) /lane_store X once. reflexivity.
 - rewrite (RFJointMulStages.Second.current_carry w _ (view_root v)) (RFJointMulStages.Second.next_value v) /lane_store Y once. reflexivity.
 - rewrite (RFJointMulStages.Third.current_carry w _ (view_root v)) (RFJointMulStages.Third.next_value v) /lane_store Z once. reflexivity.
 - rewrite (RFJointMulStages.Mode.current_carry w _ (view_root v)) (RFJointMulStages.Mode.next_value v) /lane_store Op once. reflexivity.
Qed.
Print Assumptions initial.
Print Assumptions cycle.
End RFJointMulBank.
