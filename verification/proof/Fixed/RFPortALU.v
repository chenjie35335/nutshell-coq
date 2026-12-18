From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import DUTAdd64Cone DUTAdd64Actual RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortBitwise RFPortLogical.
From NutFixed Require Import RFPortAdd RFPortSub.
Module RFALU.
Import RFWriteback RFLocalStep RFLaneEvent RFCommit RFCapture.
Module A := RFArithmetic.
Definition alu o :=
 match o with A.MulLo | A.MulHi => false | _ => true end.
Definition function o :=
 match o with
 | A.XorOp => 4 | A.OrOp => 6 | A.AndOp => 7 | A.AddOp => 64 | A.SubOp => 8
 | A.MulLo | A.MulHi => 0
 end.
Lemma inventory : map A.out (filter (fun f => alu (A.op f)) A.families) =
 [::54093%num;54279%num;54464%num;54647%num;54827%num;55059%num;55634%num;
   55672%num;55807%num;60018%num;60135%num;60490%num;60963%num;61080%num;
   61535%num;61647%num;61759%num;62099%num;65441%num].
Proof. reflexivity. Qed.
Definition alu_result s :=
 forall o, alu o -> Store.acc 76115%num s = from_nat 7 (function o) ->
 Store.acc 8860%num s = A.evaluate o (Store.acc 76117%num s) (Store.acc 76116%num s).
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary.
Lemma results choices initial xs states stores :
 logged choices initial xs states stores -> List.Forall alu_result stores.
Proof.
 move=> Log. have LogicOps := RFLogical.results _ _ _ _ _ Log.
 induction Log as [|prefix previous prior sample states st Log IH Eval Root].
 - constructor.
 - have LogicOp := List.Forall_inv LogicOps. constructor; last exact (IH (List.Forall_inv_tail LogicOps)).
   move=> o Valid Code. destruct o; try discriminate Valid.
   + exact (LogicOp DUTALUBitwise64LocalFacts.XorOp Code).
   + exact (LogicOp DUTALUBitwise64LocalFacts.OrOp Code).
   + exact (LogicOp DUTALUBitwise64LocalFacts.AndOp Code).
   + exact (RFAdd.add_execution _ _ _ _ _ Eval st Root Code).
   + exact (RFSub.sub_execution _ _ _ _ _ Eval st Root Code).
Qed.
Lemma origin_result stores origin :
 List.Forall alu_result stores -> owner stores = Some origin -> alu_result origin.
Proof.
 move=> All. induction All as [|s rest H All IH]; first discriminate.
 cbn [owner]. case: (is_zero _); first exact IH.
 move=> Eq. by rewrite -(Some_inj Eq).
Qed.
(* At a real ALU write, there is no premise about either result word.
   Only capture, decode and source operands are compared. *)
Inductive operation_at e s prev past : Prop :=
 | hold_event : selected e s = None -> wrote (index e) prev = false ->
   agrees_before e s prev past -> operation_at e s prev past
 | write_event f origin :
   List.In f A.families -> alu (A.op f) ->
   selected e s = Some (A.out f) -> wrote (index e) prev = true ->
   owner past = Some origin ->
   Store.acc 8279%num prev = from_nat 3 0 ->
   Store.acc 76115%num origin = from_nat 7 (function (A.op f)) ->
   A.operand (A.left_alias f) (A.left f) s = Store.acc 76117%num origin ->
   A.operand (A.right_alias f) (A.right f) s = Store.acc 76116%num origin ->
   operation_at e s prev past.
Lemma from_operation e s prev past :
 List.Forall alu_result past -> operation_at e s prev past -> transaction e s prev past.
Proof.
 move=> Results Op. destruct Op as [No Idle Prior|f origin In Kind Sel Hit Own Unit Code X Y].
 - exact (idle e s prev past No Idle Prior).
 - have Value := origin_result past origin Results Own _ Kind Code.
   have Alu : unit_for (A.op f) = AluLane.
   { destruct (A.op f); try discriminate Kind; reflexivity. }
   apply (retire e s prev past f origin _ _ In Sel Hit Own X Y).
   + rewrite Alu. exact Unit.
   + rewrite Alu. exact (f_equal (low 64) Value).
Qed.
Local Notation observation := LoFormalCircuit.LoFormalCircuit.observation_phase.
Definition operations e choices samples result :=
 forall state stores, C.state_at [::] (C.final_state result) = Some state ->
 actual_log choices samples result stores ->
 enabled (target (path e)) choices (observation samples) state ->
 match behead stores with
 | [::] => event e (C.current_values state) [::]
 | prev::past => operation_at e (C.current_values state) prev past
 end.
Theorem checked_operations e choices samples result :
 List.In e lanes -> generated_lo_run choices samples = Some result ->
 operations e choices samples result ->
 property (target (path e)) choices (observation samples) (C.final_state result).
Proof.
 move=> In Run Steps. apply (checked_transactions e choices samples result In Run).
 move=> st stores Root Log On. have T := Steps st stores Root Log On.
 destruct Log as [init [_ Log]]. have Fields := results _ _ _ _ _ Log.
 destruct stores as [|cur [|prev past]]; try exact T.
 exact (from_operation e _ _ _ (List.Forall_inv_tail (List.Forall_inv_tail Fields)) T).
Qed.
End RFALU.
Print Assumptions RFALU.checked_operations.
