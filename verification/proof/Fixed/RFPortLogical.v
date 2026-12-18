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
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortBitwise.
Module RFLogical.
Import RFWriteback RFLocalStep RFLaneEvent RFCommit RFCapture DUTALUBitwise64LocalFacts.
Module A := RFArithmetic.
Definition opcode o :=
 match o with XorOp => A.XorOp | OrOp => A.OrOp | AndOp => A.AndOp end.
Lemma eval_logical o x y :
 A.evaluate (opcode o) x y = C.fit (Fuint 64) (calculate o x y).
Proof.
 destruct o; unfold A.evaluate,A.calculate; cbn [opcode A.slice A.primitive A.width_of calculate L.ebinop_op];
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0; reflexivity.
Qed.
Lemma route : chain S.table S.base regs 64 8860%num 76393%num [::23187].
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary.
Definition logical_result s :=
 forall o, Store.acc 76115%num s = from_nat 7 (tag o) ->
 Store.acc (commit_port AluLane) s = A.evaluate (opcode o) (Store.acc 76117%num s) (Store.acc 76116%num s).
Lemma results choices initial xs states stores :
 logged choices initial xs states stores -> List.Forall logical_result stores.
Proof.
 move=> Log. induction Log as [|prefix previous prior sample states st Log IH Eval Root].
 - constructor.
 - constructor; last exact IH. move=> o Code.
   have [view _] := ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Eval.
   have [state [te Snap]] := S.evaluated _ _ _ _ _ _ Eval.
   have ViewRoot := ActualFlatEdgeView.view_root view.
   rewrite Root in ViewRoot. have Eq := Some_inj ViewRoot. subst st.
   rewrite (S.root Snap) in Root. have Eq := Some_inj Root. subst state.
   have V := DUTALUBitwise64LocalOutput.selected_output view o Code.
   unfold ActualRegisterLane.lane_store in V.
   cbn [commit_port]. rewrite (path_value Snap _ _ _ _ route) V P.fit_idempotent eval_logical. reflexivity.
Qed.
Lemma origin_result stores origin :
 List.Forall logical_result stores -> owner stores = Some origin -> logical_result origin.
Proof.
 move=> All. induction All as [|s rest H All IH]; first discriminate.
 cbn [owner]. case: (is_zero _); first exact IH.
 move=> Eq. by rewrite -(Some_inj Eq).
Qed.
(* Checked inventory of all register, immediate and compressed logical
   outputs among the arithmetic descriptors. *)
Definition logical f :=
 match A.op f with A.XorOp | A.OrOp | A.AndOp => true | _ => false end.
Lemma inventory : map A.out (filter logical A.families) =
 [::54279%num;54464%num;54647%num;55059%num;60018%num;60135%num;
    60490%num;61535%num;61647%num;61759%num].
Proof. reflexivity. Qed.
Inductive operation_at e s prev past : Prop :=
 | hold_event : selected e s = None -> wrote (index e) prev = false ->
   agrees_before e s prev past -> operation_at e s prev past
 | write_event f origin o :
   List.In f A.families -> A.op f = opcode o ->
   selected e s = Some (A.out f) -> wrote (index e) prev = true ->
   owner past = Some origin ->
   Store.acc 8279%num prev = from_nat 3 0 ->
   Store.acc 76115%num origin = from_nat 7 (tag o) ->
   A.operand (A.left_alias f) (A.left f) s = Store.acc 76117%num origin ->
   A.operand (A.right_alias f) (A.right f) s = Store.acc 76116%num origin ->
   operation_at e s prev past.
Lemma from_operation e s prev past :
 List.Forall logical_result past -> operation_at e s prev past -> transaction e s prev past.
Proof.
 move=> Results Op. destruct Op as [No Idle Prior|f origin o In Kind Sel Hit Own Unit Code X Y].
 - exact (idle e s prev past No Idle Prior).
 - have Value := origin_result past origin Results Own o Code.
   have Alu : unit_for (A.op f) = AluLane by rewrite Kind; destruct o.
   apply (retire e s prev past f origin _ _ In Sel Hit Own X Y).
   + rewrite Alu. exact Unit.
   + by rewrite Alu Value Kind.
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
End RFLogical.
Print Assumptions RFLogical.checked_operations.
