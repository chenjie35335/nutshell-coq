From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring XbarSourceSelection XbarSourceBits XbarResponseCone.
Module XbarResponsePort.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module K := XbarResponseCone.XbarResponseCone.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Lemma input_wire : check_wire S.table S.base 212%num 1.
Proof. vm_compute; reflexivity. Qed.
Lemma response_member : List.In (@Snode VarOrder.T 7272%num (@Eref VarOrder.T 212%num)) lo_module_0_stmts.
Proof.
 apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts [::94977]).
 - move=> i Member. simpl in Member. destruct Member as [<-|[]]. vm_compute; reflexivity.
 - change (List.In lo_module_0_stmt_94977 [::lo_module_0_stmt_94977]). by left.
Qed.
Lemma result_cases response a b :
 [::true] = [::K.result response a b] -> a = false /\ b = false /\ response = true.
Proof. destruct response,a,b; vm_compute; intros H; try discriminate; auto. Qed.
Lemma cpu_path : chain S.table S.base regs 1 1068%num 7240%num [::102449;99280;102834;95014].
Proof. vm_compute; reflexivity. Qed.
Lemma bit_true b : C.fit (Fuint 1) [::b] = [::true] -> b = true.
Proof. destruct b; vm_compute; intros H; [reflexivity|discriminate]. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem bits choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 exists bit, Store.acc 7240%num (lane_store view) = [::bit].
Proof.
 move=> Init Trace.
 have Snap := ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have InputType := wire Snap 212%num 1 input_wire.
 have [RespType RespWord] := P.node_legacy choices phase [::] (view_types view) (lane_store view)
 7272%num (@Eref VarOrder.T 212%num)
 (view_nodes view _ _ (snode_is_pending _ _ _ response_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in RespType. rewrite InputType in RespType.
 have [response Resp] := ActualEdgeSnapshot.ActualEdgeSnapshot.node_bit view
 7272%num (@Eref VarOrder.T 212%num) (snode_is_pending _ _ _ response_member) RespType.
 have [a [b Source]] := XbarSourceBits.XbarSourceBits.current choices init start xs
 phase previous sample states view Init Trace.
 have SourceType := XbarSourceSelection.XbarSourceSelection.typed view 7196%num
 ltac:(unfold XbarSourceSelection.XbarSourceSelection.fields; by left).
 have Front : V.frontier_facts (view_types view) (lane_store view) (K.frontier response a b).
 { unfold V.frontier_facts,K.frontier. constructor.
   - exact (conj SourceType Source).
   - constructor; last constructor. exact (conj RespType Resp). }
 have [_ Output] := K.control_value view response a b 7240%num (Fuint 1)
 [::K.result response a b] Front ltac:(unfold K.targets; by left).
 exists (K.result response a b). exact Output.
Qed.
Theorem cpu choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 1068%num (lane_store view) = [::true] ->
 Store.acc 7240%num (lane_store view) = [::true].
Proof.
 move=> Init Trace Response.
 have [b Word] := bits choices init start xs phase previous sample states view Init Trace.
 have Link := path_value (ActualEdgeSnapshot.ActualEdgeSnapshot.snap view) 1 1068%num 7240%num
 [::102449;99280;102834;95014] cpu_path.
 rewrite Word in Link.
 have B := bit_true b (Logic.eq_trans (Logic.eq_sym Link) Response).
 by rewrite B in Word.
Qed.
Print Assumptions cpu.
Print Assumptions bits.
End XbarResponsePort.
