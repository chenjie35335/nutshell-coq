From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows XbarSourceSelection XbarSourceBits XbarResponseTagsCone XbarTagFacts.
Module XbarResponseTagsActive.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V := ValueFlowCertificates.ValueFlowCertificates.
Module K := XbarResponseTagsCone.XbarResponseTagsCone.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Lemma input_wire : check_wire S.table S.base 212%num 1.
Proof. vm_compute; reflexivity. Qed.
Lemma response_member : List.In (@Snode VarOrder.T 7272%num (@Eref VarOrder.T 212%num)) lo_module_0_stmts.
Proof.
 apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts [::94977]).
 - move=> i Member. simpl in Member. destruct Member as [<-|[]]. vm_compute; reflexivity.
 - change (List.In lo_module_0_stmt_94977 [::lo_module_0_stmt_94977]). by left.
Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem nonzero client choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 is_zero (Store.acc (XbarTags.XbarTags.response_id client) (lane_store view)) = false ->
 Store.acc 7196%num (lane_store view) = XbarTags.XbarTags.word client /\
 Store.acc 7272%num (lane_store view) = [::true].
Proof.
 move=> Init Trace Response.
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
 have [_ Output] := K.control_value view client response a b (XbarTags.XbarTags.response_id client) (Fuint 1)
 [::response && XbarTags.XbarTags.matches client a b] Front ltac:(unfold K.targets; by left).
 have Live := Logic.eq_trans (Logic.eq_sym (f_equal is_zero Output)) Response.
 have [Word ResponseBit] := XbarTagFacts.XbarTagFacts.selected client response a b Live.
 exact (conj (Logic.eq_trans Source Word) (Logic.eq_trans Resp (f_equal (fun x=>[::x]) ResponseBit))).
Qed.
Print Assumptions nonzero.
End XbarResponseTagsActive.
