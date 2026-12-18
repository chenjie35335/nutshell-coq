From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot CheckerRows CheckerWiring
 FakeCacheTypes FakeCacheResponseCone XbarResponseSource.
Module XbarCacheResponse.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Lemma input_wire : check_wire S.table S.base 212%num 1.
Proof. vm_compute; reflexivity. Qed.
Lemma cache_path : chain S.table S.base regs 1 212%num 3442%num [::102769;99559].
Proof. vm_compute; reflexivity. Qed.
Lemma relay_member : List.In (@Snode VarOrder.T 7272%num (@Eref VarOrder.T 212%num)) lo_module_0_stmts.
Proof. exact XbarResponseSource.XbarResponseSource.response_member. Qed.
Lemma result_cases b : C.fit (Fuint 1) [::b] = [::true] -> b = true.
Proof. destruct b; vm_compute; intros H; [reflexivity|discriminate]. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem relay {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 Store.acc 7272%num (lane_store view) = [::true] -> Store.acc 3442%num (lane_store view) = [::true].
Proof.
 move=> Response.
 have Snap := ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have InputType := wire Snap 212%num 1 input_wire.
 have [_ Word] := P.node_legacy choices phase [::] (view_types view) (lane_store view)
 7272%num (@Eref VarOrder.T 212%num)
 (view_nodes view _ _ (snode_is_pending _ _ _ relay_member)) Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Word. rewrite InputType P.value_ref in Word.
 have Link := path_value Snap 1 212%num 3442%num [::102769;99559] cache_path.
 rewrite Link P.fit_idempotent in Word.
 have Typ := FakeCacheTypes.FakeCacheTypes.typed Snap 3442%num (Fuint 1)
 ltac:(unfold FakeCacheTypes.FakeCacheTypes.targets; cbn [List.In]; tauto).
 have Member := FakeCacheResponseCone.FakeCacheResponseCone.member
 (@Snode VarOrder.T 3442%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 3482%num) (@Eref VarOrder.T 3481%num)))
 ltac:(unfold FakeCacheResponseCone.FakeCacheResponseCone.nodes; right; right; by left).
 have [b Bits] := ActualEdgeSnapshot.ActualEdgeSnapshot.node_bit view 3442%num
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 3482%num) (@Eref VarOrder.T 3481%num))
 (snode_is_pending _ _ _ Member) Typ.
 rewrite Bits in Word.
 have Eq := Logic.eq_trans (Logic.eq_sym Word) Response.
 have B := result_cases b Eq. by rewrite B in Bits.
Qed.
Theorem cpu choices init start xs phase previous sample states
 (view:edge_view choices phase previous sample states) :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true = Some start ->
 ProtocolRun.execute choices start xs previous ->
 Store.acc 7240%num (lane_store view) = [::true] -> Store.acc 3442%num (lane_store view) = [::true].
Proof.
 move=> Init Trace Response.
 have [_ Inner] := XbarResponseSource.XbarResponseSource.actual choices init start xs
 phase previous sample states view Init Trace Response.
 exact (relay view Inner).
Qed.
Print Assumptions relay.
Print Assumptions cpu.
End XbarCacheResponse.
