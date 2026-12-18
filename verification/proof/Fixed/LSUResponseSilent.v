From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts MscratchWriteOwnerZero.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring LSUResponseRoute LSUResponseFire.
Module LSUResponseSilent.
Export SharedCircuitAliases.ExportCircuit.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module Z := MscratchWriteOwnerZero.MscratchWriteOwnerZero.
Import ActualFlatEdgeView ActualRegisterLane.
Lemma input_path : CheckerWiring.chain CheckerRows.CheckerRows.S.table
 CheckerRows.CheckerRows.S.base CheckerWiring.regs 1 80161%num 1068%num [::18560;23521;94108].
Proof. vm_compute; reflexivity. Qed.
Lemma fitted_path : CheckerWiring.chain CheckerRows.CheckerRows.S.table
 CheckerRows.CheckerRows.S.base CheckerWiring.regs 1 1068%num 1067%num [::102449].
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env.
Theorem response {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 Store.acc 80161%num (lane_store view) = [::false] ->
 is_zero (Store.acc 1808%num (lane_store view)) = true.
Proof.
 move=> Zero. have Snap := ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have Link := CheckerWiring.path_value Snap 1 80161%num 1068%num [::18560;23521;94108] input_path.
 have FitSource := CheckerWiring.path_value Snap 1 1068%num 1067%num [::102449] fitted_path.
 have Fitted : C.fit (Fuint 1) (Store.acc 1068%num (lane_store view)) = Store.acc 1068%num (lane_store view).
 { have Fit := f_equal (C.fit (Fuint 1)) FitSource.
   exact (Logic.eq_trans Fit (Logic.eq_trans (CheckerWiring.fitted_twice 1 _) (Logic.eq_sym FitSource))). }
 have Input := Logic.eq_trans (Logic.eq_sym Fitted) (Logic.eq_trans (Logic.eq_sym Link) Zero).
 have [_ Word] := P.node_legacy choices phase [::] (view_types view) (lane_store view) 1808%num
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 93%num) (@Eref VarOrder.T 1068%num))
 (view_nodes view _ _ (LSUResponseRoute.LSUResponseRoute.member _ LSUResponseFire.LSUResponseFire.response_member)) Logic.eq_refl.
 rewrite Word. apply Z.zero_fit.
 rewrite LoExpressionFacts.value_binary !P.value_ref.
 cbn [LoFirrtl.type_of_fexpr].
 rewrite (LSUResponseRoute.LSUResponseRoute.typed view 93%num
 ltac:(unfold LSUResponseRoute.LSUResponseRoute.fields; do 4 right; left; reflexivity))
 (LSUResponseRoute.LSUResponseRoute.typed view 1068%num
 ltac:(unfold LSUResponseRoute.LSUResponseRoute.fields; do 3 right; left; reflexivity)).
 apply Z.zero_band_uint_right. by rewrite Input.
Qed.
Print Assumptions response.
End LSUResponseSilent.
