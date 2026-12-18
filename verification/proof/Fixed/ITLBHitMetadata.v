From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone ValueFlowCertificates.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring ITLBRequestCommandHistory ITLBFlagTypes ITLBTypeQuery ITLBMissRefillLeaf ITLBRefillPairCone ValueFlowBitTargets ITLBMetaFlagCone ITLBMetaAccessHistory ITLBMetaFieldWidths TLBPackedFlagMath TLBAccessedBits ITLBMetadataInputs ITLBMetadataSelect ITLBRefillAccess ITLBHitRefillFlag.
Module ITLBHitMetadata.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Lemma P0:List.In (@Snode VarOrder.T (7058%num) (@Emux VarOrder.T (@Eref VarOrder.T (7062%num)) (@Eref VarOrder.T (5756%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95444] .
 { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95444]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95444 [::lo_module_0_stmt_95444]); by left]. Qed.
Lemma P1:List.In (@Snode VarOrder.T (7057%num) (@Emux VarOrder.T (@Eref VarOrder.T (7061%num)) (@Eref VarOrder.T (5755%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95445] .
 { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95445]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95445 [::lo_module_0_stmt_95445]); by left]. Qed.
Lemma P2:List.In (@Snode VarOrder.T (7055%num) (@Emux VarOrder.T (@Eref VarOrder.T (7060%num)) (@Eref VarOrder.T (5754%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95446] .
 { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95446]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95446 [::lo_module_0_stmt_95446]); by left]. Qed.
Lemma P3:List.In (@Snode VarOrder.T (7053%num) (@Emux VarOrder.T (@Eref VarOrder.T (7059%num)) (@Eref VarOrder.T (5753%num)) (@Econst VarOrder.T (Fuint 1) [:: false]))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95447] .
 { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95447]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95447 [::lo_module_0_stmt_95447]); by left]. Qed.
Lemma P4:List.In (@Snode VarOrder.T (7056%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (7058%num)) (@Eref VarOrder.T (7057%num)))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95448] .
 { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95448]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95448 [::lo_module_0_stmt_95448]); by left]. Qed.
Lemma P5:List.In (@Snode VarOrder.T (7054%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (7056%num)) (@Eref VarOrder.T (7055%num)))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95449] .
 { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95449]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95449 [::lo_module_0_stmt_95449]); by left]. Qed.
Lemma P6:List.In (@Snode VarOrder.T (7052%num) (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (7054%num)) (@Eref VarOrder.T (7053%num)))) lo_module_0_stmts.
Proof. have B:all(fun j=>j<size lo_module_0_stmts)[::95450] .
 { vm_compute; reflexivity. }
 apply(selected_nth_member (@Sskip VarOrder.T) _ [::95450]); [move=> j H; exact(N.all_list_member _ _ _ _ B H)|change(List.In lo_module_0_stmt_95450 [::lo_module_0_stmt_95450]); by left]. Qed.
Lemma wire_5756:check_wire S.table S.base 5756%num 121.
Proof. vm_compute; reflexivity. Qed.
Lemma wire_5755:check_wire S.table S.base 5755%num 121.
Proof. vm_compute; reflexivity. Qed.
Lemma wire_5754:check_wire S.table S.base 5754%num 121.
Proof. vm_compute; reflexivity. Qed.
Lemma wire_5753:check_wire S.table S.base 5753%num 121.
Proof. vm_compute; reflexivity. Qed.
Lemma type_7058:ITLBTypeQuery.ITLBTypeQuery.checked 7058%num(Fuint 121)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma type_7057:ITLBTypeQuery.ITLBTypeQuery.checked 7057%num(Fuint 121)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma type_7055:ITLBTypeQuery.ITLBTypeQuery.checked 7055%num(Fuint 121)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma type_7053:ITLBTypeQuery.ITLBTypeQuery.checked 7053%num(Fuint 121)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma type_7056:ITLBTypeQuery.ITLBTypeQuery.checked 7056%num(Fuint 121)=true.
Proof. vm_compute; reflexivity. Qed.
Lemma type_7054:ITLBTypeQuery.ITLBTypeQuery.checked 7054%num(Fuint 121)=true.
Proof. vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem good choices init start xs phase previous sample states(view:edge_view choices phase previous sample states):
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0]0%num[::][::]init true=Some start ->
 ProtocolRun.execute choices start xs previous ->
 TLBAccessedBits.TLBAccessedBits.entry_good(Store.acc 7052%num(lane_store view)).
Proof.
 move=> Init Trace. have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have T5756:=wire Snap 5756%num 121 wire_5756.
 have T5755:=wire Snap 5755%num 121 wire_5755.
 have T5754:=wire Snap 5754%num 121 wire_5754.
 have T5753:=wire Snap 5753%num 121 wire_5753.
 have T7058:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7058%num(Fuint 121)type_7058.
 have T7057:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7057%num(Fuint 121)type_7057.
 have T7055:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7055%num(Fuint 121)type_7055.
 have T7053:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7053%num(Fuint 121)type_7053.
 have T7056:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7056%num(Fuint 121)type_7056.
 have T7054:=ITLBTypeQuery.ITLBTypeQuery.typed Snap 7054%num(Fuint 121)type_7054.
 have I7058:=ITLBMetadataInputs.ITLBMetadataInputs.good false false choices init start xs phase previous sample states view Init Trace.
 have G7058:=ITLBMetadataSelect.ITLBMetadataSelect.masked view 7058%num 7062%num 5756%num (snode_is_pending _ _ _ P0)T5756 I7058.
 have I7057:=ITLBMetadataInputs.ITLBMetadataInputs.good false true choices init start xs phase previous sample states view Init Trace.
 have G7057:=ITLBMetadataSelect.ITLBMetadataSelect.masked view 7057%num 7061%num 5755%num (snode_is_pending _ _ _ P1)T5755 I7057.
 have I7055:=ITLBMetadataInputs.ITLBMetadataInputs.good true false choices init start xs phase previous sample states view Init Trace.
 have G7055:=ITLBMetadataSelect.ITLBMetadataSelect.masked view 7055%num 7060%num 5754%num (snode_is_pending _ _ _ P2)T5754 I7055.
 have I7053:=ITLBMetadataInputs.ITLBMetadataInputs.good true true choices init start xs phase previous sample states view Init Trace.
 have G7053:=ITLBMetadataSelect.ITLBMetadataSelect.masked view 7053%num 7059%num 5753%num (snode_is_pending _ _ _ P3)T5753 I7053.
 have G7056:=ITLBMetadataSelect.ITLBMetadataSelect.union view 7056%num 7058%num 7057%num (snode_is_pending _ _ _ P4)T7058 T7057 G7058 G7057.
 have G7054:=ITLBMetadataSelect.ITLBMetadataSelect.union view 7054%num 7056%num 7055%num (snode_is_pending _ _ _ P5)T7056 T7055 G7056 G7055.
 have G7052:=ITLBMetadataSelect.ITLBMetadataSelect.union view 7052%num 7054%num 7053%num (snode_is_pending _ _ _ P6)T7054 T7053 G7054 G7053.
 exact G7052.
Qed.
Print Assumptions good.
End ITLBHitMetadata.
