From NutFixed Require SharedCircuitAliases.
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution ActualEdgeSnapshot
 CheckerRows CheckerWiring.
Module DTLBExitWidth.
Export SharedCircuitAliases.ExportCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Export SharedCircuitAliases.ExportExpression.

Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Lemma selected : List.In lo_module_0_stmt_99218 lo_module_0_stmts.
Proof.
 apply(selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts [::99218]).
 - move=> i M. simpl in M. destruct M as [<-|[]]. vm_compute; reflexivity.
 - change(List.In lo_module_0_stmt_99218 [::lo_module_0_stmt_99218]). by left.
Qed.
Lemma left_wire : check_wire S.table S.base 106%num 1.
Proof. vm_compute; reflexivity. Qed.
Lemma right_wire : check_wire S.table S.base 3714%num 1.
Proof. vm_compute; reflexivity. Qed.
Lemma bit_true b : C.fit(Fuint 1)[::b]=[::true] -> b=true.
Proof. destruct b; vm_compute; intros H; [reflexivity|discriminate]. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp.
Theorem restore {choices phase previous sample states}
 (view:edge_view choices phase previous sample states) :
 C.fit(Fuint 1)(Store.acc 3656%num(lane_store view))=[::true] ->
 Store.acc 3656%num(lane_store view)=[::true].
Proof.
 move=> Full.
 have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap view.
 have Left:=wire Snap 106%num 1 left_wire.
 have Right:=wire Snap 3714%num 1 right_wire.
 have Node:=view_nodes view 3656%num (@Emux VarOrder.T (@Eref VarOrder.T 3707%num)
 (@Eref VarOrder.T 106%num)(@Eref VarOrder.T 3714%num)) (snode_is_pending _ _ _ selected).
 have Typ:=proj1 Node. cbn[LoFirrtl.type_of_fexpr]in Typ. rewrite Left Right in Typ.
 have[b Word]:=ActualEdgeSnapshot.ActualEdgeSnapshot.node_bit view 3656%num
 (@Emux VarOrder.T (@Eref VarOrder.T 3707%num)(@Eref VarOrder.T 106%num)(@Eref VarOrder.T 3714%num))
 (snode_is_pending _ _ _ selected) Typ.
 have B:=bit_true b (Logic.eq_trans(Logic.eq_sym(f_equal(C.fit(Fuint 1))Word))Full).
 exact(Logic.eq_trans Word(f_equal(fun x=>[::x])B)).
Qed.
Print Assumptions restore.
End DTLBExitWidth.
