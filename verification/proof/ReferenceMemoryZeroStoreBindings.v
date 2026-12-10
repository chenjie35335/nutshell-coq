From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
From NutProof Require ReferenceSBDataSelectionBindings.
Module ReferenceMemoryZeroStoreBindings.
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_34467;lo_module_0_stmt_34468;lo_module_0_stmt_34770;lo_module_0_stmt_34771;lo_module_0_stmt_35064;lo_module_0_stmt_35090;lo_module_0_stmt_35091;lo_module_0_stmt_35384;lo_module_0_stmt_37446;lo_module_0_stmt_37447;lo_module_0_stmt_37740].
Definition positions:seq nat:=[::34467;34468;34770;34771;35064;35090;35091;35384;37446;37447;37740].
Lemma selected_slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_bounds:all(fun i=>i<size lo_module_0_stmts)positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_filter:all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma member_pending st:List.In st statements ->List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have In:=Member. rewrite -selected_slice in In.
   apply(ReferenceSBDataSelectionBindings.ReferenceSBDataSelectionBindings.selected_nth_member(@Sskip VarOrder.T)lo_module_0_stmts positions).
   + move=> i IM. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_bounds IM).
   + exact In.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_filter Member).
Qed.
End ReferenceMemoryZeroStoreBindings.
