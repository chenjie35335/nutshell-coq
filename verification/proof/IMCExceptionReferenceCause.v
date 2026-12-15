From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership LoExpressionFacts TypeFlowCertificates.
From NutProof Require IMCExceptionReferenceBindings IMCExceptionReferenceTarget.
Module IMCExceptionReferenceCause.
Import IMCExceptionReferenceBindings.IMCExceptionReferenceBindings.
Import ActualFlatEdgeView.ActualFlatEdgeView.
Import ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition ids : seq nat := [::30018;51492;51493;51552;51547;45538;45539;44148].
Definition stmts : seq (fstmt VarOrder.T) :=
 [::lo_module_0_stmt_30018;lo_module_0_stmt_51492;lo_module_0_stmt_51493;lo_module_0_stmt_51552;
    lo_module_0_stmt_51547;lo_module_0_stmt_45538;lo_module_0_stmt_45539;lo_module_0_stmt_44148].
Lemma source_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) ids=stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma limits : all (fun n=>n<size lo_module_0_stmts) ids=true.
Proof. vm_compute. reflexivity. Qed.
Lemma ready : all x0_pending_filter stmts=true.
Proof. vm_compute. reflexivity. Qed.
Definition width id w := check_type_targets [::id] (Fuint w)
  (propagate_node_types nodes (frontier_type_table fields)).
Lemma width6 : width 14917%num 6=true.
Proof. vm_compute. reflexivity. Qed.
Lemma width32 : width 14902%num 32=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque nodes fields lo_module_0_stmts LoCircuit.LoCircuit.reg_ids TE.vtyp.
Lemma entry n : n<size stmts ->
 List.In (nth (@Sskip VarOrder.T) stmts n) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Bound. have In:=nth_list_member _ (@Sskip VarOrder.T) stmts n Bound.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts ids).
   + move=>j At. exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ limits At).
   + by rewrite source_slice.
 - exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ready In).
Qed.
Local Opaque LoCircuit.LoCircuit.pending.
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).
Lemma typed id w : width id w=true -> TE.vtyp id te=Fuint w.
Proof.
 move=>Checked. unfold width in Checked. apply(checked_type_targets_sound fields nodes [::id] (Fuint w) te).
 - apply List.Forall_forall. move=>[key typ] In. exact(field_type view key typ In).
 - apply(formal_node_equations_give_type_equations choices phase [::] te s).
   exact(ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view nodes tags node_pending).
 - exact Checked.
 - by left.
Qed.
Theorem rv64_flags :
 Store.acc 14551%num s=from_nat 8 64 ->
 is_zero (Store.acc 14895%num s)=true /\ is_zero (Store.acc 14904%num s)=false.
Proof.
 move=>XLEN.
 have P:List.In lo_module_0_stmt_44148 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
    by exact(entry 7 Logic.eq_refl).
 have L:List.In lo_module_0_stmt_45538 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
    by exact(entry 5 Logic.eq_refl).
 have H:List.In lo_module_0_stmt_45539 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
    by exact(entry 6 Logic.eq_refl).
 unfold lo_module_0_stmt_44148 in P. unfold lo_module_0_stmt_45538 in L. unfold lo_module_0_stmt_45539 in H.
 have T:=proj1(view_nodes view _ _ P).
 cbn[LoFirrtl.type_of_fexpr] in T.
 rewrite (IMCExceptionReferenceTarget.IMCExceptionReferenceTarget.field_type view 9632%num (Fuint 8) ltac:(right;by left)) in T.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ L) Logic.eq_refl.
 have [_ W]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ H) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in V. rewrite value_binary value_ref value_literal in W. cbn[LoFirrtl.type_of_fexpr] in V,W.
 rewrite T XLEN in V. rewrite T XLEN in W. rewrite V W. split;reflexivity.
Qed.
Theorem encoded_cause :
 Store.acc 14907%num s=zext 58 (low 6 (Store.acc 14917%num s)).
Proof.
 have C:List.In lo_module_0_stmt_30018 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
    by exact(entry 0 Logic.eq_refl).
 have A:List.In lo_module_0_stmt_51492 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
    by exact(entry 1 Logic.eq_refl).
 have B:List.In lo_module_0_stmt_51493 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
    by exact(entry 2 Logic.eq_refl).
 unfold lo_module_0_stmt_30018 in C. unfold lo_module_0_stmt_51492 in A. unfold lo_module_0_stmt_51493 in B.
 have [TC VC]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ C) Logic.eq_refl.
 have [TA VA]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ A) Logic.eq_refl.
 have [_ VB]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ B) Logic.eq_refl.
 have T:=typed _ _ width6.
 rewrite -TC T fit_uint_low in VC.
 have Size:size (Store.acc 14917%num s)=6 by rewrite VC size_low.
 rewrite value_binary value_ref value_literal in VA. rewrite value_binary value_ref value_literal in VB.
 cbn[LoFirrtl.type_of_fexpr] in TA,VA,VB.
 rewrite T in TA. rewrite T in VA. change (TE.vtyp 14962%num te=Fuint 63) in TA.
 rewrite TA in VB.
 change (Store.acc 14962%num s=LoCircuit.LoCircuit.fit (Fuint 63) (zext 57 (Store.acc 14917%num s))) in VA.
 change (Store.acc 14907%num s=LoCircuit.LoCircuit.fit (Fuint 64) (zext 1 (Store.acc 14962%num s))) in VB.
 have W63:size (zext 57 (Store.acc 14917%num s))=63 by rewrite size_zext Size.
 have W64:size (zext 58 (Store.acc 14917%num s))=64 by rewrite size_zext Size.
 have Exact:low 6 (Store.acc 14917%num s)=Store.acc 14917%num s
   by rewrite -Size low_size.
 rewrite VB VA (fit_at_width 63 _ W63) zext_zext Exact.
 have Sum:(1 + 57)%nat = 58 by reflexivity.
 rewrite Sum. exact (fit_at_width 64 _ W64).
Qed.
Theorem rv64_cause :
 Store.acc 14551%num s=from_nat 8 64 ->
 Store.acc 14886%num s=zext 58 (low 6 (Store.acc 14917%num s)).
Proof.
 move=>XLEN. have [Off On]:=rv64_flags XLEN.
 have A:List.In lo_module_0_stmt_51552 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
    by exact(entry 3 Logic.eq_refl).
 have B:List.In lo_module_0_stmt_51547 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
    by exact(entry 4 Logic.eq_refl).
 unfold lo_module_0_stmt_51552 in A. unfold lo_module_0_stmt_51547 in B.
 have [_ VA]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ A) Logic.eq_refl.
 have [_ VB]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ B) Logic.eq_refl.
 rewrite value_mux !value_ref in VA. rewrite value_mux !value_ref in VB. cbn[LoFirrtl.type_of_fexpr] in VA,VB.
 have T1:=node_type view 14901%num ltac:(unfold targets; do 16 right; by left).
 have T2:=node_type view 14907%num ltac:(unfold targets; do 24 right; by left).
 have T3:=node_type view 14884%num ltac:(unfold targets; do 23 right; by left).
 rewrite (typed _ _ width32) T1 Off in VA. rewrite T2 T3 On in VB.
 change (Store.acc 14886%num s=LoCircuit.LoCircuit.fit (Fuint 64) (zext 0 (Store.acc 14901%num s))) in VA.
 change (Store.acc 14901%num s=LoCircuit.LoCircuit.fit (Fuint 64) (zext 0 (Store.acc 14907%num s))) in VB.
 rewrite VA VB !zext0 fit_idempotent encoded_cause.
 have W:size (zext 58 (low 6 (Store.acc 14917%num s)))=64 by rewrite size_zext size_low.
 exact (fit_at_width 64 _ W).
Qed.
End Actual.
Print Assumptions rv64_flags.
Print Assumptions encoded_cause.
Print Assumptions rv64_cause.
End IMCExceptionReferenceCause.
