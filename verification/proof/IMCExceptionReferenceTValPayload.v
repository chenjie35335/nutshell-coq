From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel LoExpressionFacts TypeFlowCertificates.
From NutProof Require IMCExceptionReferenceTVal IMCExceptionReferenceCause.

Module IMCExceptionReferenceTValPayload.
Import IMCExceptionReferenceTValBindings.IMCExceptionReferenceTValBindings.
Import IMCExceptionReferenceTVal.IMCExceptionReferenceTVal.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Local Opaque nodes fields lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.

(* In this circuit the instruction arm is guarded by 1. Illegal
   instruction code 2 explicitly selects zero. *)
Definition classified (cause instruction load store:bits) : bits :=
 if cause==from_nat 6 2 then zeros 64 else
 if cause==from_nat 6 1 then low 64 (zext 32 instruction) else
 if cause==from_nat 6 11 then zeros 64 else
 if cause==from_nat 6 6 then low 64 store else
 if cause==from_nat 6 4 then low 64 load else zeros 64.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).
Local Notation saved := (LoCircuit.LoCircuit.next_registers (view_state view)).
Local Notation result := (classified (Store.acc 14917%num s) (Store.acc 14922%num s)
  (Store.acc 15120%num s) (Store.acc 15116%num s)).
Lemma instruction_type : TE.vtyp 14922%num te=Fuint 32.
Proof.
 apply (checked_type_targets_sound fields nodes [::14922%num] (Fuint 32) te).
 - apply List.Forall_forall. move=>[key typ] In. exact (field_type view key typ In).
 - apply (formal_node_equations_give_type_equations choices phase [::] te s).
   exact (ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view nodes tags node_pending).
 - exact word32.
 - by left.
Qed.
Lemma code_size : size (Store.acc 14917%num s)=6.
Proof.
 have C:List.In lo_module_0_stmt_30018 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
    by exact (IMCExceptionReferenceCause.IMCExceptionReferenceCause.entry 0 Logic.eq_refl).
 unfold lo_module_0_stmt_30018 in C.
 have [TC VC]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ C) Logic.eq_refl.
 have T:=IMCExceptionReferenceCause.IMCExceptionReferenceCause.typed view _ _
    IMCExceptionReferenceCause.IMCExceptionReferenceCause.width6.
 by rewrite VC -TC T fit_uint_low size_low.
Qed.
Lemma compared i dst width code :
 i < size statements ->
 nth (@Sskip VarOrder.T) statements i = @Snode VarOrder.T dst
    (@Eprim_binop VarOrder.T (Bcomp Beq)
      (@Econst VarOrder.T (Fuint width) (from_nat width code)) (@Eref VarOrder.T 14917%num)) ->
 width <= 6 -> zext (6-width) (from_nat width code)=from_nat 6 code ->
 is_zero (Store.acc dst s)= ~~ (Store.acc 14917%num s == from_nat 6 code).
Proof.
 move=>Bound E W C.
 have In:=member i Bound. rewrite E in In.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ In) Logic.eq_refl.
 have T:=IMCExceptionReferenceCause.IMCExceptionReferenceCause.typed view _ _
    IMCExceptionReferenceCause.IMCExceptionReferenceCause.width6.
 rewrite value_binary value_ref value_literal in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite T size_from_nat subnn zext0 in V.
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp] in V.
 rewrite size_from_nat code_size (maxn_idPr W) subnn zext0 C eq_sym in V.
 rewrite V. by case:(Store.acc 14917%num s == from_nat 6 code).
Qed.
Lemma zero_high i dst g a :
 i < size statements ->
 nth (@Sskip VarOrder.T) statements i = @Snode VarOrder.T dst
    (@Emux VarOrder.T (@Eref VarOrder.T g) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T a)) ->
 a \in targets ->
 Store.acc dst s=low 64 (if is_zero (Store.acc g s) then Store.acc a s else zeros 64).
Proof.
 move=>Bound E /seq_In A. have In:=member i Bound. rewrite E in In.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ In) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (node_type view _ A) !zext0 in V.
 rewrite V. case:(is_zero (Store.acc g s)); apply fit_uint_low.
Qed.
Lemma load_choice :
 Store.acc 14926%num s=low 64 (if is_zero (Store.acc 14928%num s) then zeros 64 else Store.acc 10274%num s).
Proof.
 have In:List.In lo_module_0_stmt_51533 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
    by exact (member 54 Logic.eq_refl).
 unfold lo_module_0_stmt_51533 in In.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ In) Logic.eq_refl.
 rewrite value_mux !value_ref value_literal in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (node_type view 10274%num (seq_In 10274%num targets Logic.eq_refl)) !zext0 in V.
 rewrite V. case:(is_zero (Store.acc 14928%num s)); apply fit_uint_low.
Qed.
Lemma instruction_choice :
 Store.acc 14919%num s=low 64 (if is_zero (Store.acc 14923%num s) then Store.acc 14921%num s else zext 32 (Store.acc 14922%num s)).
Proof.
 have In:List.In lo_module_0_stmt_51536 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
    by exact (member 51 Logic.eq_refl).
 unfold lo_module_0_stmt_51536 in In.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ In) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite instruction_type (node_type view 14921%num (seq_In 14921%num targets Logic.eq_refl)) !zext0 in V.
 rewrite V. case:(is_zero (Store.acc 14923%num s)); apply fit_uint_low.
Qed.

Theorem selected_payload : low 64 (Store.acc 14906%num s)=result.
Proof.
 rewrite (zero_high 50 14906%num 14920%num 14919%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
   instruction_choice
   (zero_high 52 14921%num 14925%num 14924%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
   (mux view 53 14924%num 14927%num 10271%num 14926%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
   load_choice
   (alias view 60 10271%num 15116%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
   (alias view 61 10274%num 15120%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
   (compared 55 14920%num 2 2 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
   (compared 56 14923%num 1 1 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
   (compared 57 14925%num 4 11 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
   (compared 58 14927%num 3 6 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
   (compared 59 14928%num 3 4 Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl).
 unfold classified.
 case:(Store.acc 14917%num s == from_nat 6 2); first by reflexivity.
 case:(Store.acc 14917%num s == from_nat 6 1); first by cbn[negb]; rewrite !(low_low _ (leqnn 64)).
 case:(Store.acc 14917%num s == from_nat 6 11); first by reflexivity.
 case:(Store.acc 14917%num s == from_nat 6 6); first by cbn[negb]; rewrite !(low_low _ (leqnn 64)).
 case:(Store.acc 14917%num s == from_nat 6 4); last by reflexivity.
 by cbn[negb]; rewrite !(low_low _ (leqnn 64)).
Qed.

Theorem machine_mtval :
 is_zero (Store.acc 9772%num s)=false -> is_zero (Store.acc 14810%num s)=false ->
 is_zero (Store.acc 14872%num s)=true -> Store.acc 14551%num s=from_nat 8 64 ->
 Store.acc 8981%num s=result.
Proof.
 move=>V E M X. have [L H]:=IMCExceptionReferenceCause.IMCExceptionReferenceCause.rv64_flags view X.
 by rewrite (proj2 (machine_ports view V E M L H)) selected_payload.
Qed.
Theorem machine_output :
 is_zero (Store.acc 9772%num s)=false -> is_zero (Store.acc 14810%num s)=false ->
 is_zero (Store.acc 14872%num s)=true -> Store.acc 14551%num s=from_nat 8 64 ->
 no_csr_instruction s ->
 Store.acc 8960%num s=low 64 (Store.acc 9653%num s) /\ Store.acc 8981%num s=result.
Proof.
 move=>V E M X NoCSR. split; last exact (machine_mtval V E M X).
 have [L H]:=IMCExceptionReferenceCause.IMCExceptionReferenceCause.rv64_flags view X.
 rewrite (proj1 (machine_ports view V E M L H)) (proj1 (software view NoCSR)) (proj1 (old_values view)).
 by rewrite !(low_low _ (leqnn 64)).
Qed.
Theorem machine_next :
 is_zero (Store.acc 8902%num s)=true ->
 is_zero (Store.acc 9772%num s)=false -> is_zero (Store.acc 14810%num s)=false ->
 is_zero (Store.acc 14872%num s)=true -> Store.acc 14551%num s=from_nat 8 64 ->
 no_csr_instruction s ->
 Store.acc 9653%num saved=low 64 (Store.acc 9653%num s) /\ Store.acc 9665%num saved=result.
Proof.
 move=>R V E M X NoCSR.
 have [S N]:=IMCExceptionReferenceTVal.IMCExceptionReferenceTValNext.reset_clear view R.
 rewrite S N. exact (machine_output V E M X NoCSR).
Qed.
End Actual.
Print Assumptions selected_payload.
Print Assumptions machine_mtval.
Print Assumptions machine_output.
Print Assumptions machine_next.
End IMCExceptionReferenceTValPayload.
