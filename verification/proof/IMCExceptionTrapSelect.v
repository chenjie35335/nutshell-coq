From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require DUTTrapRedirect JumpRedirectTargetBindings.
From NutProof Require IMCExceptionTrapMachine.
Module IMCExceptionTrapSelect.
Import DUTTrapRedirect.DUTTrapRedirect.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ActualRegisterLane.ActualRegisterLane.
Lemma alias_bound : 21392<size lo_module_0_stmts.
Proof. vm_compute. reflexivity. Qed.
Lemma alias_at : nth (@Sskip VarOrder.T) lo_module_0_stmts 21392=lo_module_0_stmt_21392.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids TE.vtyp.
Lemma alias_pending : List.In lo_module_0_stmt_21392 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -alias_at. exact(nth_list_member _ _ _ _ alias_bound).
 - reflexivity.
Qed.
Local Opaque LoCircuit.LoCircuit.pending.
Ltac route_member := apply DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_pending;
 cbn[DUTTrapRedirectBindings.DUTTrapRedirectBindings.control_equation_statements List.In];tauto.
Section Actual.
Context {choices p0 older i0 s0}
 (ex:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0).
Local Notation wires := (lane_store ex).

(* trap_redirect proves the final redirect bit. The saved target requires
   the intermediate CSR select even if a later stage could mask it. *)
Lemma csr_selected :
 Store.acc 42680%num wires=[::true] -> Store.acc 41764%num wires=[::true].
Proof.
 move=>Trap.
 have [lhs L]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit ex 43244%num
   (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 41543%num) (@Eref VarOrder.T 43245%num))
   ltac:(route_member) (bit_type ex 43244%num Logic.eq_refl).
 have [rhs R]:=EffectiveWriteIntent.EffectiveWriteIntent.node_bit ex 43136%num
   (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 43723%num) (@Eref VarOrder.T 43314%num))
   ltac:(route_member) (bit_type ex 43136%num Logic.eq_refl).
 have First:=bor_value ex 43243%num 43244%num 42680%num lhs true ltac:(route_member)
   (bit_type ex 43244%num Logic.eq_refl) (bit_type ex 42680%num Logic.eq_refl) L Trap.
 rewrite orbT in First.
 have Second:=bor_value ex 42044%num 43243%num 43136%num true rhs ltac:(route_member)
   (bit_type ex 43243%num Logic.eq_refl) (bit_type ex 43136%num Logic.eq_refl) First R.
 rewrite (lane_reference_connection ex 41764%num 42044%num 1 ltac:(route_member)
   (bit_type ex 41764%num Logic.eq_refl)) Second. reflexivity.
Qed.
Theorem actual_csr_target :
 is_zero (Store.acc 43136%num wires)=true ->
 Store.acc 42680%num wires=[::true] ->
 is_zero (Store.acc 42784%num wires)=true ->
 Store.acc 41764%num wires=[::true] /\
 Store.acc 41783%num wires=low 39 (Store.acc 41897%num wires).
Proof.
 move=>Satp Trap Machine.
 split;first exact(csr_selected Trap).
 have Active:is_zero (Store.acc 42680%num wires)=false by rewrite Trap.
 have Target:=IMCExceptionTrapMachine.IMCExceptionTrapMachine.machine_target ex Satp Active Machine.
 have Field:=JumpRedirectTargetBindings.JumpRedirectTargetBindings.field_type ex 41783%num (Fuint 39)
   ltac:(cbn[JumpRedirectTargetBindings.JumpRedirectTargetBindings.fields List.In];tauto).
 have Alias:=lane_reference_connection ex 41783%num 42045%num 39 alias_pending Field.
 by rewrite Alias Target fit_uint_low (low_low _ (leqnn 39)).
Qed.
End Actual.
Print Assumptions csr_selected.
Print Assumptions actual_csr_target.
End IMCExceptionTrapSelect.
