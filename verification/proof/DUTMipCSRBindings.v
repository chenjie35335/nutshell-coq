From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic OriginalX0Assertion LoRFRegisterFacts TLBRegisterProjection DUTAdd64Membership.
Module DUTMipCSRBindings.



Inductive kind:=MIP.
Definition reg(_:kind):VarOrder.T:= 41889%num.
Definition update(_:kind):VarOrder.T:= 41987%num.
Definition target k delay:=if delay then N.succ(reg k)else reg k.
Definition decl_index(k:kind)(delay:bool):nat:=if delay then 20894 else 18891.
Definition drive_index(k:kind)(delay:bool):nat:=if delay then 21521 else 21455.
Definition driver k delay:fexpr VarOrder.T:=if delay then @Eref VarOrder.T(reg k)else @Emux VarOrder.T(@Eref VarOrder.T 41544%num)(@Eref VarOrder.T 41988%num)(@Eref VarOrder.T(update k)).
Definition decl_prefix k delay:=take(decl_index k delay)lo_module_0_stmts.
Definition decl_suffix k delay:=drop(decl_index k delay).+1 lo_module_0_stmts.
Definition drive_prefix k delay:=take(drive_index k delay)lo_module_0_stmts.
Definition drive_suffix k delay:=drop(drive_index k delay).+1 lo_module_0_stmts.
Lemma decl_nth k delay:nth(@Sskip VarOrder.T)lo_module_0_stmts(decl_index k delay)=@Sreg VarOrder.T(NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register(target k delay)64 41545%num).
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma drive_nth k delay:nth(@Sskip VarOrder.T)lo_module_0_stmts(drive_index k delay)=@Sfcnct VarOrder.T(target k delay)(driver k delay).
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma decl_bound k delay:decl_index k delay<size lo_module_0_stmts.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma drive_bound k delay:drive_index k delay<size lo_module_0_stmts.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma is_reg k delay:target k delay \in firrtl.LoCircuit.LoCircuit.reg_ids lo_module_0_stmts.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma decl_before k delay:all(NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside(target k delay))(decl_prefix k delay)=true.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma decl_after k delay:all(NutProof.LoRFRegisterFacts.LoRFRegisterFacts.reg_outside(target k delay))(decl_suffix k delay)=true.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma drive_after k delay:all(register_outside(target k delay))(drive_suffix k delay)=true.
Proof. destruct k,delay;vm_compute;reflexivity. Qed.
Lemma decl_split k delay:lo_module_0_stmts=decl_prefix k delay++(@Sreg VarOrder.T(NutProof.LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register(target k delay)64 41545%num))::decl_suffix k delay.
Proof. rewrite(NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ (decl_bound k delay))(decl_nth k delay). reflexivity. Qed.
Lemma drive_split k delay:lo_module_0_stmts=drive_prefix k delay++(@Sfcnct VarOrder.T(target k delay)(driver k delay))::drive_suffix k delay.
Proof. rewrite(NutProof.LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ (drive_bound k delay))(drive_nth k delay). reflexivity. Qed.
Definition positions:seq nat:=[::18868;18869;18870;18871;18872;18873;18874;18875;18876;18877;18878;18879;18880;18881;18882;18883;18884;18885;18886;18887;18888;18889;18890;19686;19695;19700;19702;19707].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18868;lo_module_0_stmt_18869;lo_module_0_stmt_18870;lo_module_0_stmt_18871;lo_module_0_stmt_18872;lo_module_0_stmt_18873;lo_module_0_stmt_18874;lo_module_0_stmt_18875;lo_module_0_stmt_18876;lo_module_0_stmt_18877;lo_module_0_stmt_18878;lo_module_0_stmt_18879;lo_module_0_stmt_18880;lo_module_0_stmt_18881;lo_module_0_stmt_18882;lo_module_0_stmt_18883;lo_module_0_stmt_18884;lo_module_0_stmt_18885;lo_module_0_stmt_18886;lo_module_0_stmt_18887;lo_module_0_stmt_18888;lo_module_0_stmt_18889;lo_module_0_stmt_18890;lo_module_0_stmt_19686;lo_module_0_stmt_19695;lo_module_0_stmt_19700;lo_module_0_stmt_19702;lo_module_0_stmt_19707].
Lemma slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)positions=statements.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:all(fun n=>n<size lo_module_0_stmts)positions=true.
Proof. vm_compute;reflexivity. Qed.
Lemma filtered:all x0_pending_filter statements=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids.
Lemma pending st:List.In st statements->List.In st(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=>Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - rewrite -slice in Member. apply(selected_nth_member (@Sskip VarOrder.T)lo_module_0_stmts positions);last exact Member.
   move=>n In. exact(firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds In).
 - exact(firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filtered Member).
Qed.
End DUTMipCSRBindings.
