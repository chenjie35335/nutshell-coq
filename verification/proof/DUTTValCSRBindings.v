From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic OriginalX0Assertion LoRFRegisterFacts TLBRegisterProjection DUTAdd64Membership.
Module DUTTValCSRBindings.



Inductive kind:=STVal|MTVal.
Definition reg k:VarOrder.T:=match k with STVal=>41871%num|MTVal=>41881%num end.
Definition update k:VarOrder.T:=match k with STVal=>41968%num|MTVal=>41991%num end.
Definition target k delay:=if delay then N.succ(reg k)else reg k.
Definition reset_width(k:kind):nat:=1.
Definition decl_index k delay:nat:=match k,delay with
|STVal,false=>19002
|STVal,true=>20903
|MTVal,false=>18865
|MTVal,true=>20898
end.
Definition drive_index k delay:nat:=match k,delay with
|STVal,false=>21477
|STVal,true=>21530
|MTVal,false=>21452
|MTVal,true=>21525
end.
Definition driver k delay:fexpr VarOrder.T:=if delay then @Eref VarOrder.T(reg k)else @Emux VarOrder.T(@Eref VarOrder.T 41544%num)(@Econst VarOrder.T(Fuint 1)[::false])(@Eref VarOrder.T(update k)).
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
Definition positions:seq nat:=[::19467;19472;19581;19586;19807;19808;19834;20838;20841].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_19467;lo_module_0_stmt_19472;lo_module_0_stmt_19581;lo_module_0_stmt_19586;lo_module_0_stmt_19807;lo_module_0_stmt_19808;lo_module_0_stmt_19834;lo_module_0_stmt_20838;lo_module_0_stmt_20841].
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
End DUTTValCSRBindings.
