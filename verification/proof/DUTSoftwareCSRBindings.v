From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalExecutionFacts.
From NutProof Require Import NutCoreModel NutCoreStatic OriginalX0Assertion LoRFRegisterFacts TLBRegisterProjection DUTAdd64Membership.
Module DUTSoftwareCSRBindings.



Inductive kind:=Satp|SScratch|MIE|STVec|SCounterEn|MIDeleg|MEDeleg|MCounterEn|MTVec|MScratch.
Definition width(_:kind):nat:=64.
Definition reg(k:kind):VarOrder.T:=match k with
|Satp=>41867%num
|SScratch=>41869%num
|MIE=>41887%num
|STVec=>41875%num
|SCounterEn=>41879%num
|MIDeleg=>41891%num
|MEDeleg=>41893%num
|MCounterEn=>41895%num
|MTVec=>41897%num
|MScratch=>41899%num end.
Definition update(k:kind):VarOrder.T:=match k with
|Satp=>41971%num
|SScratch=>41967%num
|MIE=>41989%num
|STVec=>41972%num
|SCounterEn=>41966%num
|MIDeleg=>41982%num
|MEDeleg=>41983%num
|MCounterEn=>41993%num
|MTVec=>41994%num
|MScratch=>41981%num end.
Definition guard(k:kind):VarOrder.T:=match k with
|Satp=>44020%num
|SScratch=>43999%num
|MIE=>43932%num
|STVec=>43986%num
|SCounterEn=>43813%num
|MIDeleg=>43855%num
|MEDeleg=>43993%num
|MCounterEn=>43965%num
|MTVec=>43939%num
|MScratch=>43834%num end.
Definition data(k:kind):VarOrder.T:=match k with
|Satp=>44019%num
|SScratch=>43998%num
|MIE=>43931%num
|STVec=>43985%num
|SCounterEn=>43812%num
|MIDeleg=>43854%num
|MEDeleg=>43992%num
|MCounterEn=>43964%num
|MTVec=>43938%num
|MScratch=>43833%num end.
Definition fallback(k:kind):VarOrder.T:=match k with
|Satp=>41867%num
|SScratch=>41869%num
|MIE=>43930%num
|STVec=>41875%num
|SCounterEn=>41879%num
|MIDeleg=>41891%num
|MEDeleg=>41893%num
|MCounterEn=>41895%num
|MTVec=>41897%num
|MScratch=>41899%num end.
Definition target k delay:=if delay then N.succ(reg k)else reg k.
Definition decl_index(k:kind)(delay:bool):nat:=match k,delay with
|Satp,false=>18999
|Satp,true=>20905
|SScratch,false=>19003
|SScratch,true=>20904
|MIE,false=>18867
|MIE,true=>20895
|STVec,false=>18998
|STVec,true=>20901
|SCounterEn,false=>19004
|SCounterEn,true=>20899
|MIDeleg,false=>18987
|MIDeleg,true=>20893
|MEDeleg,false=>18986
|MEDeleg,true=>20892
|MCounterEn,false=>18863
|MCounterEn,true=>20891
|MTVec,false=>18862
|MTVec,true=>20890
|MScratch,false=>18988
|MScratch,true=>20889 end.
Definition drive_index(k:kind)(delay:bool):nat:=match k,delay with
|Satp,false=>21474
|Satp,true=>21532
|SScratch,false=>21478
|SScratch,true=>21531
|MIE,false=>21454
|MIE,true=>21522
|STVec,false=>21473
|STVec,true=>21528
|SCounterEn,false=>21479
|SCounterEn,true=>21526
|MIDeleg,false=>21463
|MIDeleg,true=>21520
|MEDeleg,false=>21462
|MEDeleg,true=>21519
|MCounterEn,false=>21450
|MCounterEn,true=>21518
|MTVec,false=>21449
|MTVec,true=>21517
|MScratch,false=>21464
|MScratch,true=>21516 end.
Definition reset_width k:=match k with MIE=>64|_=>1 end.
Definition driver k delay:fexpr VarOrder.T:=if delay then @Eref VarOrder.T(reg k)else
 @Emux VarOrder.T(@Eref VarOrder.T 41544%num)(@Econst VarOrder.T(Fuint(reset_width k))(zeros(reset_width k)))(@Eref VarOrder.T(update k)).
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
Definition positions:seq nat:=[::19332;19337;19353;19358;19446;19451;19367;19372;19588;19593;19546;19551;19360;19365;19388;19393;19439;19444;19567;19572;19395;19400].
Definition statements:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_19332;lo_module_0_stmt_19337;lo_module_0_stmt_19353;lo_module_0_stmt_19358;lo_module_0_stmt_19446;lo_module_0_stmt_19451;lo_module_0_stmt_19367;lo_module_0_stmt_19372;lo_module_0_stmt_19588;lo_module_0_stmt_19593;lo_module_0_stmt_19546;lo_module_0_stmt_19551;lo_module_0_stmt_19360;lo_module_0_stmt_19365;lo_module_0_stmt_19388;lo_module_0_stmt_19393;lo_module_0_stmt_19439;lo_module_0_stmt_19444;lo_module_0_stmt_19567;lo_module_0_stmt_19572;lo_module_0_stmt_19395;lo_module_0_stmt_19400].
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
End DUTSoftwareCSRBindings.
