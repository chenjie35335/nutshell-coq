From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module MDUDividerLog2LeavesBindingsGroup3.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18472;lo_module_0_stmt_18473;lo_module_0_stmt_18474;lo_module_0_stmt_18475;lo_module_0_stmt_18476;lo_module_0_stmt_18477;lo_module_0_stmt_18478;lo_module_0_stmt_18479;lo_module_0_stmt_18480;lo_module_0_stmt_18481;lo_module_0_stmt_18487;lo_module_0_stmt_18488;lo_module_0_stmt_18489;lo_module_0_stmt_18490;lo_module_0_stmt_18491;lo_module_0_stmt_18492;lo_module_0_stmt_18493;lo_module_0_stmt_18494;lo_module_0_stmt_18495;lo_module_0_stmt_18496;lo_module_0_stmt_18507;lo_module_0_stmt_18508;lo_module_0_stmt_18509;lo_module_0_stmt_18510;lo_module_0_stmt_18511;lo_module_0_stmt_18512;lo_module_0_stmt_18513;lo_module_0_stmt_18514;lo_module_0_stmt_18515;lo_module_0_stmt_18516;lo_module_0_stmt_18522;lo_module_0_stmt_18523;lo_module_0_stmt_18524;lo_module_0_stmt_18525;lo_module_0_stmt_18526;lo_module_0_stmt_18527;lo_module_0_stmt_18528;lo_module_0_stmt_18529;lo_module_0_stmt_18530;lo_module_0_stmt_18531].
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18472;lo_module_0_stmt_18473;lo_module_0_stmt_18474;lo_module_0_stmt_18475;lo_module_0_stmt_18476;lo_module_0_stmt_18477;lo_module_0_stmt_18478;lo_module_0_stmt_18479;lo_module_0_stmt_18480;lo_module_0_stmt_18481;lo_module_0_stmt_18487;lo_module_0_stmt_18488;lo_module_0_stmt_18489;lo_module_0_stmt_18490;lo_module_0_stmt_18491;lo_module_0_stmt_18492;lo_module_0_stmt_18493;lo_module_0_stmt_18494;lo_module_0_stmt_18495;lo_module_0_stmt_18496;lo_module_0_stmt_18507;lo_module_0_stmt_18508;lo_module_0_stmt_18509;lo_module_0_stmt_18510;lo_module_0_stmt_18511;lo_module_0_stmt_18512;lo_module_0_stmt_18513;lo_module_0_stmt_18514;lo_module_0_stmt_18515;lo_module_0_stmt_18516;lo_module_0_stmt_18522;lo_module_0_stmt_18523;lo_module_0_stmt_18524;lo_module_0_stmt_18525;lo_module_0_stmt_18526;lo_module_0_stmt_18527;lo_module_0_stmt_18528;lo_module_0_stmt_18529;lo_module_0_stmt_18530;lo_module_0_stmt_18531].
Definition positions:seq nat:=[::18472;18473;18474;18475;18476;18477;18478;18479;18480;18481;18487;18488;18489;18490;18491;18492;18493;18494;18495;18496;18507;18508;18509;18510;18511;18512;18513;18514;18515;18516;18522;18523;18524;18525;18526;18527;18528;18529;18530;18531].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Print Assumptions pending.
End MDUDividerLog2LeavesBindingsGroup3.
