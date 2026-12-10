From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module MDUDividerLog2LeavesBindingsGroup1.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18313;lo_module_0_stmt_18314;lo_module_0_stmt_18315;lo_module_0_stmt_18316;lo_module_0_stmt_18317;lo_module_0_stmt_18318;lo_module_0_stmt_18319;lo_module_0_stmt_18320;lo_module_0_stmt_18321;lo_module_0_stmt_18322;lo_module_0_stmt_18328;lo_module_0_stmt_18329;lo_module_0_stmt_18330;lo_module_0_stmt_18331;lo_module_0_stmt_18332;lo_module_0_stmt_18333;lo_module_0_stmt_18334;lo_module_0_stmt_18335;lo_module_0_stmt_18336;lo_module_0_stmt_18337;lo_module_0_stmt_18348;lo_module_0_stmt_18349;lo_module_0_stmt_18350;lo_module_0_stmt_18351;lo_module_0_stmt_18352;lo_module_0_stmt_18353;lo_module_0_stmt_18354;lo_module_0_stmt_18355;lo_module_0_stmt_18356;lo_module_0_stmt_18357;lo_module_0_stmt_18363;lo_module_0_stmt_18364;lo_module_0_stmt_18365;lo_module_0_stmt_18366;lo_module_0_stmt_18367;lo_module_0_stmt_18368;lo_module_0_stmt_18369;lo_module_0_stmt_18370;lo_module_0_stmt_18371;lo_module_0_stmt_18372].
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18313;lo_module_0_stmt_18314;lo_module_0_stmt_18315;lo_module_0_stmt_18316;lo_module_0_stmt_18317;lo_module_0_stmt_18318;lo_module_0_stmt_18319;lo_module_0_stmt_18320;lo_module_0_stmt_18321;lo_module_0_stmt_18322;lo_module_0_stmt_18328;lo_module_0_stmt_18329;lo_module_0_stmt_18330;lo_module_0_stmt_18331;lo_module_0_stmt_18332;lo_module_0_stmt_18333;lo_module_0_stmt_18334;lo_module_0_stmt_18335;lo_module_0_stmt_18336;lo_module_0_stmt_18337;lo_module_0_stmt_18348;lo_module_0_stmt_18349;lo_module_0_stmt_18350;lo_module_0_stmt_18351;lo_module_0_stmt_18352;lo_module_0_stmt_18353;lo_module_0_stmt_18354;lo_module_0_stmt_18355;lo_module_0_stmt_18356;lo_module_0_stmt_18357;lo_module_0_stmt_18363;lo_module_0_stmt_18364;lo_module_0_stmt_18365;lo_module_0_stmt_18366;lo_module_0_stmt_18367;lo_module_0_stmt_18368;lo_module_0_stmt_18369;lo_module_0_stmt_18370;lo_module_0_stmt_18371;lo_module_0_stmt_18372].
Definition positions:seq nat:=[::18313;18314;18315;18316;18317;18318;18319;18320;18321;18322;18328;18329;18330;18331;18332;18333;18334;18335;18336;18337;18348;18349;18350;18351;18352;18353;18354;18355;18356;18357;18363;18364;18365;18366;18367;18368;18369;18370;18371;18372].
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
End MDUDividerLog2LeavesBindingsGroup1.
