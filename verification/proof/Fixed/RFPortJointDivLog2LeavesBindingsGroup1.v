From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.

From NutFixed Require Import UpdatedStatic FixedNutCoreModel.
Module RFPortJointDivLog2LeavesBindingsGroup1.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18766;lo_module_0_stmt_18767;lo_module_0_stmt_18768;lo_module_0_stmt_18769;lo_module_0_stmt_18770;lo_module_0_stmt_18771;lo_module_0_stmt_18772;lo_module_0_stmt_18773;lo_module_0_stmt_18774;lo_module_0_stmt_18775;lo_module_0_stmt_18781;lo_module_0_stmt_18782;lo_module_0_stmt_18783;lo_module_0_stmt_18784;lo_module_0_stmt_18785;lo_module_0_stmt_18786;lo_module_0_stmt_18787;lo_module_0_stmt_18788;lo_module_0_stmt_18789;lo_module_0_stmt_18790;lo_module_0_stmt_18801;lo_module_0_stmt_18802;lo_module_0_stmt_18803;lo_module_0_stmt_18804;lo_module_0_stmt_18805;lo_module_0_stmt_18806;lo_module_0_stmt_18807;lo_module_0_stmt_18808;lo_module_0_stmt_18809;lo_module_0_stmt_18810;lo_module_0_stmt_18816;lo_module_0_stmt_18817;lo_module_0_stmt_18818;lo_module_0_stmt_18819;lo_module_0_stmt_18820;lo_module_0_stmt_18821;lo_module_0_stmt_18822;lo_module_0_stmt_18823;lo_module_0_stmt_18824;lo_module_0_stmt_18825].
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18766;lo_module_0_stmt_18767;lo_module_0_stmt_18768;lo_module_0_stmt_18769;lo_module_0_stmt_18770;lo_module_0_stmt_18771;lo_module_0_stmt_18772;lo_module_0_stmt_18773;lo_module_0_stmt_18774;lo_module_0_stmt_18775;lo_module_0_stmt_18781;lo_module_0_stmt_18782;lo_module_0_stmt_18783;lo_module_0_stmt_18784;lo_module_0_stmt_18785;lo_module_0_stmt_18786;lo_module_0_stmt_18787;lo_module_0_stmt_18788;lo_module_0_stmt_18789;lo_module_0_stmt_18790;lo_module_0_stmt_18801;lo_module_0_stmt_18802;lo_module_0_stmt_18803;lo_module_0_stmt_18804;lo_module_0_stmt_18805;lo_module_0_stmt_18806;lo_module_0_stmt_18807;lo_module_0_stmt_18808;lo_module_0_stmt_18809;lo_module_0_stmt_18810;lo_module_0_stmt_18816;lo_module_0_stmt_18817;lo_module_0_stmt_18818;lo_module_0_stmt_18819;lo_module_0_stmt_18820;lo_module_0_stmt_18821;lo_module_0_stmt_18822;lo_module_0_stmt_18823;lo_module_0_stmt_18824;lo_module_0_stmt_18825].
Definition positions:seq nat:=[::18766;18767;18768;18769;18770;18771;18772;18773;18774;18775;18781;18782;18783;18784;18785;18786;18787;18788;18789;18790;18801;18802;18803;18804;18805;18806;18807;18808;18809;18810;18816;18817;18818;18819;18820;18821;18822;18823;18824;18825].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions=statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun i=>i<size lo_module_0_stmts) positions=true.
Proof. vm_compute. reflexivity. Qed.
Lemma filter_certificate : all (fun st=>match st with Snode _ _=>true|_=>false end) statements=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Source:=Member. rewrite <-slice in Source.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + move=> i Index. exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - have Y:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ filter_certificate Member. by destruct st;try discriminate.
Qed.
Print Assumptions pending.
End RFPortJointDivLog2LeavesBindingsGroup1.
