From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.

From NutFixed Require Import UpdatedStatic FixedNutCoreModel.
Module RFPortJointDivLog2LeavesBindingsGroup2.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18850;lo_module_0_stmt_18851;lo_module_0_stmt_18852;lo_module_0_stmt_18853;lo_module_0_stmt_18854;lo_module_0_stmt_18855;lo_module_0_stmt_18856;lo_module_0_stmt_18857;lo_module_0_stmt_18858;lo_module_0_stmt_18859;lo_module_0_stmt_18865;lo_module_0_stmt_18866;lo_module_0_stmt_18867;lo_module_0_stmt_18868;lo_module_0_stmt_18869;lo_module_0_stmt_18870;lo_module_0_stmt_18871;lo_module_0_stmt_18872;lo_module_0_stmt_18873;lo_module_0_stmt_18874;lo_module_0_stmt_18885;lo_module_0_stmt_18886;lo_module_0_stmt_18887;lo_module_0_stmt_18888;lo_module_0_stmt_18889;lo_module_0_stmt_18890;lo_module_0_stmt_18891;lo_module_0_stmt_18892;lo_module_0_stmt_18893;lo_module_0_stmt_18894;lo_module_0_stmt_18900;lo_module_0_stmt_18901;lo_module_0_stmt_18902;lo_module_0_stmt_18903;lo_module_0_stmt_18904;lo_module_0_stmt_18905;lo_module_0_stmt_18906;lo_module_0_stmt_18907;lo_module_0_stmt_18908;lo_module_0_stmt_18909].
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18850;lo_module_0_stmt_18851;lo_module_0_stmt_18852;lo_module_0_stmt_18853;lo_module_0_stmt_18854;lo_module_0_stmt_18855;lo_module_0_stmt_18856;lo_module_0_stmt_18857;lo_module_0_stmt_18858;lo_module_0_stmt_18859;lo_module_0_stmt_18865;lo_module_0_stmt_18866;lo_module_0_stmt_18867;lo_module_0_stmt_18868;lo_module_0_stmt_18869;lo_module_0_stmt_18870;lo_module_0_stmt_18871;lo_module_0_stmt_18872;lo_module_0_stmt_18873;lo_module_0_stmt_18874;lo_module_0_stmt_18885;lo_module_0_stmt_18886;lo_module_0_stmt_18887;lo_module_0_stmt_18888;lo_module_0_stmt_18889;lo_module_0_stmt_18890;lo_module_0_stmt_18891;lo_module_0_stmt_18892;lo_module_0_stmt_18893;lo_module_0_stmt_18894;lo_module_0_stmt_18900;lo_module_0_stmt_18901;lo_module_0_stmt_18902;lo_module_0_stmt_18903;lo_module_0_stmt_18904;lo_module_0_stmt_18905;lo_module_0_stmt_18906;lo_module_0_stmt_18907;lo_module_0_stmt_18908;lo_module_0_stmt_18909].
Definition positions:seq nat:=[::18850;18851;18852;18853;18854;18855;18856;18857;18858;18859;18865;18866;18867;18868;18869;18870;18871;18872;18873;18874;18885;18886;18887;18888;18889;18890;18891;18892;18893;18894;18900;18901;18902;18903;18904;18905;18906;18907;18908;18909].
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
End RFPortJointDivLog2LeavesBindingsGroup2.
