From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.

From NutFixed Require Import UpdatedStatic FixedNutCoreModel.
Module RFPortJointDivLog2LeavesBindingsGroup0.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18691;lo_module_0_stmt_18692;lo_module_0_stmt_18693;lo_module_0_stmt_18694;lo_module_0_stmt_18695;lo_module_0_stmt_18696;lo_module_0_stmt_18697;lo_module_0_stmt_18698;lo_module_0_stmt_18699;lo_module_0_stmt_18700;lo_module_0_stmt_18706;lo_module_0_stmt_18707;lo_module_0_stmt_18708;lo_module_0_stmt_18709;lo_module_0_stmt_18710;lo_module_0_stmt_18711;lo_module_0_stmt_18712;lo_module_0_stmt_18713;lo_module_0_stmt_18714;lo_module_0_stmt_18715;lo_module_0_stmt_18726;lo_module_0_stmt_18727;lo_module_0_stmt_18728;lo_module_0_stmt_18729;lo_module_0_stmt_18730;lo_module_0_stmt_18731;lo_module_0_stmt_18732;lo_module_0_stmt_18733;lo_module_0_stmt_18734;lo_module_0_stmt_18735;lo_module_0_stmt_18741;lo_module_0_stmt_18742;lo_module_0_stmt_18743;lo_module_0_stmt_18744;lo_module_0_stmt_18745;lo_module_0_stmt_18746;lo_module_0_stmt_18747;lo_module_0_stmt_18748;lo_module_0_stmt_18749;lo_module_0_stmt_18750].
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18691;lo_module_0_stmt_18692;lo_module_0_stmt_18693;lo_module_0_stmt_18694;lo_module_0_stmt_18695;lo_module_0_stmt_18696;lo_module_0_stmt_18697;lo_module_0_stmt_18698;lo_module_0_stmt_18699;lo_module_0_stmt_18700;lo_module_0_stmt_18706;lo_module_0_stmt_18707;lo_module_0_stmt_18708;lo_module_0_stmt_18709;lo_module_0_stmt_18710;lo_module_0_stmt_18711;lo_module_0_stmt_18712;lo_module_0_stmt_18713;lo_module_0_stmt_18714;lo_module_0_stmt_18715;lo_module_0_stmt_18726;lo_module_0_stmt_18727;lo_module_0_stmt_18728;lo_module_0_stmt_18729;lo_module_0_stmt_18730;lo_module_0_stmt_18731;lo_module_0_stmt_18732;lo_module_0_stmt_18733;lo_module_0_stmt_18734;lo_module_0_stmt_18735;lo_module_0_stmt_18741;lo_module_0_stmt_18742;lo_module_0_stmt_18743;lo_module_0_stmt_18744;lo_module_0_stmt_18745;lo_module_0_stmt_18746;lo_module_0_stmt_18747;lo_module_0_stmt_18748;lo_module_0_stmt_18749;lo_module_0_stmt_18750].
Definition positions:seq nat:=[::18691;18692;18693;18694;18695;18696;18697;18698;18699;18700;18706;18707;18708;18709;18710;18711;18712;18713;18714;18715;18726;18727;18728;18729;18730;18731;18732;18733;18734;18735;18741;18742;18743;18744;18745;18746;18747;18748;18749;18750].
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
End RFPortJointDivLog2LeavesBindingsGroup0.
