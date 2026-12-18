From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.

From NutFixed Require Import UpdatedStatic FixedNutCoreModel.
Module RFPortJointDivLog2LeavesBindingsGroup3.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18925;lo_module_0_stmt_18926;lo_module_0_stmt_18927;lo_module_0_stmt_18928;lo_module_0_stmt_18929;lo_module_0_stmt_18930;lo_module_0_stmt_18931;lo_module_0_stmt_18932;lo_module_0_stmt_18933;lo_module_0_stmt_18934;lo_module_0_stmt_18940;lo_module_0_stmt_18941;lo_module_0_stmt_18942;lo_module_0_stmt_18943;lo_module_0_stmt_18944;lo_module_0_stmt_18945;lo_module_0_stmt_18946;lo_module_0_stmt_18947;lo_module_0_stmt_18948;lo_module_0_stmt_18949;lo_module_0_stmt_18960;lo_module_0_stmt_18961;lo_module_0_stmt_18962;lo_module_0_stmt_18963;lo_module_0_stmt_18964;lo_module_0_stmt_18965;lo_module_0_stmt_18966;lo_module_0_stmt_18967;lo_module_0_stmt_18968;lo_module_0_stmt_18969;lo_module_0_stmt_18975;lo_module_0_stmt_18976;lo_module_0_stmt_18977;lo_module_0_stmt_18978;lo_module_0_stmt_18979;lo_module_0_stmt_18980;lo_module_0_stmt_18981;lo_module_0_stmt_18982;lo_module_0_stmt_18983;lo_module_0_stmt_18984].
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18925;lo_module_0_stmt_18926;lo_module_0_stmt_18927;lo_module_0_stmt_18928;lo_module_0_stmt_18929;lo_module_0_stmt_18930;lo_module_0_stmt_18931;lo_module_0_stmt_18932;lo_module_0_stmt_18933;lo_module_0_stmt_18934;lo_module_0_stmt_18940;lo_module_0_stmt_18941;lo_module_0_stmt_18942;lo_module_0_stmt_18943;lo_module_0_stmt_18944;lo_module_0_stmt_18945;lo_module_0_stmt_18946;lo_module_0_stmt_18947;lo_module_0_stmt_18948;lo_module_0_stmt_18949;lo_module_0_stmt_18960;lo_module_0_stmt_18961;lo_module_0_stmt_18962;lo_module_0_stmt_18963;lo_module_0_stmt_18964;lo_module_0_stmt_18965;lo_module_0_stmt_18966;lo_module_0_stmt_18967;lo_module_0_stmt_18968;lo_module_0_stmt_18969;lo_module_0_stmt_18975;lo_module_0_stmt_18976;lo_module_0_stmt_18977;lo_module_0_stmt_18978;lo_module_0_stmt_18979;lo_module_0_stmt_18980;lo_module_0_stmt_18981;lo_module_0_stmt_18982;lo_module_0_stmt_18983;lo_module_0_stmt_18984].
Definition positions:seq nat:=[::18925;18926;18927;18928;18929;18930;18931;18932;18933;18934;18940;18941;18942;18943;18944;18945;18946;18947;18948;18949;18960;18961;18962;18963;18964;18965;18966;18967;18968;18969;18975;18976;18977;18978;18979;18980;18981;18982;18983;18984].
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
End RFPortJointDivLog2LeavesBindingsGroup3.
