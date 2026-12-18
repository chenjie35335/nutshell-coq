(* Ported from NutProof.CSRExceptionVectorBindings. Check statement positions and signal IDs against UpdatedNutCoreModel. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From firrtl Require Import LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import UpdatedStatic.
Module CSRExceptionVectorBindings.
Definition x0_pending_filter st := match st with
 | Sskip | Swire _ _ | Sreg _ => false
 | Sfcnct v _ | Sinvalid v => ~~ (v \in NSC.reg_ids lo_module_0_stmts)
 | _ => true end.
Definition nodes:seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_20780;lo_module_0_stmt_20781;lo_module_0_stmt_20777;lo_module_0_stmt_20778;lo_module_0_stmt_20782;lo_module_0_stmt_20772;lo_module_0_stmt_20773;lo_module_0_stmt_20774;lo_module_0_stmt_20769;lo_module_0_stmt_20770;lo_module_0_stmt_20771;lo_module_0_stmt_20775;lo_module_0_stmt_20783;lo_module_0_stmt_20764;lo_module_0_stmt_20765;lo_module_0_stmt_20766;lo_module_0_stmt_20761;lo_module_0_stmt_20762;lo_module_0_stmt_20763;lo_module_0_stmt_20767;lo_module_0_stmt_20757;lo_module_0_stmt_20758;lo_module_0_stmt_20759;lo_module_0_stmt_20754;lo_module_0_stmt_20755;lo_module_0_stmt_20756;lo_module_0_stmt_20760;lo_module_0_stmt_20768;lo_module_0_stmt_20784;lo_module_0_stmt_20796;lo_module_0_stmt_20795;lo_module_0_stmt_20797;lo_module_0_stmt_20793;lo_module_0_stmt_20792;lo_module_0_stmt_20794;lo_module_0_stmt_20798;lo_module_0_stmt_20789;lo_module_0_stmt_20788;lo_module_0_stmt_20790;lo_module_0_stmt_20786;lo_module_0_stmt_20785;lo_module_0_stmt_20787;lo_module_0_stmt_20791;lo_module_0_stmt_20799;lo_module_0_stmt_20800].
Definition statements:seq LoCircuit.LoCircuit.stmt := nodes++[::lo_module_0_stmt_18220;lo_module_0_stmt_18219].
Definition positions:seq nat := [::20780;20781;20777;20778;20782;20772;20773;20774;20769;20770;20771;20775;20783;20764;20765;20766;20761;20762;20763;20767;20757;20758;20759;20754;20755;20756;20760;20768;20784;20796;20795;20797;20793;20792;20794;20798;20789;20788;20790;20786;20785;20787;20791;20799;20800;18220;18219].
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
Lemma node_pending st : List.In st nodes -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>Member. apply pending. apply List.in_or_app;left;exact Member. Qed.
Lemma node_tags : all(fun st=>match st with Snode _ _=>true|_=>false end)nodes=true.
Proof. reflexivity. Qed.
Print Assumptions pending.
End CSRExceptionVectorBindings.
