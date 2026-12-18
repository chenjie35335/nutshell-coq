(* Ported from NutProof.CSRExceptionVectorBindings. Check statement positions and signal IDs against FixedNutCoreModel. *)
From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From firrtl Require Import LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.

From NutFixed Require Import UpdatedStatic.
Module CSRExceptionVectorBindings.
Definition x0_pending_filter st := match st with
 | Sskip | Swire _ _ | Sreg _ => false
 | Sfcnct v _ | Sinvalid v => ~~ (v \in NSC.reg_ids lo_module_0_stmts)
 | _ => true end.
Definition nodes:seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_20786;lo_module_0_stmt_20787;lo_module_0_stmt_20783;lo_module_0_stmt_20784;lo_module_0_stmt_20788;lo_module_0_stmt_20778;lo_module_0_stmt_20779;lo_module_0_stmt_20780;lo_module_0_stmt_20775;lo_module_0_stmt_20776;lo_module_0_stmt_20777;lo_module_0_stmt_20781;lo_module_0_stmt_20789;lo_module_0_stmt_20770;lo_module_0_stmt_20771;lo_module_0_stmt_20772;lo_module_0_stmt_20767;lo_module_0_stmt_20768;lo_module_0_stmt_20769;lo_module_0_stmt_20773;lo_module_0_stmt_20763;lo_module_0_stmt_20764;lo_module_0_stmt_20765;lo_module_0_stmt_20760;lo_module_0_stmt_20761;lo_module_0_stmt_20762;lo_module_0_stmt_20766;lo_module_0_stmt_20774;lo_module_0_stmt_20790;lo_module_0_stmt_20802;lo_module_0_stmt_20801;lo_module_0_stmt_20803;lo_module_0_stmt_20799;lo_module_0_stmt_20798;lo_module_0_stmt_20800;lo_module_0_stmt_20804;lo_module_0_stmt_20795;lo_module_0_stmt_20794;lo_module_0_stmt_20796;lo_module_0_stmt_20792;lo_module_0_stmt_20791;lo_module_0_stmt_20793;lo_module_0_stmt_20797;lo_module_0_stmt_20805;lo_module_0_stmt_20806].
Definition statements:seq LoCircuit.LoCircuit.stmt := nodes++[::lo_module_0_stmt_18226;lo_module_0_stmt_18225].
Definition positions:seq nat := [::20786;20787;20783;20784;20788;20778;20779;20780;20775;20776;20777;20781;20789;20770;20771;20772;20767;20768;20769;20773;20763;20764;20765;20760;20761;20762;20766;20774;20790;20802;20801;20803;20799;20798;20800;20804;20795;20794;20796;20792;20791;20793;20797;20805;20806;18226;18225].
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
