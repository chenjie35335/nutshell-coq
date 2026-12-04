From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel MisaInitialConstants.
Module MtvalTruncationCone.
Module C := LoCircuit.LoCircuit.
Module I := MisaInitialConstants.MisaInitialConstants.
(* A local generated-AST calculation, not a full-run counterexample. *)
Definition candidate_address : bits := from_Z 64 35184372088833.
Definition cone : seq (fstmt VarOrder.T) := [:: lo_module_0_stmt_19812;
 lo_module_0_stmt_19813; lo_module_0_stmt_19814; lo_module_0_stmt_19815;
 lo_module_0_stmt_19816; lo_module_0_stmt_19817].
Lemma actual_cone : map (fun i => nth (@Sskip VarOrder.T) lo_module_0_stmts i)
 (iota 19812 6) = cone.
Proof. vm_compute. reflexivity. Qed.
Lemma frontier_closed : I.closed_nodes [:: (41453%num)] cone = true.
Proof. vm_compute. reflexivity. Qed.
Definition seed := (Store.upd (41453%num) candidate_address Store.empty,
 TE.add (41453%num) (Fuint 64) (TE.empty fgtyp)).
Definition result := List.fold_left I.node_step cone seed.
Lemma candidate_width : size candidate_address = 64.
Proof. vm_compute. reflexivity. Qed.
Lemma generated_truncation_value : Store.acc (43597%num) result.1 = from_Z 64 1.
Proof. vm_compute. reflexivity. Qed.
Lemma generated_truncation_type : TE.vtyp (43597%num) result.2 = Fuint 64.
Proof. vm_compute. reflexivity. Qed.
Lemma generated_truncation_differs : Store.acc (43597%num) result.1 <> candidate_address.
Proof. rewrite generated_truncation_value. vm_compute. discriminate. Qed.
(* Additional local frontier choices select the misalignment update and
   suppress the later trap override/reset. They are not reachability facts. *)
Definition update_cone : seq (fstmt VarOrder.T) := [::
 lo_module_0_stmt_19834; lo_module_0_stmt_20746;
 lo_module_0_stmt_20769; lo_module_0_stmt_20841].
Lemma update_cone_actual : map (fun i => nth (@Sskip VarOrder.T) lo_module_0_stmts i)
 [::19834;20746;20769;20841] = update_cone.
Proof. vm_compute. reflexivity. Qed.
Definition update_seed :=
 (Store.upd (43598%num) [::true]
 (Store.upd (42680%num) [::false]
 (Store.upd (42784%num) [::false]
 (Store.upd (42807%num) [::false]
 (Store.upd (41544%num) [::false]
 (Store.upd (43596%num) (from_Z 64 0) result.1))))),
 TE.add (43598%num) (Fuint 1)
 (TE.add (42680%num) (Fuint 1)
 (TE.add (42784%num) (Fuint 1)
 (TE.add (42807%num) (Fuint 1)
 (TE.add (41544%num) (Fuint 1)
 (TE.add (43596%num) (Fuint 64) result.2)))))).
Definition update_result := List.fold_left I.node_step update_cone update_seed.
Definition mtval_driver := match lo_module_0_stmt_21452 with
 | Sfcnct _ body => body | _ => @Econst VarOrder.T (Fuint 1) [::false] end.
Lemma actual_mtval_driver : nth (@Sskip VarOrder.T) lo_module_0_stmts 21452 =
 @Sfcnct VarOrder.T (41881%num) mtval_driver.
Proof. vm_compute. reflexivity. Qed.
Lemma candidate_mtval_next_value :
 C.fit (Fuint 64) (C.value mtval_driver update_result.1 update_result.2) = from_Z 64 1.
Proof. vm_compute. reflexivity. Qed.
(* Observation is one register later: stmt21525 drives delay41882 from41881;
   stmt21364/21427/21873/56256/56695/55838/55927 connect it to checker8503.
   No lemma here claims these two register edges occur in a legal full run. *)
Print Assumptions candidate_mtval_next_value.
Print Assumptions generated_truncation_differs.
End MtvalTruncationCone.
