From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel MisaPrivilegeNext.
Module MisaPrivilegeNextRegister.
Module P := MisaPrivilegeNext.MisaPrivilegeNext.
(* Includes the actual reset value construction and register driver. *)
Definition tail_cone : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_54102;lo_module_0_stmt_54103;lo_module_0_stmt_54104;lo_module_0_stmt_54105;lo_module_0_stmt_54106;lo_module_0_stmt_54107;lo_module_0_stmt_54108;lo_module_0_stmt_54109;lo_module_0_stmt_54110;lo_module_0_stmt_54111;lo_module_0_stmt_54112;lo_module_0_stmt_54113;lo_module_0_stmt_54114;lo_module_0_stmt_54115;lo_module_0_stmt_54247;lo_module_0_stmt_54248;lo_module_0_stmt_54562].
Definition result := List.fold_left P.formal_step tail_cone P.formal_result.
Lemma register_driver_writes_while_trapping :
 match result with
 | None => False
 | Some (store,te) =>
   Store.acc (8902%num) store = [::false] /\
   Store.acc (9920%num) store = [::true] /\
   Store.acc (9697%num) store = from_Z 64 1
 end.
Proof. vm_compute. repeat split; reflexivity. Qed.
Print Assumptions register_driver_writes_while_trapping.
Definition known_before_tail :=
 List.fold_left (fun known st => match st with
 | Snode id _ | Sfcnct id _ => id :: known | _ => known end) P.cone
 (map (fun entry => let '(id,w,v) := entry in N.of_nat id) P.initial_values).
Lemma tail_all_references_ready : P.ready_cone known_before_tail tail_cone = true.
Proof. vm_compute. reflexivity. Qed.
End MisaPrivilegeNextRegister.
