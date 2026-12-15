From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
Module MisaInitialConstants.

(* This closed node-cone calculation is not a full-run invariant. *)
Definition dut_cone : seq (fstmt VarOrder.T) := [:: lo_module_0_stmt_18941; lo_module_0_stmt_18942; lo_module_0_stmt_18943; lo_module_0_stmt_18944; lo_module_0_stmt_18945; lo_module_0_stmt_18946; lo_module_0_stmt_18947; lo_module_0_stmt_18948; lo_module_0_stmt_18949; lo_module_0_stmt_18950; lo_module_0_stmt_18951; lo_module_0_stmt_18952; lo_module_0_stmt_18953; lo_module_0_stmt_18954 ].
Definition reference_cone : seq (fstmt VarOrder.T) := [:: lo_module_0_stmt_54102; lo_module_0_stmt_54103; lo_module_0_stmt_54104; lo_module_0_stmt_54105; lo_module_0_stmt_54106; lo_module_0_stmt_54107; lo_module_0_stmt_54108; lo_module_0_stmt_54109; lo_module_0_stmt_54110; lo_module_0_stmt_54111; lo_module_0_stmt_54112; lo_module_0_stmt_54113; lo_module_0_stmt_54114; lo_module_0_stmt_54115 ].
Lemma dut_cone_actual : map (fun i => nth (@Sskip VarOrder.T) lo_module_0_stmts i)
 (iota 18941 14) = dut_cone.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_cone_actual : map (fun i => nth (@Sskip VarOrder.T) lo_module_0_stmts i)
 (iota 54102 14) = reference_cone.
Proof. vm_compute. reflexivity. Qed.
Definition node_step (acc : Store.t * TE.t fgtyp) (st : fstmt VarOrder.T) :=
 match st with
 | Snode id body =>
   let typ := LoFirrtl.type_of_fexpr body acc.2 in
   (Store.upd id (firrtl.LoCircuit.LoCircuit.fit typ (firrtl.LoCircuit.LoCircuit.value body acc.1 acc.2)) acc.1, TE.add id typ acc.2)
 | _ => acc
 end.
Definition cone_result ss := List.fold_left node_step ss (Store.empty, TE.empty fgtyp).
Definition dut_result := cone_result dut_cone.
Definition reference_result := cone_result reference_cone.
Lemma initial_values_equal : Store.acc (41986%num) dut_result.1 =
 Store.acc (10149%num) reference_result.1.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_types_equal : TE.vtyp (41986%num) dut_result.2 = Fuint 64 /\ TE.vtyp (10149%num) reference_result.2 = Fuint 64.
Proof. vm_compute. split; reflexivity. Qed.
Fixpoint closed_nodes (known : seq VarOrder.T) (ss : seq (fstmt VarOrder.T)) : bool :=
 match ss with
 | [::] => true
 | Snode id body :: rest => firrtl.LoCircuit.LoCircuit.ready body known && closed_nodes (id :: known) rest
 | _ => false
 end.
Lemma dut_cone_closed : closed_nodes [::] dut_cone = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_cone_closed : closed_nodes [::] reference_cone = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions initial_values_equal.
End MisaInitialConstants.
