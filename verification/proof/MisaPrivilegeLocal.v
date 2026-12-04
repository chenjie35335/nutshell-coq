From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel MisaInitialConstants.
Module MisaPrivilegeLocal.
Module I := MisaInitialConstants.MisaInitialConstants.
(* A local boundary valuation, NOT a reachable full-run state. Reference
   CSR-address presence is supplied at17309; instruction decoder is outside
   this slice. Both privilege values are U, address is misa, immediate is1. *)
Definition seed : seq (nat * nat * nat) := [::(43683,12,769);(41960,2,0);(41539,3,5);(41541,64,1);(43314,1,1);(43902,64,1);(41911,64,8);(15513,12,769);(14667,2,0);(21679,5,1);(14662,64,8);(17180,64,8);(17309,1,1)].
Definition seed_step (acc : Store.t * TE.t fgtyp) (entry : nat * nat * nat) :=
 let '(id,width,value) := entry in
 (Store.upd (N.of_nat id) (from_nat width value) acc.1,
  TE.add (N.of_nat id) (Fuint width) acc.2).
Definition boundary := List.fold_left seed_step seed (Store.empty, TE.empty fgtyp).
Definition dut_positions := [::19316;19317;19318;19319;19320;19321;19322;19323;19324;19325;19326;19327;19328;19329;19330;19473;19474;19479].
Definition dut_cone : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_19316;lo_module_0_stmt_19317;lo_module_0_stmt_19318;lo_module_0_stmt_19319;lo_module_0_stmt_19320;lo_module_0_stmt_19321;lo_module_0_stmt_19322;lo_module_0_stmt_19323;lo_module_0_stmt_19324;lo_module_0_stmt_19325;lo_module_0_stmt_19326;lo_module_0_stmt_19327;lo_module_0_stmt_19328;lo_module_0_stmt_19329;lo_module_0_stmt_19330;lo_module_0_stmt_19473;lo_module_0_stmt_19474;lo_module_0_stmt_19479].
Lemma dut_actual : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) dut_positions = dut_cone.
Proof. vm_compute. reflexivity. Qed.
Definition dut_result := List.fold_left I.node_step dut_cone boundary.
Definition reference_positions := [::29370;29371;29372;29373;29374;29443;29444;29445;44729;48694;48696;48697;48698;48699;48700;48701;48702;49148;49205].
Definition reference_cone : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_29370;lo_module_0_stmt_29371;lo_module_0_stmt_29372;lo_module_0_stmt_29373;lo_module_0_stmt_29374;lo_module_0_stmt_29443;lo_module_0_stmt_29444;lo_module_0_stmt_29445;lo_module_0_stmt_44729;lo_module_0_stmt_48694;lo_module_0_stmt_48696;lo_module_0_stmt_48697;lo_module_0_stmt_48698;lo_module_0_stmt_48699;lo_module_0_stmt_48700;lo_module_0_stmt_48701;lo_module_0_stmt_48702;lo_module_0_stmt_49148;lo_module_0_stmt_49205].
Lemma reference_actual : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) reference_positions = reference_cone.
Proof. vm_compute. reflexivity. Qed.
Definition reference_result := List.fold_left I.node_step reference_cone boundary.
Lemma both_detect_illegal_mode :
 Store.acc (44028%num) dut_result.1 = [::true] /\ Store.acc (35574%num) reference_result.1 = [::true].
Proof. vm_compute. split; reflexivity. Qed.
Lemma write_permission_differs :
 Store.acc (43903%num) dut_result.1 = [::false] /\ Store.acc (17251%num) reference_result.1 = [::true].
Proof. vm_compute. split; reflexivity. Qed.
Lemma local_update_differs :
 Store.acc (41985%num) dut_result.1 = from_nat 64 8 /\ Store.acc (17181%num) reference_result.1 = from_nat 64 1.
Proof. vm_compute. split; reflexivity. Qed.
Print Assumptions local_update_differs.
End MisaPrivilegeLocal.
