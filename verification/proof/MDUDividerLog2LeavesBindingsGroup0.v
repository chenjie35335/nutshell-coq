From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module MDUDividerLog2LeavesBindingsGroup0.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18238;lo_module_0_stmt_18239;lo_module_0_stmt_18240;lo_module_0_stmt_18241;lo_module_0_stmt_18242;lo_module_0_stmt_18243;lo_module_0_stmt_18244;lo_module_0_stmt_18245;lo_module_0_stmt_18246;lo_module_0_stmt_18247;lo_module_0_stmt_18253;lo_module_0_stmt_18254;lo_module_0_stmt_18255;lo_module_0_stmt_18256;lo_module_0_stmt_18257;lo_module_0_stmt_18258;lo_module_0_stmt_18259;lo_module_0_stmt_18260;lo_module_0_stmt_18261;lo_module_0_stmt_18262;lo_module_0_stmt_18273;lo_module_0_stmt_18274;lo_module_0_stmt_18275;lo_module_0_stmt_18276;lo_module_0_stmt_18277;lo_module_0_stmt_18278;lo_module_0_stmt_18279;lo_module_0_stmt_18280;lo_module_0_stmt_18281;lo_module_0_stmt_18282;lo_module_0_stmt_18288;lo_module_0_stmt_18289;lo_module_0_stmt_18290;lo_module_0_stmt_18291;lo_module_0_stmt_18292;lo_module_0_stmt_18293;lo_module_0_stmt_18294;lo_module_0_stmt_18295;lo_module_0_stmt_18296;lo_module_0_stmt_18297].
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18238;lo_module_0_stmt_18239;lo_module_0_stmt_18240;lo_module_0_stmt_18241;lo_module_0_stmt_18242;lo_module_0_stmt_18243;lo_module_0_stmt_18244;lo_module_0_stmt_18245;lo_module_0_stmt_18246;lo_module_0_stmt_18247;lo_module_0_stmt_18253;lo_module_0_stmt_18254;lo_module_0_stmt_18255;lo_module_0_stmt_18256;lo_module_0_stmt_18257;lo_module_0_stmt_18258;lo_module_0_stmt_18259;lo_module_0_stmt_18260;lo_module_0_stmt_18261;lo_module_0_stmt_18262;lo_module_0_stmt_18273;lo_module_0_stmt_18274;lo_module_0_stmt_18275;lo_module_0_stmt_18276;lo_module_0_stmt_18277;lo_module_0_stmt_18278;lo_module_0_stmt_18279;lo_module_0_stmt_18280;lo_module_0_stmt_18281;lo_module_0_stmt_18282;lo_module_0_stmt_18288;lo_module_0_stmt_18289;lo_module_0_stmt_18290;lo_module_0_stmt_18291;lo_module_0_stmt_18292;lo_module_0_stmt_18293;lo_module_0_stmt_18294;lo_module_0_stmt_18295;lo_module_0_stmt_18296;lo_module_0_stmt_18297].
Definition positions:seq nat:=[::18238;18239;18240;18241;18242;18243;18244;18245;18246;18247;18253;18254;18255;18256;18257;18258;18259;18260;18261;18262;18273;18274;18275;18276;18277;18278;18279;18280;18281;18282;18288;18289;18290;18291;18292;18293;18294;18295;18296;18297].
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
Print Assumptions pending.
End MDUDividerLog2LeavesBindingsGroup0.
