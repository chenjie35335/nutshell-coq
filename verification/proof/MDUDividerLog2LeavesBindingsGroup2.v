From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
Module MDUDividerLog2LeavesBindingsGroup2.
Definition nodes:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18397;lo_module_0_stmt_18398;lo_module_0_stmt_18399;lo_module_0_stmt_18400;lo_module_0_stmt_18401;lo_module_0_stmt_18402;lo_module_0_stmt_18403;lo_module_0_stmt_18404;lo_module_0_stmt_18405;lo_module_0_stmt_18406;lo_module_0_stmt_18412;lo_module_0_stmt_18413;lo_module_0_stmt_18414;lo_module_0_stmt_18415;lo_module_0_stmt_18416;lo_module_0_stmt_18417;lo_module_0_stmt_18418;lo_module_0_stmt_18419;lo_module_0_stmt_18420;lo_module_0_stmt_18421;lo_module_0_stmt_18432;lo_module_0_stmt_18433;lo_module_0_stmt_18434;lo_module_0_stmt_18435;lo_module_0_stmt_18436;lo_module_0_stmt_18437;lo_module_0_stmt_18438;lo_module_0_stmt_18439;lo_module_0_stmt_18440;lo_module_0_stmt_18441;lo_module_0_stmt_18447;lo_module_0_stmt_18448;lo_module_0_stmt_18449;lo_module_0_stmt_18450;lo_module_0_stmt_18451;lo_module_0_stmt_18452;lo_module_0_stmt_18453;lo_module_0_stmt_18454;lo_module_0_stmt_18455;lo_module_0_stmt_18456].
Definition statements:seq LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_18397;lo_module_0_stmt_18398;lo_module_0_stmt_18399;lo_module_0_stmt_18400;lo_module_0_stmt_18401;lo_module_0_stmt_18402;lo_module_0_stmt_18403;lo_module_0_stmt_18404;lo_module_0_stmt_18405;lo_module_0_stmt_18406;lo_module_0_stmt_18412;lo_module_0_stmt_18413;lo_module_0_stmt_18414;lo_module_0_stmt_18415;lo_module_0_stmt_18416;lo_module_0_stmt_18417;lo_module_0_stmt_18418;lo_module_0_stmt_18419;lo_module_0_stmt_18420;lo_module_0_stmt_18421;lo_module_0_stmt_18432;lo_module_0_stmt_18433;lo_module_0_stmt_18434;lo_module_0_stmt_18435;lo_module_0_stmt_18436;lo_module_0_stmt_18437;lo_module_0_stmt_18438;lo_module_0_stmt_18439;lo_module_0_stmt_18440;lo_module_0_stmt_18441;lo_module_0_stmt_18447;lo_module_0_stmt_18448;lo_module_0_stmt_18449;lo_module_0_stmt_18450;lo_module_0_stmt_18451;lo_module_0_stmt_18452;lo_module_0_stmt_18453;lo_module_0_stmt_18454;lo_module_0_stmt_18455;lo_module_0_stmt_18456].
Definition positions:seq nat:=[::18397;18398;18399;18400;18401;18402;18403;18404;18405;18406;18412;18413;18414;18415;18416;18417;18418;18419;18420;18421;18432;18433;18434;18435;18436;18437;18438;18439;18440;18441;18447;18448;18449;18450;18451;18452;18453;18454;18455;18456].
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
End MDUDividerLog2LeavesBindingsGroup2.
