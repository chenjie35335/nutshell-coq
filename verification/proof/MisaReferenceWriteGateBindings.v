From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ActualSelectedNodeEquations TypeFlowCertificates.
Module MisaReferenceWriteGateBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_29375;lo_module_0_stmt_29376;lo_module_0_stmt_29377;lo_module_0_stmt_29378;lo_module_0_stmt_29379;lo_module_0_stmt_29380;lo_module_0_stmt_29381;lo_module_0_stmt_29382;lo_module_0_stmt_29383;lo_module_0_stmt_29384;lo_module_0_stmt_29385;lo_module_0_stmt_29386;lo_module_0_stmt_29387;lo_module_0_stmt_29388;lo_module_0_stmt_29389;lo_module_0_stmt_29390;lo_module_0_stmt_29391;lo_module_0_stmt_29392;lo_module_0_stmt_29393;lo_module_0_stmt_29394;lo_module_0_stmt_29395;lo_module_0_stmt_29396;lo_module_0_stmt_29397;lo_module_0_stmt_29398;lo_module_0_stmt_29399;lo_module_0_stmt_29400;lo_module_0_stmt_29401;lo_module_0_stmt_29402;lo_module_0_stmt_29403;lo_module_0_stmt_29404;lo_module_0_stmt_29405;lo_module_0_stmt_29406;lo_module_0_stmt_29407;lo_module_0_stmt_29408;lo_module_0_stmt_29409;lo_module_0_stmt_29410;lo_module_0_stmt_29411;lo_module_0_stmt_29412;lo_module_0_stmt_29413;lo_module_0_stmt_29414;lo_module_0_stmt_29415;lo_module_0_stmt_29416;lo_module_0_stmt_29417;lo_module_0_stmt_29418;lo_module_0_stmt_29419;lo_module_0_stmt_29420;lo_module_0_stmt_29421;lo_module_0_stmt_29422;lo_module_0_stmt_29423;lo_module_0_stmt_29424;lo_module_0_stmt_29425;lo_module_0_stmt_29426;lo_module_0_stmt_29427;lo_module_0_stmt_29428;lo_module_0_stmt_29429;lo_module_0_stmt_29430;lo_module_0_stmt_29431;lo_module_0_stmt_29432;lo_module_0_stmt_29433;lo_module_0_stmt_29434;lo_module_0_stmt_29435;lo_module_0_stmt_29436;lo_module_0_stmt_29437;lo_module_0_stmt_29438;lo_module_0_stmt_29439;lo_module_0_stmt_29440;lo_module_0_stmt_29441;lo_module_0_stmt_29442].
Definition positions : seq nat := [::29375;29376;29377;29378;29379;29380;29381;29382;29383;29384;29385;29386;29387;29388;29389;29390;29391;29392;29393;29394;29395;29396;29397;29398;29399;29400;29401;29402;29403;29404;29405;29406;29407;29408;29409;29410;29411;29412;29413;29414;29415;29416;29417;29418;29419;29420;29421;29422;29423;29424;29425;29426;29427;29428;29429;29430;29431;29432;29433;29434;29435;29436;29437;29438;29439;29440;29441;29442].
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
   + move=> i Index. exact (OX_N.all_list_member _ _ _ _ bounds Index).
   + exact Source.
 - exact (OX_N.all_list_member _ _ _ _ filter_certificate Member).
Qed.
Print Assumptions pending.
Lemma source_nodes : all ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node statements=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets : seq VarOrder.T := [::(35577%num);(35579%num);(35581%num);(35583%num);(35585%num);(35587%num);(35589%num);(35591%num);(35593%num);(35595%num);(35597%num);(35599%num);(35601%num);(35603%num);(35605%num);(35607%num);(35609%num);(35611%num);(35613%num);(35615%num);(35617%num);(35619%num);(35621%num);(35623%num);(35625%num);(35627%num);(35629%num);(35631%num);(35633%num);(35635%num);(35637%num);(35639%num);(35641%num);(35642%num);(35640%num);(35638%num);(35636%num);(35634%num);(35632%num);(35630%num);(35628%num);(35626%num);(35624%num);(35622%num);(35620%num);(35618%num);(35616%num);(35614%num);(35612%num);(35610%num);(35608%num);(35606%num);(35604%num);(35602%num);(35600%num);(35598%num);(35596%num);(35594%num);(35592%num);(35590%num);(35588%num);(35586%num);(35584%num);(35582%num);(35580%num);(35578%num);(35576%num);(17309%num)].
Lemma cert_types : TypeFlowCertificates.check_type_targets targets (Fuint 1)
 (TypeFlowCertificates.propagate_node_types statements (TypeFlowCertificates.frontier_type_table [::]))=true.
Proof. vm_compute. reflexivity. Qed.
End MisaReferenceWriteGateBindings.
