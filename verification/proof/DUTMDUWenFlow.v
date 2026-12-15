From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets.


Definition dut_mdu_wen_nodes : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21662;lo_module_0_stmt_21663;lo_module_0_stmt_21664;lo_module_0_stmt_21665;lo_module_0_stmt_21666;lo_module_0_stmt_21667;lo_module_0_stmt_21635;lo_module_0_stmt_21636;lo_module_0_stmt_21637;lo_module_0_stmt_21638;lo_module_0_stmt_21668;lo_module_0_stmt_21669;lo_module_0_stmt_21670;lo_module_0_stmt_21671;lo_module_0_stmt_21643;lo_module_0_stmt_21644;lo_module_0_stmt_21645;lo_module_0_stmt_21646;lo_module_0_stmt_21672;lo_module_0_stmt_21673;lo_module_0_stmt_21674;lo_module_0_stmt_21675].
Definition dut_mdu_wen_frontier (flush valid storemis loadmis csrfix pagefault:bool) := [::(7951%num,(Fuint 1,[::flush]));(7963%num,(Fuint 1,[::true]));(7967%num,(Fuint 3,from_nat 3 2));(8009%num,(Fuint 1,[::valid]));(41523%num,(Fuint 1,[::storemis]));(41526%num,(Fuint 1,[::loadmis]));(41787%num,(Fuint 1,[::csrfix]));(41798%num,(Fuint 1,[::pagefault]))].
Lemma dut_mdu_wen_certificate flush valid storemis loadmis csrfix pagefault :
 NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.check_typed_value_target (41698%num) (Fuint 1) [::true]
 (NutProof.ValueFlowCertificates.ValueFlowCertificates.run_value_flow (dut_mdu_wen_frontier flush valid storemis loadmis csrfix pagefault) dut_mdu_wen_nodes) = true.
Proof. destruct flush,valid,storemis,loadmis,csrfix,pagefault; vm_compute; reflexivity. Qed.
Theorem dut_mdu_wen_from_frontiers choices phase path te store flush valid storemis loadmis csrfix pagefault :
 NutProof.ValueFlowCertificates.ValueFlowCertificates.frontier_facts te store (dut_mdu_wen_frontier flush valid storemis loadmis csrfix pagefault) ->
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase path te store) dut_mdu_wen_nodes ->
 TE.vtyp (41698%num) te = Fuint 1 /\ Store.acc (41698%num) store = [::true].
Proof.
 move=> Frontiers Equations.
 exact (NutProof.ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations
 (dut_mdu_wen_certificate flush valid storemis loadmis csrfix pagefault)).
Qed.
Print Assumptions dut_mdu_wen_certificate.
Print Assumptions dut_mdu_wen_from_frontiers.
