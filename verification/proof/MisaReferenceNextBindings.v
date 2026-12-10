From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership.
From NutProof Require ActualSelectedNodeEquations TypeFlowCertificates.
Module MisaReferenceNextBindings.
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_45903;lo_module_0_stmt_45904;lo_module_0_stmt_45905;lo_module_0_stmt_45906;lo_module_0_stmt_45907;lo_module_0_stmt_45908;lo_module_0_stmt_45909;lo_module_0_stmt_45910;lo_module_0_stmt_46383;lo_module_0_stmt_46440;lo_module_0_stmt_46499;lo_module_0_stmt_46825;lo_module_0_stmt_46826;lo_module_0_stmt_46827;lo_module_0_stmt_46828;lo_module_0_stmt_46829;lo_module_0_stmt_46830;lo_module_0_stmt_46831;lo_module_0_stmt_47277;lo_module_0_stmt_47302;lo_module_0_stmt_47359;lo_module_0_stmt_47418;lo_module_0_stmt_47744;lo_module_0_stmt_47745;lo_module_0_stmt_47746;lo_module_0_stmt_47747;lo_module_0_stmt_47748;lo_module_0_stmt_47749;lo_module_0_stmt_47750;lo_module_0_stmt_48196;lo_module_0_stmt_48221;lo_module_0_stmt_48278;lo_module_0_stmt_48337;lo_module_0_stmt_48696;lo_module_0_stmt_48697;lo_module_0_stmt_48698;lo_module_0_stmt_48699;lo_module_0_stmt_48700;lo_module_0_stmt_48701;lo_module_0_stmt_48694;lo_module_0_stmt_48702;lo_module_0_stmt_49148;lo_module_0_stmt_49205;lo_module_0_stmt_49264;lo_module_0_stmt_49590;lo_module_0_stmt_49591;lo_module_0_stmt_49592;lo_module_0_stmt_49593;lo_module_0_stmt_49594;lo_module_0_stmt_49595;lo_module_0_stmt_49596;lo_module_0_stmt_50042;lo_module_0_stmt_50067;lo_module_0_stmt_50124;lo_module_0_stmt_50183;lo_module_0_stmt_50509;lo_module_0_stmt_50510;lo_module_0_stmt_50511;lo_module_0_stmt_50512;lo_module_0_stmt_50513;lo_module_0_stmt_50514;lo_module_0_stmt_50515;lo_module_0_stmt_50961;lo_module_0_stmt_50986;lo_module_0_stmt_51043;lo_module_0_stmt_51102;lo_module_0_stmt_51689;lo_module_0_stmt_51750].
Definition positions : seq nat := [::45903;45904;45905;45906;45907;45908;45909;45910;46383;46440;46499;46825;46826;46827;46828;46829;46830;46831;47277;47302;47359;47418;47744;47745;47746;47747;47748;47749;47750;48196;48221;48278;48337;48696;48697;48698;48699;48700;48701;48694;48702;49148;49205;49264;49590;49591;49592;49593;49594;49595;49596;50042;50067;50124;50183;50509;50510;50511;50512;50513;50514;50515;50961;50986;51043;51102;51689;51750].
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
Definition frontier : seq (VarOrder.T*fgtyp) := [::(14662%num,Fuint 64);(15509%num,Fuint 64);(16439%num,Fuint 64);(17339%num,Fuint 64);(18298%num,Fuint 64);(19224%num,Fuint 64);(20102%num,Fuint 64)].
Definition targets1 : seq VarOrder.T := [::(17757%num)].
Lemma cert1 : TypeFlowCertificates.check_type_targets targets1 (Fuint 1) (TypeFlowCertificates.propagate_node_types statements (TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
Definition targets64 : seq VarOrder.T := [::(20552%num);(20551%num);(20548%num);(20549%num);(20550%num);(20547%num);(20545%num);(20095%num);(20037%num);(19943%num);(19039%num);(19647%num);(19646%num);(19644%num);(19645%num);(19643%num);(19641%num);(19218%num);(19192%num);(19134%num);(19040%num);(18113%num);(18721%num);(18720%num);(18718%num);(18719%num);(18717%num);(18715%num);(18292%num);(18266%num);(18208%num);(18114%num);(17180%num);(17762%num);(17761%num);(17759%num);(17760%num);(17758%num);(17756%num);(17333%num);(17275%num);(17181%num);(16254%num);(16862%num);(16861%num);(16859%num);(16860%num);(16858%num);(16856%num);(16433%num);(16407%num);(16349%num);(16255%num);(15323%num);(15933%num);(15932%num);(15930%num);(15931%num);(15929%num);(15927%num);(15503%num);(15477%num);(15419%num);(15324%num);(14663%num);(14580%num);(10205%num);(14662%num);(15509%num);(16439%num);(17339%num);(18298%num);(19224%num);(20102%num)].
Lemma cert64 : TypeFlowCertificates.check_type_targets targets64 (Fuint 64) (TypeFlowCertificates.propagate_node_types statements (TypeFlowCertificates.frontier_type_table frontier))=true.
Proof. vm_compute. reflexivity. Qed.
End MisaReferenceNextBindings.
