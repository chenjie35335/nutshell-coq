From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require NutCoreValidIfTypeTable.
Module ReferenceMscratchCertificates.

Definition positions := [::50638;50639;50640;50641;50642;50643;49719;49720;49721;49722;49723;49724;48825;48826;48827;48828;48829;48830;47873;47874;47875;47876;47877;47878;46954;46955;46956;46957;46958;46959;46034;46035;46036;46038;46037;46039;46040;46041;46385;46442;46501;46960;47279;47304;47361;47420;47879;48198;48223;48280;48339;48831;49150;49207;49266;49725;50044;50069;50126;50185;50644;50963;50988;51045;51104;51690;51757;44280;44448;44721;44729;45003;45276;24431;54067].
Definition statements : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_50638;lo_module_0_stmt_50639;lo_module_0_stmt_50640;lo_module_0_stmt_50641;lo_module_0_stmt_50642;lo_module_0_stmt_50643;lo_module_0_stmt_49719;lo_module_0_stmt_49720;lo_module_0_stmt_49721;lo_module_0_stmt_49722;lo_module_0_stmt_49723;lo_module_0_stmt_49724;lo_module_0_stmt_48825;lo_module_0_stmt_48826;lo_module_0_stmt_48827;lo_module_0_stmt_48828;lo_module_0_stmt_48829;lo_module_0_stmt_48830;lo_module_0_stmt_47873;lo_module_0_stmt_47874;lo_module_0_stmt_47875;lo_module_0_stmt_47876;lo_module_0_stmt_47877;lo_module_0_stmt_47878;lo_module_0_stmt_46954;lo_module_0_stmt_46955;lo_module_0_stmt_46956;lo_module_0_stmt_46957;lo_module_0_stmt_46958;lo_module_0_stmt_46959;lo_module_0_stmt_46034;lo_module_0_stmt_46035;lo_module_0_stmt_46036;lo_module_0_stmt_46038;lo_module_0_stmt_46037;lo_module_0_stmt_46039;lo_module_0_stmt_46040;lo_module_0_stmt_46041;lo_module_0_stmt_46385;lo_module_0_stmt_46442;lo_module_0_stmt_46501;lo_module_0_stmt_46960;lo_module_0_stmt_47279;lo_module_0_stmt_47304;lo_module_0_stmt_47361;lo_module_0_stmt_47420;lo_module_0_stmt_47879;lo_module_0_stmt_48198;lo_module_0_stmt_48223;lo_module_0_stmt_48280;lo_module_0_stmt_48339;lo_module_0_stmt_48831;lo_module_0_stmt_49150;lo_module_0_stmt_49207;lo_module_0_stmt_49266;lo_module_0_stmt_49725;lo_module_0_stmt_50044;lo_module_0_stmt_50069;lo_module_0_stmt_50126;lo_module_0_stmt_50185;lo_module_0_stmt_50644;lo_module_0_stmt_50963;lo_module_0_stmt_50988;lo_module_0_stmt_51045;lo_module_0_stmt_51104;lo_module_0_stmt_51690;lo_module_0_stmt_51757;lo_module_0_stmt_44280;lo_module_0_stmt_44448;lo_module_0_stmt_44721;lo_module_0_stmt_44729;lo_module_0_stmt_45003;lo_module_0_stmt_45276;lo_module_0_stmt_24431;lo_module_0_stmt_54067].
Lemma slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : all (fun n => n < size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite -slice. move=> Member. apply List.in_map_iff in Member.
 destruct Member as [index [Equal Member]]. subst st. apply nth_list_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ bounds Member).
Qed.
Lemma pending_filter : all (fun st => match st with
 | Sskip | Swire _ _ | Sreg _ => false | Sfcnct v _ | Sinvalid v => ~~(v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => true end) statements = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact (member _ Member).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ pending_filter Member).
Qed.

Local Transparent lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Definition frontier : seq VarOrder.T := [::(14660%num);(15509%num);(16439%num);(17339%num);(18298%num);(19224%num);(20102%num)].
Definition checked_frontier := match NutProof.NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result with
 | Some table => all (fun id => TE.find id table == Some (Fuint 64)) frontier
 | None => false end.
Lemma canonical_frontier : checked_frontier = true.
Proof. vm_compute. reflexivity. Qed.
Lemma output_type : TE.vtyp (9834%num) (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) = Fuint 64.
Proof. vm_compute. reflexivity. Qed.
Lemma output_frame : all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside (9834%num)) lo_module_0_stmts = true.
Proof. vm_compute. reflexivity. Qed.
End ReferenceMscratchCertificates.
