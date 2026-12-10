From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership ActualFlatEdgeView ActualRegisterLane.
Module CSRExceptionCaptureBindings.
Definition statements:seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_15478;lo_module_0_stmt_13345;lo_module_0_stmt_11736;lo_module_0_stmt_15477;lo_module_0_stmt_13344;lo_module_0_stmt_11735;lo_module_0_stmt_15476;lo_module_0_stmt_13343;lo_module_0_stmt_11734;lo_module_0_stmt_15475;lo_module_0_stmt_13342;lo_module_0_stmt_11733;lo_module_0_stmt_15474;lo_module_0_stmt_13341;lo_module_0_stmt_11732;lo_module_0_stmt_15473;lo_module_0_stmt_13340;lo_module_0_stmt_11731;lo_module_0_stmt_15472;lo_module_0_stmt_13339;lo_module_0_stmt_11730;lo_module_0_stmt_15471;lo_module_0_stmt_13338;lo_module_0_stmt_11729;lo_module_0_stmt_15470;lo_module_0_stmt_13337;lo_module_0_stmt_11728;lo_module_0_stmt_15469;lo_module_0_stmt_13336;lo_module_0_stmt_11727;lo_module_0_stmt_15468;lo_module_0_stmt_13335;lo_module_0_stmt_11726;lo_module_0_stmt_15467;lo_module_0_stmt_13334;lo_module_0_stmt_11725;lo_module_0_stmt_15466;lo_module_0_stmt_13333;lo_module_0_stmt_11724;lo_module_0_stmt_15465;lo_module_0_stmt_13332;lo_module_0_stmt_11723;lo_module_0_stmt_15464;lo_module_0_stmt_13331;lo_module_0_stmt_11722;lo_module_0_stmt_15463;lo_module_0_stmt_13330;lo_module_0_stmt_11721].
Definition positions:seq nat := [::15478;13345;11736;15477;13344;11735;15476;13343;11734;15475;13342;11733;15474;13341;11732;15473;13340;11731;15472;13339;11730;15471;13338;11729;15470;13337;11728;15469;13336;11727;15468;13335;11726;15467;13334;11725;15466;13333;11724;15465;13332;11723;15464;13331;11722;15463;13330;11721].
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
Definition typed_fields : seq(VarOrder.T*fgtyp) := [::((3367%num),Fuint 1);((46689%num),Fuint 1);((48483%num),Fuint 1);((3368%num),Fuint 1);((46690%num),Fuint 1);((48484%num),Fuint 1);((3369%num),Fuint 1);((46691%num),Fuint 1);((48485%num),Fuint 1);((3370%num),Fuint 1);((46692%num),Fuint 1);((48486%num),Fuint 1);((3371%num),Fuint 1);((46693%num),Fuint 1);((48487%num),Fuint 1);((3372%num),Fuint 1);((46694%num),Fuint 1);((48488%num),Fuint 1);((3373%num),Fuint 1);((46695%num),Fuint 1);((48489%num),Fuint 1);((3374%num),Fuint 1);((46696%num),Fuint 1);((48490%num),Fuint 1);((3375%num),Fuint 1);((46697%num),Fuint 1);((48491%num),Fuint 1);((3376%num),Fuint 1);((46698%num),Fuint 1);((48492%num),Fuint 1);((3377%num),Fuint 1);((46699%num),Fuint 1);((48493%num),Fuint 1);((3378%num),Fuint 1);((46700%num),Fuint 1);((48494%num),Fuint 1);((3379%num),Fuint 1);((46701%num),Fuint 1);((48495%num),Fuint 1);((3380%num),Fuint 1);((46702%num),Fuint 1);((48496%num),Fuint 1);((3381%num),Fuint 1);((46703%num),Fuint 1);((48497%num),Fuint 1);((3382%num),Fuint 1);((46704%num),Fuint 1);((48498%num),Fuint 1)].
Lemma initial_types : all OX_T.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (OX_X.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) typed_fields ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 have Initial:=OX_N.all_list_member _ _ _ _ initial_types Member.
 have Outside:=OX_N.all_list_member _ _ _ _ type_frames Member.
 cbn [OX_T.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
Print Assumptions pending.
Print Assumptions field_type.
End CSRExceptionCaptureBindings.
