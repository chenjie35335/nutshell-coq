From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership ActualFlatEdgeView ActualRegisterLane.
Module CSRExceptionPayloadPortsBindings.
Definition statements :seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_21995;lo_module_0_stmt_56496;lo_module_0_stmt_21994;lo_module_0_stmt_56495;lo_module_0_stmt_21993;lo_module_0_stmt_56494;lo_module_0_stmt_21992;lo_module_0_stmt_56493;lo_module_0_stmt_21991;lo_module_0_stmt_56492;lo_module_0_stmt_21990;lo_module_0_stmt_56491;lo_module_0_stmt_21989;lo_module_0_stmt_56490;lo_module_0_stmt_21988;lo_module_0_stmt_56489;lo_module_0_stmt_21987;lo_module_0_stmt_56488;lo_module_0_stmt_21986;lo_module_0_stmt_18087;lo_module_0_stmt_21985;lo_module_0_stmt_56486;lo_module_0_stmt_21984;lo_module_0_stmt_18086;lo_module_0_stmt_21983;lo_module_0_stmt_56484;lo_module_0_stmt_21982;lo_module_0_stmt_56483;lo_module_0_stmt_21981;lo_module_0_stmt_56482;lo_module_0_stmt_21980;lo_module_0_stmt_56481].
Definition positions :seq nat := [::21995;56496;21994;56495;21993;56494;21992;56493;21991;56492;21990;56491;21989;56490;21988;56489;21987;56488;21986;18087;21985;56486;21984;18086;21983;56484;21982;56483;21981;56482;21980;56481].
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
Definition typed_fields :seq(VarOrder.T*fgtyp) := [::((41514%num),Fuint 1);((7987%num),Fuint 1);((41515%num),Fuint 1);((7988%num),Fuint 1);((41516%num),Fuint 1);((7989%num),Fuint 1);((41517%num),Fuint 1);((7990%num),Fuint 1);((41518%num),Fuint 1);((7991%num),Fuint 1);((41519%num),Fuint 1);((7992%num),Fuint 1);((41520%num),Fuint 1);((7993%num),Fuint 1);((41521%num),Fuint 1);((7994%num),Fuint 1);((41522%num),Fuint 1);((7995%num),Fuint 1);((41524%num),Fuint 1);((41523%num),Fuint 1);((41525%num),Fuint 1);((7997%num),Fuint 1);((41527%num),Fuint 1);((41526%num),Fuint 1);((41528%num),Fuint 1);((7999%num),Fuint 1);((41529%num),Fuint 1);((8000%num),Fuint 1);((41530%num),Fuint 1);((8001%num),Fuint 1);((41531%num),Fuint 1);((8002%num),Fuint 1)].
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
End CSRExceptionPayloadPortsBindings.
