From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView LoInputKeys LoExpressionFacts.
Module DUTLoadResultRouteBindings.


Definition wires : seq (VarOrder.T * fgtyp) := [::(1064%num,Fuint 64);(7946%num,Fuint 64);(41562%num,Fuint 64);(44944%num,Fuint 64);(44954%num,Fuint 7);(44957%num,Fuint 64);(45233%num,Fuint 64);(45244%num,Fuint 64);(44935%num,Fuint 64);(44997%num,Fuint 64);(41694%num,Fuint 64)].
Lemma initial_types : all NutProof.X0TypeEnvironment.X0TypeEnvironment.wire_initial_check wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma outside_full : all (fun kv=>all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) wires = true.
Proof. vm_compute. reflexivity. Qed.
Lemma outside_pending : all (fun kv=>all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts)) wires = true.
Proof.
 apply (@NutProof.X0TypeEnvironment.X0TypeEnvironment.all_implication (VarOrder.T * fgtyp)
  (fun kv=>all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts)
  (fun kv=>all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts)) wires); [|exact outside_full].
 intros kv Outside. unfold firrtl.LoCircuit.LoCircuit.pending.
 exact (@NutProof.X0TypeEnvironment.X0TypeEnvironment.all_filter_preserve firrtl.LoCircuit.LoCircuit.stmt (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) _ lo_module_0_stmts Outside).
Qed.
Definition statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_17604;lo_module_0_stmt_17605;lo_module_0_stmt_17606;lo_module_0_stmt_17607;lo_module_0_stmt_17608;lo_module_0_stmt_17609;lo_module_0_stmt_17610;lo_module_0_stmt_17611;lo_module_0_stmt_17612;lo_module_0_stmt_17613;lo_module_0_stmt_17614;lo_module_0_stmt_17615;lo_module_0_stmt_17616;lo_module_0_stmt_17617;lo_module_0_stmt_17618;lo_module_0_stmt_17619;lo_module_0_stmt_17620;lo_module_0_stmt_17621;lo_module_0_stmt_17622;lo_module_0_stmt_17623;lo_module_0_stmt_17624;lo_module_0_stmt_17625;lo_module_0_stmt_17626;lo_module_0_stmt_17627;lo_module_0_stmt_17628;lo_module_0_stmt_17629;lo_module_0_stmt_17630;lo_module_0_stmt_17631;lo_module_0_stmt_17632;lo_module_0_stmt_17633;lo_module_0_stmt_17634;lo_module_0_stmt_17635;lo_module_0_stmt_17636;lo_module_0_stmt_17637;lo_module_0_stmt_17638;lo_module_0_stmt_17639;lo_module_0_stmt_17640;lo_module_0_stmt_17641;lo_module_0_stmt_17642;lo_module_0_stmt_17643;lo_module_0_stmt_17644;lo_module_0_stmt_17645;lo_module_0_stmt_17646;lo_module_0_stmt_17647;lo_module_0_stmt_17648;lo_module_0_stmt_17649;lo_module_0_stmt_17650;lo_module_0_stmt_17651;lo_module_0_stmt_17652;lo_module_0_stmt_17653;lo_module_0_stmt_17654;lo_module_0_stmt_17655;lo_module_0_stmt_17656;lo_module_0_stmt_17657;lo_module_0_stmt_17658;lo_module_0_stmt_17659;lo_module_0_stmt_17660;lo_module_0_stmt_17661;lo_module_0_stmt_17662;lo_module_0_stmt_17663;lo_module_0_stmt_17664;lo_module_0_stmt_17665;lo_module_0_stmt_17666;lo_module_0_stmt_17667;lo_module_0_stmt_17668;lo_module_0_stmt_17669;lo_module_0_stmt_17670;lo_module_0_stmt_17671;lo_module_0_stmt_17672;lo_module_0_stmt_17673;lo_module_0_stmt_17674;lo_module_0_stmt_17675;lo_module_0_stmt_17676;lo_module_0_stmt_17677;lo_module_0_stmt_17678;lo_module_0_stmt_17679;lo_module_0_stmt_17680;lo_module_0_stmt_17681;lo_module_0_stmt_17682;lo_module_0_stmt_17683;lo_module_0_stmt_17684;lo_module_0_stmt_17685;lo_module_0_stmt_17686;lo_module_0_stmt_17687;lo_module_0_stmt_17688;lo_module_0_stmt_17689;lo_module_0_stmt_17690;lo_module_0_stmt_17709;lo_module_0_stmt_17710;lo_module_0_stmt_17711;lo_module_0_stmt_18059;lo_module_0_stmt_18060;lo_module_0_stmt_17762;lo_module_0_stmt_18076;lo_module_0_stmt_18109;lo_module_0_stmt_21953;lo_module_0_stmt_56535].
Definition positions : seq nat := [::17604;17605;17606;17607;17608;17609;17610;17611;17612;17613;17614;17615;17616;17617;17618;17619;17620;17621;17622;17623;17624;17625;17626;17627;17628;17629;17630;17631;17632;17633;17634;17635;17636;17637;17638;17639;17640;17641;17642;17643;17644;17645;17646;17647;17648;17649;17650;17651;17652;17653;17654;17655;17656;17657;17658;17659;17660;17661;17662;17663;17664;17665;17666;17667;17668;17669;17670;17671;17672;17673;17674;17675;17676;17677;17678;17679;17680;17681;17682;17683;17684;17685;17686;17687;17688;17689;17690;17709;17710;17711;18059;18060;17762;18076;18109;21953;56535].
Lemma selected_slice : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_bounds : all (fun i=>i<size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected_filter : all x0_pending_filter statements = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma selected_nth_member {A : Type} (default : A) xs indices :
 (forall i, List.In i indices -> (i < size xs)%nat) ->
 forall x, List.In x (map (nth default xs) indices) -> List.In x xs.
Proof.
 intros Bounds x Member. apply List.in_map_iff in Member as [i [Equal Member]].
 subst x. exact (nth_list_member _ _ _ _ (Bounds i Member)).
Qed.
Lemma member_pending st : List.In st statements -> List.In st (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - have Member' := Member. rewrite <- selected_slice in Member'.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts positions).
   + intros i In. exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_bounds In).
   + exact Member'.
 - exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ selected_filter Member).
Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.pending.
Ltac member := apply member_pending; cbn [statements List.In]; tauto.
Lemma wire_type choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier width :
 List.In (identifier,Fuint width) wires -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width.
Proof.
 move=> Member.
 have Initial:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Outside:=firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ outside_pending Member.
 cbn [NutProof.X0TypeEnvironment.X0TypeEnvironment.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 have Frame:TE.find identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=TE.find identifier (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts).
 { eapply NutProof.X0ConnectionEquations.X0ConnectionEquations.x0_settle_type_frame; [exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_settle view)|exact Outside]. }
 have Converted:=type_find_congruence identifier _ _ Frame.
 by rewrite Converted Initial.
Qed.
Print Assumptions wire_type.
End DUTLoadResultRouteBindings.
