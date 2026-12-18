From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic ResetExecution.
From NutFixed Require Import TLBExecution.
Module ProtocolBindings.
Definition positions : seq nat := [::97479;97509;97510;97685;97511;97830;97828;97826;97831;97829;97827;97864;97863;97862;97880;97879;97878;97897;97896;97895;98357;98356;98355;97700;97694;97688;95600;95618;95623;95581;95648;95789;95787;95785;95790;95788;95786;95824;95823;95822;95840;95839;95838;95857;95856;95855;96318;96317;96316;95596;95590;95584].
Definition statements : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_97479;lo_module_0_stmt_97509;lo_module_0_stmt_97510;lo_module_0_stmt_97685;lo_module_0_stmt_97511;lo_module_0_stmt_97830;lo_module_0_stmt_97828;lo_module_0_stmt_97826;lo_module_0_stmt_97831;lo_module_0_stmt_97829;lo_module_0_stmt_97827;lo_module_0_stmt_97864;lo_module_0_stmt_97863;lo_module_0_stmt_97862;lo_module_0_stmt_97880;lo_module_0_stmt_97879;lo_module_0_stmt_97878;lo_module_0_stmt_97897;lo_module_0_stmt_97896;lo_module_0_stmt_97895;lo_module_0_stmt_98357;lo_module_0_stmt_98356;lo_module_0_stmt_98355;lo_module_0_stmt_97700;lo_module_0_stmt_97694;lo_module_0_stmt_97688;lo_module_0_stmt_95600;lo_module_0_stmt_95618;lo_module_0_stmt_95623;lo_module_0_stmt_95581;lo_module_0_stmt_95648;lo_module_0_stmt_95789;lo_module_0_stmt_95787;lo_module_0_stmt_95785;lo_module_0_stmt_95790;lo_module_0_stmt_95788;lo_module_0_stmt_95786;lo_module_0_stmt_95824;lo_module_0_stmt_95823;lo_module_0_stmt_95822;lo_module_0_stmt_95840;lo_module_0_stmt_95839;lo_module_0_stmt_95838;lo_module_0_stmt_95857;lo_module_0_stmt_95856;lo_module_0_stmt_95855;lo_module_0_stmt_96318;lo_module_0_stmt_96317;lo_module_0_stmt_96316;lo_module_0_stmt_95596;lo_module_0_stmt_95590;lo_module_0_stmt_95584].
Lemma actual_statements :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_in_range : all (fun i => i < size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma bounded_nth_member (A : Type) (fallback : A) xs index :
 index < size xs -> List.In (nth fallback xs index) xs.
Proof.
 elim: xs index => [|head tail IH] [|index] //= Bound; first by left.
 right. exact (IH index Bound).
Qed.
Lemma statement_member st :
 List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- actual_statements. intro Member.
 apply List.in_map_iff in Member. destruct Member as [index [Equal Member]].
 subst st. apply bounded_nth_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member
   _ _ _ _ positions_in_range Member).
Qed.
Lemma node_pending sink body :
 List.In (@Snode VarOrder.T sink body) statements ->
 List.In (@Snode VarOrder.T sink body) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 intro Member. unfold LoCircuit.LoCircuit.pending.
 apply List.filter_In. split; [exact (statement_member _ Member)|reflexivity].
Qed.
End ProtocolBindings.

Module ProtocolConnections.
Definition positions : seq nat := [::98506;96468].
Definition statements : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_98506;lo_module_0_stmt_96468].
Lemma actual_statements :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_in_range : all (fun i => i < size lo_module_0_stmts) positions = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma bounded_nth_member (A : Type) (fallback : A) xs index :
 index < size xs -> List.In (nth fallback xs index) xs.
Proof.
 elim: xs index => [|head tail IH] [|index] //= Bound; first by left.
 right. exact (IH index Bound).
Qed.
Lemma statement_member st :
 List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- actual_statements. intro Member.
 apply List.in_map_iff in Member. destruct Member as [index [Equal Member]].
 subst st. apply bounded_nth_member.
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member
   _ _ _ _ positions_in_range Member).
Qed.
Lemma member98488 : List.In lo_module_0_stmt_98506 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; [apply statement_member; left;reflexivity|reflexivity]. Qed.
Lemma member96450 : List.In lo_module_0_stmt_96468 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; [apply statement_member; right;left;reflexivity|reflexivity]. Qed.
End ProtocolConnections.

Module ProtocolTypes.
Definition fields : seq (VarOrder.T * nat) := [::(4227%num,1);(4274%num,64);(4276%num,64);(4277%num,32);(4279%num,64);(4281%num,1);(5929%num,1);(5976%num,64);(5978%num,64);(5979%num,32);(5981%num,64);(5983%num,1);(4298%num,3);(6000%num,3);(3605%num,64);(5747%num,64);(3649%num,32);(5789%num,32);(3644%num,1);(5784%num,1);(3607%num,1);(5749%num,1)].
Lemma field_types : all (fun entry =>
 TE.vtyp (fst entry) (LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)
 == Fuint (snd entry)) fields = true.
Proof. vm_compute. reflexivity. Qed.
Lemma field_frames : all (fun entry =>
 all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside (fst entry))
 lo_module_0_stmts) fields = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.type_env.
Lemma actual_type {choices phase previous inputs states}
 (view : ActualFlatEdgeView.edge_view choices phase previous inputs states)
 reg width : List.In (reg,width) fields ->
 TE.vtyp reg (ActualFlatEdgeView.view_types view) = Fuint width.
Proof.
 intro Member.
 apply (ActualRegisterLane.lane_type_from_frame view).
 - have Typ := LoFormalNodeEquations.LoFormalNodeEquations.all_list_member
     _ _ _ _ field_types Member.
   apply/eqP. exact Typ.
 - exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member
     _ _ _ _ field_frames Member).
Qed.
End ProtocolTypes.
