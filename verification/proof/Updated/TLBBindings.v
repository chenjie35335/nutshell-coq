From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutUpdated Require Import UpdatedStatic ResetExecution.
From NutUpdated Require Import TLBExecution.
Module ProtocolBindings.
Definition positions : seq nat := [::97461;97491;97492;97667;97493;97812;97810;97808;97813;97811;97809;97846;97845;97844;97862;97861;97860;97879;97878;97877;98339;98338;98337;97682;97676;97670;95582;95600;95605;95563;95630;95771;95769;95767;95772;95770;95768;95806;95805;95804;95822;95821;95820;95839;95838;95837;96300;96299;96298;95578;95572;95566].
Definition statements : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_97461;lo_module_0_stmt_97491;lo_module_0_stmt_97492;lo_module_0_stmt_97667;lo_module_0_stmt_97493;lo_module_0_stmt_97812;lo_module_0_stmt_97810;lo_module_0_stmt_97808;lo_module_0_stmt_97813;lo_module_0_stmt_97811;lo_module_0_stmt_97809;lo_module_0_stmt_97846;lo_module_0_stmt_97845;lo_module_0_stmt_97844;lo_module_0_stmt_97862;lo_module_0_stmt_97861;lo_module_0_stmt_97860;lo_module_0_stmt_97879;lo_module_0_stmt_97878;lo_module_0_stmt_97877;lo_module_0_stmt_98339;lo_module_0_stmt_98338;lo_module_0_stmt_98337;lo_module_0_stmt_97682;lo_module_0_stmt_97676;lo_module_0_stmt_97670;lo_module_0_stmt_95582;lo_module_0_stmt_95600;lo_module_0_stmt_95605;lo_module_0_stmt_95563;lo_module_0_stmt_95630;lo_module_0_stmt_95771;lo_module_0_stmt_95769;lo_module_0_stmt_95767;lo_module_0_stmt_95772;lo_module_0_stmt_95770;lo_module_0_stmt_95768;lo_module_0_stmt_95806;lo_module_0_stmt_95805;lo_module_0_stmt_95804;lo_module_0_stmt_95822;lo_module_0_stmt_95821;lo_module_0_stmt_95820;lo_module_0_stmt_95839;lo_module_0_stmt_95838;lo_module_0_stmt_95837;lo_module_0_stmt_96300;lo_module_0_stmt_96299;lo_module_0_stmt_96298;lo_module_0_stmt_95578;lo_module_0_stmt_95572;lo_module_0_stmt_95566].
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
Definition positions : seq nat := [::98488;96450].
Definition statements : seq (fstmt VarOrder.T) := [::lo_module_0_stmt_98488;lo_module_0_stmt_96450].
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
Lemma member98488 : List.In lo_module_0_stmt_98488 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; [apply statement_member; left;reflexivity|reflexivity]. Qed.
Lemma member96450 : List.In lo_module_0_stmt_96450 (LoCircuit.LoCircuit.pending lo_module_0_stmts).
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
