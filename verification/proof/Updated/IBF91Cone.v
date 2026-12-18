From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoVerification LoFormalExpr LoFormalVerification LoFormalCircuit
  LoFormalNodeEquations LoFormalSnapshots.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs
  LoRunObservation LoRootInstances LoExpressionFacts.
From NutUpdated Require Import UpdatedStatic ResetExecution.

From NutProof Require Import TypeFlowCertificates TypeFlowCheckedFieldsSound.
From NutProof Require X0ConnectionEquations DecoderMaskProjection UIntComparisonZero.
From NutUpdated Require Import ALU89Proof DUTAdd64Cone.

(* The 17 control drivers plus three extra nodes for type dependencies. *)
Definition fields:seq(VarOrder.T*fgtyp):=[::(86856%num,Fuint 3);(86774%num,Fuint 1);(86744%num,Fuint 2);(81703%num,Fuint 4);(81773%num,Fuint 1);(81774%num,Fuint 1);(86941%num,Fuint 1);(86940%num,Fuint 1);(86938%num,Fuint 1);(86939%num,Fuint 1);(86937%num,Fuint 1);(86850%num,Fuint 1);(86910%num,Fuint 1);(86932%num,Fuint 1);(86931%num,Fuint 1);(86930%num,Fuint 1);(86929%num,Fuint 1);(86928%num,Fuint 1);(86927%num,Fuint 1);(86919%num,Fuint 1);(86729%num,Fuint 1);(86918%num,Fuint 1);(86730%num,Fuint 1)].
Definition type_positions:seq nat:=[::9713;9715;9735;9773;9774;9775;9776;9777;9778;9784;9785;9786;9787;9788;9789;9790;9791;9801;9802;9803].
Definition type_nodes:seq firrtl.LoCircuit.LoCircuit.stmt:=[::lo_module_0_stmt_9713;lo_module_0_stmt_9715;lo_module_0_stmt_9735;lo_module_0_stmt_9773;lo_module_0_stmt_9774;lo_module_0_stmt_9775;lo_module_0_stmt_9776;lo_module_0_stmt_9777;lo_module_0_stmt_9778;lo_module_0_stmt_9784;lo_module_0_stmt_9785;lo_module_0_stmt_9786;lo_module_0_stmt_9787;lo_module_0_stmt_9788;lo_module_0_stmt_9789;lo_module_0_stmt_9790;lo_module_0_stmt_9791;lo_module_0_stmt_9801;lo_module_0_stmt_9802;lo_module_0_stmt_9803].
Definition frontier:seq(VarOrder.T*fgtyp):=[::(81703%num,Fuint 4);(81773%num,Fuint 1);(81774%num,Fuint 1);(86742%num,Fuint 3);(86744%num,Fuint 2)].
Lemma type_slice:map(nth(@Sskip VarOrder.T)lo_module_0_stmts)type_positions=type_nodes.
Proof. vm_compute;reflexivity. Qed.
Lemma type_bounds:all(fun n=>n<size lo_module_0_stmts)type_positions=true.
Proof. vm_compute;reflexivity. Qed.
Definition checked_fields:=TypeFlowCheckedFieldsSound.TypeFlowCheckedFieldsSound.check_fields fields(propagate_node_types type_nodes(frontier_type_table frontier)).
Lemma canonical_fields:checked_fields=true.
Proof. vm_compute;reflexivity. Qed.
Lemma initial_frontier:all(fun f=>TE.vtyp f.1(firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts)==f.2)frontier=true.
Proof. vm_compute;reflexivity. Qed.
Lemma frame_frontier:all(fun f=>all(X0ConnectionEquations.X0ConnectionEquations.type_node_outside f.1)lo_module_0_stmts)frontier=true.
Proof. vm_compute;reflexivity. Qed.

Lemma cone_member st :
  List.In st type_nodes -> List.In st lo_module_0_stmts.
Proof.
  rewrite -type_slice. apply selected_nth_member. intros i Member.
  exact (TFN.all_list_member _ _ _ _ type_bounds Member).
Qed.
Lemma is_node st : List.In st type_nodes ->
  exists sink body, st = @Snode VarOrder.T sink body.
Proof.
  move=> Member. cbn [type_nodes] in Member.
  repeat destruct Member as [Equal|Member]; try contradiction;
  subst st; do 2 eexists; reflexivity.
Qed.
Lemma value_unary op e store te :LoCircuit.LoCircuit.value(@Eprim_unop VarOrder.T op e)store te=LoFirrtl.eunop_op op(LoFirrtl.type_of_fexpr e te)(LoCircuit.LoCircuit.value e store te).
Proof.
 unfold LoCircuit.LoCircuit.value. simpl. destruct(expression_without_memory_preserves_register_store e Store.empty store te)as[word Value]. rewrite Value. reflexivity.
Qed.
Lemma low_one word : low 1 word=[::lsb word].
Proof. destruct word as[|bit rest];first reflexivity. by rewrite low_cons low0. Qed.
Lemma fit_one word : LoCircuit.LoCircuit.fit(Fuint 1)word=[::lsb word].
Proof. by rewrite dut_fit_uint_low low_one. Qed.
Lemma band_one a b : LoCircuit.LoCircuit.fit(Fuint 1)(andB a b)=[::lsb a && lsb b].
Proof. by rewrite dut_fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB !low_one. Qed.
Lemma band_value choices phase te store sink left right :
 TE.vtyp left te=Fuint 1 -> TE.vtyp right te=Fuint 1 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase [::]te store sink(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T left)(@Eref VarOrder.T right)) ->
 TE.vtyp sink te=Fuint 1 /\ Store.acc sink store=[::lsb(Store.acc left store) && lsb(Store.acc right store)].
Proof.
 move=> Left Right Node. have Typ:=proj1 Node. cbn[LoFirrtl.type_of_fexpr]in Typ. rewrite Left Right in Typ.
 have [_ Value]:=dut_add64_node_legacy_value choices phase [::]te store _ _ Node Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Left Right !alu_value_ref in Value.
 cbn[LoFirrtl.ebinop_op]in Value. rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 rewrite band_one in Value. split;assumption.
Qed.
Definition eqU:=UIntComparisonZero.UIntComparisonZero.equal_unsigned.
Lemma eqU_bit_false bit:eqU [::bit] [::false] = ~~bit.
Proof. by case:bit. Qed.
Definition idle_or_extra store:=eqU(Store.acc 86744%num store)[::false;false] ||eqU(Store.acc 86744%num store)[::true;false].
Definition offset_six store:=eqU(Store.acc 86856%num store)[::false;true;true].
Definition ordinary32 store:=eqU(Store.acc 86774%num store)[::false].
Definition bit2 store:=lsb(extract 2 2(Store.acc 81703%num store)).
Definition bit3 store:=lsb(extract 3 3(Store.acc 81703%num store)).
Definition dangerous_input store:=idle_or_extra store &&(offset_six store &&ordinary32 store && ~~bit2 store)&&lsb(Store.acc 81773%num store).
(* Exclude only the actual offset6/32bit/nonsequential metadata corner;
   reset is an exact original assertion-enable mask. No flush signal occurs. *)
Definition protocol store:=lsb(Store.acc 81774%num store)|| ~~dangerous_input store ||bit3 store.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Equations.
Context(choices:LoFormalExpr.LoFormalExpr.invalid_choices)(phase:LoFormalExpr.LoFormalExpr.formal_phase)(types:TE.env)(store:Store.t).
Hypothesis Types:forall id typ,List.In(id,typ)fields ->TE.vtyp id types=typ.
Hypothesis Nodes:forall sink body,List.In(@Snode VarOrder.T sink body)type_nodes ->LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase[::]types store sink body.
Theorem actual_control_values:
 Store.acc 86919%num store=[::dangerous_input store && ~~bit3 store] /\
 Store.acc 86729%num store=[:: ~~(dangerous_input store && ~~bit3 store)] /\
 Store.acc 86730%num store=[:: ~~lsb(Store.acc 81774%num store)].
Proof.
 have N86941:=Nodes 86941%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (86856%num)) (@Econst VarOrder.T (Fuint 3) [:: false; true; true])) ltac:(cbn[type_nodes List.In];tauto).
 have[_ E86941]:=dut_add64_node_legacy_value choices phase[::]_ _ 86941%num _ N86941(erefl true).
 rewrite value_binary alu_value_ref alu_value_literal in E86941. cbn[LoFirrtl.type_of_fexpr]in E86941.
 rewrite(Types 86856%num(Fuint 3)ltac:(cbn[fields List.In];tauto))in E86941.
 change(Store.acc 86941%num store=[::eqU(Store.acc 86856%num store)[:: false; true; true]])in E86941.
 have N86940:=Nodes 86940%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (86774%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(cbn[type_nodes List.In];tauto).
 have[_ E86940]:=dut_add64_node_legacy_value choices phase[::]_ _ 86940%num _ N86940(erefl true).
 rewrite value_binary alu_value_ref alu_value_literal in E86940. cbn[LoFirrtl.type_of_fexpr]in E86940.
 rewrite(Types 86774%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in E86940.
 change(Store.acc 86940%num store=[::eqU(Store.acc 86774%num store)[:: false]])in E86940.
 have N86938:=Nodes 86938%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (86941%num)) (@Eref VarOrder.T (86940%num))) ltac:(cbn[type_nodes List.In];tauto).
 have[_ E86938]:=band_value choices phase _ _ 86938%num 86941%num 86940%num ltac:(apply Types;cbn[fields List.In];tauto)ltac:(apply Types;cbn[fields List.In];tauto)N86938.
 rewrite E86941 E86940 in E86938.
 change(Store.acc 86938%num store=[::(eqU(Store.acc 86856%num store)[:: false; true; true] && eqU(Store.acc 86774%num store)[:: false])])in E86938.
 have N86939:=Nodes 86939%num (@Eprim_unop VarOrder.T (Uextr 2 2) (@Eref VarOrder.T (81703%num))) ltac:(cbn[type_nodes List.In];tauto).
 have[_ E86939]:=dut_add64_node_legacy_value choices phase[::]_ _ 86939%num _ N86939(erefl true).
 rewrite value_unary alu_value_ref in E86939.
 change(Store.acc 86939%num store=C.fit(Fuint 1)(extract 2 2(Store.acc 81703%num store)))in E86939.
 rewrite fit_one in E86939.
 change(Store.acc 86939%num store=[::lsb(extract 2 2(Store.acc 81703%num store))])in E86939.
 have N86937:=Nodes 86937%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (86939%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(cbn[type_nodes List.In];tauto).
 have[_ E86937]:=dut_add64_node_legacy_value choices phase[::]_ _ 86937%num _ N86937(erefl true).
 rewrite value_binary alu_value_ref alu_value_literal in E86937. cbn[LoFirrtl.type_of_fexpr]in E86937.
 rewrite(Types 86939%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in E86937.
 rewrite E86939 in E86937.
 change(Store.acc 86937%num store=[::eqU [::lsb(extract 2 2(Store.acc 81703%num store))] [::false]])in E86937.
 have BitEquality:eqU [::lsb(extract 2 2(Store.acc 81703%num store))] [::false] = ~~lsb(extract 2 2(Store.acc 81703%num store)).
 { by case:(lsb(extract 2 2(Store.acc 81703%num store))). }
 rewrite BitEquality in E86937.
 have N86850:=Nodes 86850%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (86938%num)) (@Eref VarOrder.T (86937%num))) ltac:(cbn[type_nodes List.In];tauto).
 have[_ E86850]:=band_value choices phase _ _ 86850%num 86938%num 86937%num ltac:(apply Types;cbn[fields List.In];tauto)ltac:(apply Types;cbn[fields List.In];tauto)N86850.
 rewrite E86938 E86937 in E86850.
 change(Store.acc 86850%num store=[::((eqU(Store.acc 86856%num store)[:: false; true; true] && eqU(Store.acc 86774%num store)[:: false]) && (~~lsb(extract 2 2(Store.acc 81703%num store))))])in E86850.
 have N86910:=Nodes 86910%num (@Eprim_unop VarOrder.T (Uextr 3 3) (@Eref VarOrder.T (81703%num))) ltac:(cbn[type_nodes List.In];tauto).
 have[_ E86910]:=dut_add64_node_legacy_value choices phase[::]_ _ 86910%num _ N86910(erefl true).
 rewrite value_unary alu_value_ref in E86910.
 change(Store.acc 86910%num store=C.fit(Fuint 1)(extract 3 3(Store.acc 81703%num store)))in E86910.
 rewrite fit_one in E86910.
 change(Store.acc 86910%num store=[::lsb(extract 3 3(Store.acc 81703%num store))])in E86910.
 have N86932:=Nodes 86932%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (86744%num)) (@Econst VarOrder.T (Fuint 2) [:: false; false])) ltac:(cbn[type_nodes List.In];tauto).
 have[_ E86932]:=dut_add64_node_legacy_value choices phase[::]_ _ 86932%num _ N86932(erefl true).
 rewrite value_binary alu_value_ref alu_value_literal in E86932. cbn[LoFirrtl.type_of_fexpr]in E86932.
 rewrite(Types 86744%num(Fuint 2)ltac:(cbn[fields List.In];tauto))in E86932.
 change(Store.acc 86932%num store=[::eqU(Store.acc 86744%num store)[:: false; false]])in E86932.
 have N86931:=Nodes 86931%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (86744%num)) (@Econst VarOrder.T (Fuint 2) [:: true; false])) ltac:(cbn[type_nodes List.In];tauto).
 have[_ E86931]:=dut_add64_node_legacy_value choices phase[::]_ _ 86931%num _ N86931(erefl true).
 rewrite value_binary alu_value_ref alu_value_literal in E86931. cbn[LoFirrtl.type_of_fexpr]in E86931.
 rewrite(Types 86744%num(Fuint 2)ltac:(cbn[fields List.In];tauto))in E86931.
 change(Store.acc 86931%num store=[::eqU(Store.acc 86744%num store)[:: true; false]])in E86931.
 have N86930:=Nodes 86930%num (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T (86932%num)) (@Eref VarOrder.T (86931%num))) ltac:(cbn[type_nodes List.In];tauto).
 have[_ E86930]:=dut_add64_node_legacy_value choices phase[::]_ _ 86930%num _ N86930(erefl true).
 rewrite value_binary !alu_value_ref in E86930. cbn[LoFirrtl.type_of_fexpr]in E86930.
 rewrite(Types 86932%num(Fuint 1)ltac:(cbn[fields List.In];tauto))(Types 86931%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in E86930.
 rewrite E86932 E86931 in E86930.
 change(Store.acc 86930%num store=[::(eqU(Store.acc 86744%num store)[:: false; false] || eqU(Store.acc 86744%num store)[:: true; false])])in E86930.
 have N86929:=Nodes 86929%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (86930%num)) (@Eref VarOrder.T (86850%num))) ltac:(cbn[type_nodes List.In];tauto).
 have[_ E86929]:=band_value choices phase _ _ 86929%num 86930%num 86850%num ltac:(apply Types;cbn[fields List.In];tauto)ltac:(apply Types;cbn[fields List.In];tauto)N86929.
 rewrite E86930 E86850 in E86929.
 change(Store.acc 86929%num store=[::((eqU(Store.acc 86744%num store)[:: false; false] || eqU(Store.acc 86744%num store)[:: true; false]) && ((eqU(Store.acc 86856%num store)[:: false; true; true] && eqU(Store.acc 86774%num store)[:: false]) && (~~lsb(extract 2 2(Store.acc 81703%num store)))))])in E86929.
 have N86928:=Nodes 86928%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (86929%num)) (@Eref VarOrder.T (81773%num))) ltac:(cbn[type_nodes List.In];tauto).
 have[_ E86928]:=band_value choices phase _ _ 86928%num 86929%num 81773%num ltac:(apply Types;cbn[fields List.In];tauto)ltac:(apply Types;cbn[fields List.In];tauto)N86928.
 rewrite E86929 in E86928.
 change(Store.acc 86928%num store=[::(((eqU(Store.acc 86744%num store)[:: false; false] || eqU(Store.acc 86744%num store)[:: true; false]) && ((eqU(Store.acc 86856%num store)[:: false; true; true] && eqU(Store.acc 86774%num store)[:: false]) && (~~lsb(extract 2 2(Store.acc 81703%num store))))) && lsb(Store.acc 81773%num store))])in E86928.
 have N86927:=Nodes 86927%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (86910%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(cbn[type_nodes List.In];tauto).
 have[_ E86927]:=dut_add64_node_legacy_value choices phase[::]_ _ 86927%num _ N86927(erefl true).
 rewrite value_binary alu_value_ref alu_value_literal in E86927. cbn[LoFirrtl.type_of_fexpr]in E86927.
 rewrite(Types 86910%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in E86927.
 rewrite E86910 in E86927.
 change(Store.acc 86927%num store=[::eqU [::lsb(extract 3 3(Store.acc 81703%num store))] [::false]])in E86927.
 rewrite eqU_bit_false in E86927.
 have N86919:=Nodes 86919%num (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T (86928%num)) (@Eref VarOrder.T (86927%num))) ltac:(cbn[type_nodes List.In];tauto).
 have[_ E86919]:=band_value choices phase _ _ 86919%num 86928%num 86927%num ltac:(apply Types;cbn[fields List.In];tauto)ltac:(apply Types;cbn[fields List.In];tauto)N86919.
 rewrite E86928 E86927 in E86919.
 change(Store.acc 86919%num store=[::((((eqU(Store.acc 86744%num store)[:: false; false] || eqU(Store.acc 86744%num store)[:: true; false]) && ((eqU(Store.acc 86856%num store)[:: false; true; true] && eqU(Store.acc 86774%num store)[:: false]) && (~~lsb(extract 2 2(Store.acc 81703%num store))))) && lsb(Store.acc 81773%num store)) && (~~lsb(extract 3 3(Store.acc 81703%num store))))])in E86919.
 have N86729:=Nodes 86729%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (86919%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(cbn[type_nodes List.In];tauto).
 have[_ E86729]:=dut_add64_node_legacy_value choices phase[::]_ _ 86729%num _ N86729(erefl true).
 rewrite value_binary alu_value_ref alu_value_literal in E86729. cbn[LoFirrtl.type_of_fexpr]in E86729.
 rewrite(Types 86919%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in E86729.
 rewrite E86919 in E86729.
 change(Store.acc 86729%num store=[::eqU [::((((eqU(Store.acc 86744%num store)[:: false; false] || eqU(Store.acc 86744%num store)[:: true; false]) && ((eqU(Store.acc 86856%num store)[:: false; true; true] && eqU(Store.acc 86774%num store)[:: false]) && (~~lsb(extract 2 2(Store.acc 81703%num store))))) && lsb(Store.acc 81773%num store)) && (~~lsb(extract 3 3(Store.acc 81703%num store))))] [::false]])in E86729.
 rewrite eqU_bit_false in E86729.
 have N86918:=Nodes 86918%num (@Ecast VarOrder.T AsUInt (@Eref VarOrder.T (81774%num))) ltac:(cbn[type_nodes List.In];tauto).
 have[_ E86918]:=dut_add64_node_legacy_value choices phase[::]_ _ 86918%num _ N86918(erefl true).
 change(Store.acc 86918%num store=C.fit(Fuint(sizeof_fgtyp(TE.vtyp 81774%num types)))(Store.acc 81774%num store))in E86918.
 rewrite(Types 81774%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in E86918.
 change(Store.acc 86918%num store=C.fit(Fuint 1)(Store.acc 81774%num store))in E86918.
 rewrite fit_one in E86918.
 change(Store.acc 86918%num store=[::lsb(Store.acc 81774%num store)])in E86918.
 have N86730:=Nodes 86730%num (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T (86918%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(cbn[type_nodes List.In];tauto).
 have[_ E86730]:=dut_add64_node_legacy_value choices phase[::]_ _ 86730%num _ N86730(erefl true).
 rewrite value_binary alu_value_ref alu_value_literal in E86730. cbn[LoFirrtl.type_of_fexpr]in E86730.
 rewrite(Types 86918%num(Fuint 1)ltac:(cbn[fields List.In];tauto))in E86730.
 rewrite E86918 in E86730.
 change(Store.acc 86730%num store=[::eqU [::lsb(Store.acc 81774%num store)] [::false]])in E86730.
 rewrite eqU_bit_false in E86730.
 split;first exact E86919. split;[exact E86729|exact E86730].
Qed.
Theorem actual_protocol_iff:
 protocol store=true <->(lsb(Store.acc 86730%num store)=true ->lsb(Store.acc 86729%num store)=true).
Proof.
 have[_[Predicate Enable]]:=actual_control_values.
 rewrite Predicate Enable. unfold protocol.
 case:(lsb(Store.acc 81774%num store));case:(dangerous_input store);case:(bit3 store);simpl;tauto.
Qed.
End Equations.
