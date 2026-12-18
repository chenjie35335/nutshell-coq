From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutFixed Require Import CheckerRows CheckerWiring ForwardNodes DUTAdd64Cone.
From NutProof Require Import ValueFlowCertificates LoExpressionFacts.
From NutFixed Require Import RFPortJointNoAGates.
From NutFixed Require Import RFPortJointClockPins RFPortJointPageTypes RFPortJointBits.
From NutFixed Require Import RFPortJointEntry RFPortJointClockEX RFPortJointTokenQuietTypes.
From NutFixed Require Import RFPortJointWalkTypes RFPortJointTokenExitFacts.
From NutFixed Require Import RFPortJointWalkBranch RFPortJointWalkSelect.
From NutFixed Require Import RFPortJointWalkFlagTypes RFPortJointWalkActive.
Module RFJointWalkFlagCone.
Import CheckerRows.CheckerRows ForwardNodes RFJointNoAGates.
Lemma m4287:check_node dictionary lo_module_0_stmt_97892.
Proof. vm_compute;reflexivity. Qed.
Lemma m5035:check_node dictionary lo_module_0_stmt_97718.
Proof. vm_compute;reflexivity. Qed.
Lemma m5201:check_node dictionary lo_module_0_stmt_97715.
Proof. vm_compute;reflexivity. Qed.
Lemma m5034:check_node dictionary lo_module_0_stmt_97889.
Proof. vm_compute;reflexivity. Qed.
Lemma m5040:check_node dictionary lo_module_0_stmt_97875.
Proof. vm_compute;reflexivity. Qed.
Lemma m5058:check_node dictionary lo_module_0_stmt_97861.
Proof. vm_compute;reflexivity. Qed.
Lemma m5075:check_node dictionary lo_module_0_stmt_97857.
Proof. vm_compute;reflexivity. Qed.
Lemma m5081:check_node dictionary lo_module_0_stmt_97852.
Proof. vm_compute;reflexivity. Qed.
Lemma m5041:check_node dictionary lo_module_0_stmt_97677.
Proof. vm_compute;reflexivity. Qed.
Lemma m4326:check_node dictionary lo_module_0_stmt_98004.
Proof. vm_compute;reflexivity. Qed.
Lemma m4938:check_node dictionary lo_module_0_stmt_97997.
Proof. vm_compute;reflexivity. Qed.
Lemma m4944:check_node dictionary lo_module_0_stmt_97996.
Proof. vm_compute;reflexivity. Qed.
Lemma m4946:check_node dictionary lo_module_0_stmt_97994.
Proof. vm_compute;reflexivity. Qed.
Lemma m4949:check_node dictionary lo_module_0_stmt_97992.
Proof. vm_compute;reflexivity. Qed.
Lemma m4951:check_node dictionary lo_module_0_stmt_97991.
Proof. vm_compute;reflexivity. Qed.
Lemma m5222:check_node dictionary lo_module_0_stmt_97675.
Proof. vm_compute;reflexivity. Qed.
Lemma m5089:check_node dictionary lo_module_0_stmt_97847.
Proof. vm_compute;reflexivity. Qed.
Lemma m5087:check_node dictionary lo_module_0_stmt_97849.
Proof. vm_compute;reflexivity. Qed.
Lemma m5088:check_node dictionary lo_module_0_stmt_97848.
Proof. vm_compute;reflexivity. Qed.
Lemma m5017:check_node dictionary lo_module_0_stmt_97479.
Proof. vm_compute;reflexivity. Qed.
Lemma m4297:check_node dictionary lo_module_0_stmt_97890.
Proof. vm_compute;reflexivity. Qed.
Lemma m5039:check_node dictionary lo_module_0_stmt_97716.
Proof. vm_compute;reflexivity. Qed.
Lemma m5203:check_node dictionary lo_module_0_stmt_97711.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Section Run.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma t3604:TE.vtyp 3604%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. by left. Qed.
Lemma t3610:TE.vtyp 3610%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 1 right. by left. Qed.
Lemma t3616:TE.vtyp 3616%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 2 right. by left. Qed.
Lemma t3700:TE.vtyp 3700%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 3 right. by left. Qed.
Lemma t4287:TE.vtyp 4287%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 4 right. by left. Qed.
Lemma t4288:TE.vtyp 4288%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 5 right. by left. Qed.
Lemma t4937:TE.vtyp 4937%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 6 right. by left. Qed.
Lemma t4938:TE.vtyp 4938%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 7 right. by left. Qed.
Lemma t4944:TE.vtyp 4944%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 8 right. by left. Qed.
Lemma t4945:TE.vtyp 4945%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 9 right. by left. Qed.
Lemma t4946:TE.vtyp 4946%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 10 right. by left. Qed.
Lemma t4948:TE.vtyp 4948%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 11 right. by left. Qed.
Lemma t4949:TE.vtyp 4949%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 12 right. by left. Qed.
Lemma t4951:TE.vtyp 4951%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 13 right. by left. Qed.
Lemma t5034:TE.vtyp 5034%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 14 right. by left. Qed.
Lemma t5035:TE.vtyp 5035%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 15 right. by left. Qed.
Lemma t5040:TE.vtyp 5040%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 16 right. by left. Qed.
Lemma t5041:TE.vtyp 5041%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 17 right. by left. Qed.
Lemma t5058:TE.vtyp 5058%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 18 right. by left. Qed.
Lemma t5075:TE.vtyp 5075%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 19 right. by left. Qed.
Lemma t5081:TE.vtyp 5081%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 20 right. by left. Qed.
Lemma t5087:TE.vtyp 5087%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 21 right. by left. Qed.
Lemma t5088:TE.vtyp 5088%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 22 right. by left. Qed.
Lemma t5089:TE.vtyp 5089%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 23 right. by left. Qed.
Lemma t5201:TE.vtyp 5201%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 24 right. by left. Qed.
Lemma t5222:TE.vtyp 5222%num te=Fuint 1.
Proof. apply (RFJointWalkFlagTypes.typed snap). unfold RFJointWalkFlagTypes.targets. do 25 right. by left. Qed.
Theorem blocked :
 size (Store.acc 4298%num s)=3 -> Store.acc 4298%num s<>zeros 3 ->
 Store.acc 4326%num s=[::false].
Proof.
 have [_ E4326]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4326)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref ?T.value_literal in E4326. cbn [LoFirrtl.type_of_fexpr] in E4326.
 rewrite t4938 t4937 in E4326.
 have [_ E4938]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4938)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref ?T.value_literal in E4938. cbn [LoFirrtl.type_of_fexpr] in E4938.
 rewrite t4944 t3610 in E4938.
 have [_ E4944]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4944)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref ?T.value_literal in E4944. cbn [LoFirrtl.type_of_fexpr] in E4944.
 rewrite t4946 t4945 in E4944.
 have [_ E4946]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4946)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref ?T.value_literal in E4946. cbn [LoFirrtl.type_of_fexpr] in E4946.
 rewrite t4949 t4948 in E4946.
 have [_ E4949]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4949)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref ?T.value_literal in E4949. cbn [LoFirrtl.type_of_fexpr] in E4949.
 rewrite t3616 t4951 in E4949.
 have [_ E4951]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4951)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref ?T.value_literal in E4951. cbn [LoFirrtl.type_of_fexpr] in E4951.
 rewrite (RFJointWalkActive.t4298 snap) in E4951.
 have D:Store.acc 4951%num s=[::false] \/ size (Store.acc 4298%num s)<>3 \/ Store.acc 4298%num s=zeros 3.
 { rewrite E4951. case:(Store.acc 4298%num s)=>[|a [|b [|c [|d tail]]]];
    try solve [right;left;discriminate].
   by destruct a,b,c;try solve [left;reflexivity|right;right;reflexivity]. }
 move=> W H. case:D=>[D|[D|D]]; [|by case:(D W)|by case:(H D)].
 rewrite E4326 E4938 E4944 E4946 E4949 D RFJointWalkBranch.zero_right.
 by rewrite !RFJointClockEX.off.
Qed.
Theorem idle :
 Store.acc 4298%num s=zeros 3 -> C.fit (Fuint 3) (Store.acc 4297%num s)<>zeros 3 ->
 Store.acc 4287%num s=[::false].
Proof.
 move=> Zero.
 have [_ E5017]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5017)) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !T.value_ref ?T.value_literal in E5017. cbn [LoFirrtl.type_of_fexpr] in E5017.
 rewrite (RFJointWalkActive.t4298 snap) in E5017.
 have [_ E4297]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4297)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E4297. cbn [LoFirrtl.type_of_fexpr] in E4297.
 rewrite (RFJointWalkActive.t5039 snap) (RFJointWalkActive.t5038 snap) in E4297.
 have [_ E5039]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5039)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5039. cbn [LoFirrtl.type_of_fexpr] in E5039.
 rewrite (RFJointWalkActive.t5203 snap) in E5039.
 have [_ E5203]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5203)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5203. cbn [LoFirrtl.type_of_fexpr] in E5203.
 rewrite (RFJointWalkActive.t4298 snap) in E5203.
 have [_ E4287]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4287)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E4287. cbn [LoFirrtl.type_of_fexpr] in E4287.
 rewrite t5035 t5034 in E4287.
 have [_ E5035]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5035)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5035. cbn [LoFirrtl.type_of_fexpr] in E5035.
 rewrite t5201 in E5035.
 have [_ E5201]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5201)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5201. cbn [LoFirrtl.type_of_fexpr] in E5201.
 rewrite t5041 in E5201.
 rewrite E4297 E5039 E5203 E4287 E5035 E5201 E5017 Zero.
 case:(is_zero (Store.acc 5199%num s));last by move=> _.
 case:(is_zero (Store.acc 5204%num s));last by move=> _.
 move=> H. exfalso. exact (H Logic.eq_refl).
Qed.
Theorem stale :
 Store.acc 4288%num s=[::false] -> is_zero (Store.acc 5222%num s)=true ->
 Store.acc 4287%num s=[::false].
Proof.
 move=> Off Silent.
 have [_ E4287]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m4287)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E4287. cbn [LoFirrtl.type_of_fexpr] in E4287.
 rewrite t5035 t5034 in E4287.
 have [_ E5035]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5035)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5035. cbn [LoFirrtl.type_of_fexpr] in E5035.
 rewrite t5201 in E5035.
 have [_ E5201]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5201)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5201. cbn [LoFirrtl.type_of_fexpr] in E5201.
 rewrite t5041 in E5201.
 have [_ E5034]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5034)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5034. cbn [LoFirrtl.type_of_fexpr] in E5034.
 rewrite t5041 t5040 in E5034.
 have [_ E5040]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5040)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5040. cbn [LoFirrtl.type_of_fexpr] in E5040.
 rewrite t5041 t5058 in E5040.
 have [_ E5058]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5058)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5058. cbn [LoFirrtl.type_of_fexpr] in E5058.
 rewrite t5041 t5075 in E5058.
 have [_ E5075]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5075)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5075. cbn [LoFirrtl.type_of_fexpr] in E5075.
 rewrite t5081 t5041 in E5075.
 have [_ E5081]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5081)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5081. cbn [LoFirrtl.type_of_fexpr] in E5081.
 rewrite t5041 in E5081.
 have [_ E5041]:=T.node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5041)) Logic.eq_refl.
 rewrite T.value_mux !T.value_ref ?T.value_literal in E5041. cbn [LoFirrtl.type_of_fexpr] in E5041.
 rewrite t4288 in E5041.
 have B5041:Store.acc 5041%num s=[::false].
 { rewrite E5041 Off Silent. reflexivity. }
 have B5081:Store.acc 5081%num s=[::false].
 { rewrite E5081 B5041. by case:(is_zero (Store.acc 5087%num s)). }
 have B5075:Store.acc 5075%num s=[::false].
 { rewrite E5075 B5081 B5041. by case:(is_zero (Store.acc 5082%num s)). }
 have B5058:Store.acc 5058%num s=[::false].
 { rewrite E5058 B5041 B5075. by case:(is_zero (Store.acc 5076%num s)). }
 have B5040:Store.acc 5040%num s=[::false].
 { rewrite E5040 B5041 B5058. by case:(is_zero (Store.acc 5059%num s)). }
 have B5034:Store.acc 5034%num s=[::false].
 { rewrite E5034 B5041 B5040. by case:(is_zero (Store.acc 5042%num s)). }
 have B5201:Store.acc 5201%num s=[::false].
 { rewrite E5201 B5041. by case:(is_zero (Store.acc 5204%num s)). }
 have B5035:Store.acc 5035%num s=[::false].
 { rewrite E5035 B5201. by case:(is_zero (Store.acc 5199%num s)). }
 have B4287:Store.acc 4287%num s=[::false].
 { rewrite E4287 B5035 B5034. by case:(is_zero (Store.acc 5017%num s)). }
 exact B4287.
Qed.
End Run.
Print Assumptions blocked.
Print Assumptions idle.
Print Assumptions stale.
End RFJointWalkFlagCone.
