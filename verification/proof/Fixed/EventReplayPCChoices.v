From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
 LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoEvalInputs LoRunPrefixSamples ParameterizedRFTransitionCone.
From NutProof Require Import DecoderMaskProjection LoExpressionFacts.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic TLBExecution CheckerRows CheckerRowsExact
 CheckerSnapshot CheckerWiring CheckerRoutes RFPortRun RFPortObservation RFPortJointMode RFPortJointWindow
 ActualEdgeSnapshot CSRPortResetWarm RFPortJointActive EventPortCommit CSRPortResetFacts
 CSRPortPCResolved77 CSRPortPCResolvedViews CSRPortPCPulse CommitPCContract RFPortJointPC EventReplayPacket.
From NutFixed Require Import EventReplayPCISA PCPortReference CSRPortPCTrapReference CSRPortPCTrapMath
 CSRPortPCDestination ForwardNodes RFPortJointBits CSRPortModeTime CSRPortEventTrace EventPortCommit
 CSRPortMisaHistory CSRPortMisaStep CSRPortIRQPorts CSRPortTrapDestination CSRPortTrapXL CSRPortData
 FixedCSRXLen EventPortSources CSRPortPCClock CSRPortCursorBase RFPortStorage DUTIssuePCBindings.
Module EventReplayPCStride.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m19533:check_node dictionary lo_module_0_stmt_85327.
Proof. vm_compute;reflexivity. Qed.
Lemma m19534:check_node dictionary lo_module_0_stmt_85326.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp dictionary.
Lemma equal a:size a= 2 ->
 C.fit (Fuint 1) (LoFirrtl.ebinop_op (Bcomp Beq) (Fuint 2) (Fuint 2) a [::true;true])=
 [::a==[::true;true]].
Proof. destruct a as [|a [|b [|c tl]]];try discriminate;by destruct a,b. Qed.
Lemma size_bit {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let s:=C.current_values st in
 is_zero (Store.acc 19533%num s)=(extract 1 0 (Store.acc 19145%num s)!=[::true;true]).
Proof.
 move=> s.
 have [T [A W]]:=RFJointBits.raw snap 19534%num 19145%num 1 0 m19534.
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m19533)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in E. cbn [L.type_of_fexpr] in E.
 rewrite T A (equal _ W) in E. unfold s. rewrite E. by case:(_==_).
Qed.
End EventReplayPCStride.
Module EventReplayPCMux.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CSRPortData.CSRPortData.

Definition loc:=[::37863;37903;38012;38056;38096;38100;38112;38118;38122;38132;38138;38142;38152;38158;38162;38172;38178;38182;38192;38198;38202;38212;48132;48149;48163;48179;48226;48234;48278;48286;59485;59492;59754;59761;85317;85318;85319;85320;85321;85322;85323;85324;85325].
Definition ops:=[::lo_module_0_stmt_37863;lo_module_0_stmt_37903;lo_module_0_stmt_38012;lo_module_0_stmt_38056;lo_module_0_stmt_38096;lo_module_0_stmt_38100;lo_module_0_stmt_38112;lo_module_0_stmt_38118;lo_module_0_stmt_38122;lo_module_0_stmt_38132;lo_module_0_stmt_38138;lo_module_0_stmt_38142;lo_module_0_stmt_38152;lo_module_0_stmt_38158;lo_module_0_stmt_38162;lo_module_0_stmt_38172;lo_module_0_stmt_38178;lo_module_0_stmt_38182;lo_module_0_stmt_38192;lo_module_0_stmt_38198;lo_module_0_stmt_38202;lo_module_0_stmt_38212;lo_module_0_stmt_48132;lo_module_0_stmt_48149;lo_module_0_stmt_48163;lo_module_0_stmt_48179;lo_module_0_stmt_48226;lo_module_0_stmt_48234;lo_module_0_stmt_48278;lo_module_0_stmt_48286;lo_module_0_stmt_59485;lo_module_0_stmt_59492;lo_module_0_stmt_59754;lo_module_0_stmt_59761;lo_module_0_stmt_85317;lo_module_0_stmt_85318;lo_module_0_stmt_85319;lo_module_0_stmt_85320;lo_module_0_stmt_85321;lo_module_0_stmt_85322;lo_module_0_stmt_85323;lo_module_0_stmt_85324;lo_module_0_stmt_85325].
Lemma positions_ok : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) loc = ops.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds_ok : let n:=size lo_module_0_stmts in all (fun i=>i<n) loc.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member st : List.In st ops -> List.In st lo_module_0_stmts.
Proof.
 rewrite -positions_ok. apply (selected_nth_member (@Sskip VarOrder.T) _ loc).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds_ok H).
Qed.

Import CSRPortPCDestination.CSRPortPCDestination.
Definition moves k:=match k with Here=>false | _=>true end.
Section Snapshot.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Definition carries (e:fexpr VarOrder.T) k:=
 LoFirrtl.type_of_fexpr e te=Fuint 1 /\ C.value e s te=[::moves k].
Lemma lit k:carries (@Econst VarOrder.T (Fuint 1) [::moves k]) k.
Proof. by destruct k;split. Qed.
Lemma mux n c a b p q:
 List.In (@Snode VarOrder.T n (@Emux VarOrder.T (@Eref VarOrder.T c) a b)) ops ->
 LoFormalExpr.LoFormalExpr.invalid_free (@Emux VarOrder.T (@Eref VarOrder.T c) a b)=true ->
 carries a p -> carries b q -> carries (@Eref VarOrder.T n) (choose s c p q).
Proof.
 move=> Present Free [A X] [B Y].
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ Present)) Free.
 rewrite value_mux value_ref X Y in V.
 change (TE.vtyp n te=LoFirrtl.type_of_fexpr (@Emux VarOrder.T (@Eref VarOrder.T c) a b) te) in T.
 cbn [LoFirrtl.type_of_fexpr] in T,V. rewrite A B in T V.
 split;first exact T. rewrite value_ref V /choose.
 by case:(is_zero (Store.acc c s));case:(moves p);case:(moves q).
Qed.
Theorem selected:
 is_zero (Store.acc 11610%num s)=false ->
 is_zero (Store.acc 19315%num s)=true ->
 is_zero (Store.acc 19530%num s)=moves (route s).
Proof.
 move=> Live Clean.
 pose dag65262:=choose s 65265%num Offset Here.
 have H65262:carries (@Eref VarOrder.T 65262%num) dag65262:=mux 65262%num 65265%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Econst VarOrder.T (Fuint 1) [:: false]) Offset Here ltac:(do 0 right;by left) Logic.eq_refl (lit Offset) (lit Here).
 pose dag65111:=choose s 65191%num dag65262 Here.
 have H65111:carries (@Eref VarOrder.T 65111%num) dag65111:=mux 65111%num 65191%num (@Eref VarOrder.T (65262%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) dag65262 Here ltac:(do 1 right;by left) Logic.eq_refl H65262 (lit Here).
 pose dag65112:=choose s 65116%num Indirect dag65111.
 have H65112:carries (@Eref VarOrder.T 65112%num) dag65112:=mux 65112%num 65116%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (65111%num)) Indirect dag65111 ltac:(do 2 right;by left) Logic.eq_refl (lit Indirect) H65111.
 pose dag65019:=choose s 65038%num dag65112 dag65111.
 have H65019:carries (@Eref VarOrder.T 65019%num) dag65019:=mux 65019%num 65038%num (@Eref VarOrder.T (65112%num)) (@Eref VarOrder.T (65111%num)) dag65112 dag65111 ltac:(do 3 right;by left) Logic.eq_refl H65112 H65111.
 pose dag65031:=choose s 65032%num Offset dag65019.
 have H65031:carries (@Eref VarOrder.T 65031%num) dag65031:=mux 65031%num 65032%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (65019%num)) Offset dag65019 ltac:(do 4 right;by left) Logic.eq_refl (lit Offset) H65019.
 pose dag65020:=choose s 65028%num dag65031 dag65019.
 have H65020:carries (@Eref VarOrder.T 65020%num) dag65020:=mux 65020%num 65028%num (@Eref VarOrder.T (65031%num)) (@Eref VarOrder.T (65019%num)) dag65031 dag65019 ltac:(do 5 right;by left) Logic.eq_refl H65031 H65019.
 pose dag64993:=choose s 65014%num dag65020 dag65019.
 have H64993:carries (@Eref VarOrder.T 64993%num) dag64993:=mux 64993%num 65014%num (@Eref VarOrder.T (65020%num)) (@Eref VarOrder.T (65019%num)) dag65020 dag65019 ltac:(do 6 right;by left) Logic.eq_refl H65020 H65019.
 pose dag65007:=choose s 65008%num Offset dag64993.
 have H65007:carries (@Eref VarOrder.T 65007%num) dag65007:=mux 65007%num 65008%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (64993%num)) Offset dag64993 ltac:(do 7 right;by left) Logic.eq_refl (lit Offset) H64993.
 pose dag64994:=choose s 65004%num dag65007 dag64993.
 have H64994:carries (@Eref VarOrder.T 64994%num) dag64994:=mux 64994%num 65004%num (@Eref VarOrder.T (65007%num)) (@Eref VarOrder.T (64993%num)) dag65007 dag64993 ltac:(do 8 right;by left) Logic.eq_refl H65007 H64993.
 pose dag64967:=choose s 64988%num dag64994 dag64993.
 have H64967:carries (@Eref VarOrder.T 64967%num) dag64967:=mux 64967%num 64988%num (@Eref VarOrder.T (64994%num)) (@Eref VarOrder.T (64993%num)) dag64994 dag64993 ltac:(do 9 right;by left) Logic.eq_refl H64994 H64993.
 pose dag64981:=choose s 64982%num Offset dag64967.
 have H64981:carries (@Eref VarOrder.T 64981%num) dag64981:=mux 64981%num 64982%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (64967%num)) Offset dag64967 ltac:(do 10 right;by left) Logic.eq_refl (lit Offset) H64967.
 pose dag64968:=choose s 64978%num dag64981 dag64967.
 have H64968:carries (@Eref VarOrder.T 64968%num) dag64968:=mux 64968%num 64978%num (@Eref VarOrder.T (64981%num)) (@Eref VarOrder.T (64967%num)) dag64981 dag64967 ltac:(do 11 right;by left) Logic.eq_refl H64981 H64967.
 pose dag64941:=choose s 64962%num dag64968 dag64967.
 have H64941:carries (@Eref VarOrder.T 64941%num) dag64941:=mux 64941%num 64962%num (@Eref VarOrder.T (64968%num)) (@Eref VarOrder.T (64967%num)) dag64968 dag64967 ltac:(do 12 right;by left) Logic.eq_refl H64968 H64967.
 pose dag64955:=choose s 64956%num Offset dag64941.
 have H64955:carries (@Eref VarOrder.T 64955%num) dag64955:=mux 64955%num 64956%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (64941%num)) Offset dag64941 ltac:(do 13 right;by left) Logic.eq_refl (lit Offset) H64941.
 pose dag64942:=choose s 64952%num dag64955 dag64941.
 have H64942:carries (@Eref VarOrder.T 64942%num) dag64942:=mux 64942%num 64952%num (@Eref VarOrder.T (64955%num)) (@Eref VarOrder.T (64941%num)) dag64955 dag64941 ltac:(do 14 right;by left) Logic.eq_refl H64955 H64941.
 pose dag64915:=choose s 64936%num dag64942 dag64941.
 have H64915:carries (@Eref VarOrder.T 64915%num) dag64915:=mux 64915%num 64936%num (@Eref VarOrder.T (64942%num)) (@Eref VarOrder.T (64941%num)) dag64942 dag64941 ltac:(do 15 right;by left) Logic.eq_refl H64942 H64941.
 pose dag64929:=choose s 64930%num Offset dag64915.
 have H64929:carries (@Eref VarOrder.T 64929%num) dag64929:=mux 64929%num 64930%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (64915%num)) Offset dag64915 ltac:(do 16 right;by left) Logic.eq_refl (lit Offset) H64915.
 pose dag64916:=choose s 64926%num dag64929 dag64915.
 have H64916:carries (@Eref VarOrder.T 64916%num) dag64916:=mux 64916%num 64926%num (@Eref VarOrder.T (64929%num)) (@Eref VarOrder.T (64915%num)) dag64929 dag64915 ltac:(do 17 right;by left) Logic.eq_refl H64929 H64915.
 pose dag64889:=choose s 64910%num dag64916 dag64915.
 have H64889:carries (@Eref VarOrder.T 64889%num) dag64889:=mux 64889%num 64910%num (@Eref VarOrder.T (64916%num)) (@Eref VarOrder.T (64915%num)) dag64916 dag64915 ltac:(do 18 right;by left) Logic.eq_refl H64916 H64915.
 pose dag64903:=choose s 64904%num Offset dag64889.
 have H64903:carries (@Eref VarOrder.T 64903%num) dag64903:=mux 64903%num 64904%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (64889%num)) Offset dag64889 ltac:(do 19 right;by left) Logic.eq_refl (lit Offset) H64889.
 pose dag64890:=choose s 64900%num dag64903 dag64889.
 have H64890:carries (@Eref VarOrder.T 64890%num) dag64890:=mux 64890%num 64900%num (@Eref VarOrder.T (64903%num)) (@Eref VarOrder.T (64889%num)) dag64903 dag64889 ltac:(do 20 right;by left) Logic.eq_refl H64903 H64889.
 pose dag56276:=choose s 64884%num dag64890 dag64889.
 have H56276:carries (@Eref VarOrder.T 56276%num) dag56276:=mux 56276%num 64884%num (@Eref VarOrder.T (64890%num)) (@Eref VarOrder.T (64889%num)) dag64890 dag64889 ltac:(do 21 right;by left) Logic.eq_refl H64890 H64889.
 pose dag56260:=choose s 56275%num Offset dag56276.
 have H56260:carries (@Eref VarOrder.T 56260%num) dag56260:=mux 56260%num 56275%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (56276%num)) Offset dag56276 ltac:(do 22 right;by left) Logic.eq_refl (lit Offset) H56276.
 pose dag56242:=choose s 56254%num Offset dag56260.
 have H56242:carries (@Eref VarOrder.T 56242%num) dag56242:=mux 56242%num 56254%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (56260%num)) Offset dag56260 ltac:(do 23 right;by left) Logic.eq_refl (lit Offset) H56260.
 pose dag56225:=choose s 56241%num Jump dag56242.
 have H56225:carries (@Eref VarOrder.T 56225%num) dag56225:=mux 56225%num 56241%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (56242%num)) Jump dag56242 ltac:(do 24 right;by left) Logic.eq_refl (lit Jump) H56242.
 pose dag56164:=choose s 56219%num Call dag56225.
 have H56164:carries (@Eref VarOrder.T 56164%num) dag56164:=mux 56164%num 56219%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (56225%num)) Call dag56225 ltac:(do 25 right;by left) Logic.eq_refl (lit Call) H56225.
 pose dag56165:=choose s 56178%num Offset dag56164.
 have H56165:carries (@Eref VarOrder.T 56165%num) dag56165:=mux 56165%num 56178%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (56164%num)) Offset dag56164 ltac:(do 26 right;by left) Logic.eq_refl (lit Offset) H56164.
 pose dag56107:=choose s 56163%num dag56165 dag56164.
 have H56107:carries (@Eref VarOrder.T 56107%num) dag56107:=mux 56107%num 56163%num (@Eref VarOrder.T (56165%num)) (@Eref VarOrder.T (56164%num)) dag56165 dag56164 ltac:(do 27 right;by left) Logic.eq_refl H56165 H56164.
 pose dag56108:=choose s 56121%num Offset dag56107.
 have H56108:carries (@Eref VarOrder.T 56108%num) dag56108:=mux 56108%num 56121%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (56107%num)) Offset dag56107 ltac:(do 28 right;by left) Logic.eq_refl (lit Offset) H56107.
 pose dag45345:=choose s 56106%num dag56108 dag56107.
 have H45345:carries (@Eref VarOrder.T 45345%num) dag45345:=mux 45345%num 56106%num (@Eref VarOrder.T (56108%num)) (@Eref VarOrder.T (56107%num)) dag56108 dag56107 ltac:(do 29 right;by left) Logic.eq_refl H56108 H56107.
 pose dag45346:=choose s 45354%num dag45345 Supervisor.
 have H45346:carries (@Eref VarOrder.T 45346%num) dag45346:=mux 45346%num 45354%num (@Eref VarOrder.T (45345%num)) (@Econst VarOrder.T (Fuint 1) [:: true]) dag45345 Supervisor ltac:(do 30 right;by left) Logic.eq_refl H45345 (lit Supervisor).
 pose dag45116:=choose s 45344%num dag45346 dag45345.
 have H45116:carries (@Eref VarOrder.T 45116%num) dag45116:=mux 45116%num 45344%num (@Eref VarOrder.T (45346%num)) (@Eref VarOrder.T (45345%num)) dag45346 dag45345 ltac:(do 31 right;by left) Logic.eq_refl H45346 H45345.
 pose dag45117:=choose s 45128%num Machine dag45116.
 have H45117:carries (@Eref VarOrder.T 45117%num) dag45117:=mux 45117%num 45128%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (45116%num)) Machine dag45116 ltac:(do 32 right;by left) Logic.eq_refl (lit Machine) H45116.
 pose dag19538:=route s.
 have H19538:carries (@Eref VarOrder.T 19538%num) dag19538:=mux 19538%num 45115%num (@Eref VarOrder.T (45117%num)) (@Eref VarOrder.T (45116%num)) dag45117 dag45116 ltac:(do 33 right;by left) Logic.eq_refl H45117 H45116.
 pose dag19543:=choose s 19455%num Offset dag19538.
 have H19543:carries (@Eref VarOrder.T 19543%num) dag19543:=mux 19543%num 19455%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (19538%num)) Offset dag19538 ltac:(do 34 right;by left) Logic.eq_refl (lit Offset) H19538.
 pose dag19541:=choose s 19449%num Offset dag19543.
 have H19541:carries (@Eref VarOrder.T 19541%num) dag19541:=mux 19541%num 19449%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (19543%num)) Offset dag19543 ltac:(do 35 right;by left) Logic.eq_refl (lit Offset) H19543.
 pose dag19542:=choose s 19334%num Offset dag19538.
 have H19542:carries (@Eref VarOrder.T 19542%num) dag19542:=mux 19542%num 19334%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (19538%num)) Offset dag19538 ltac:(do 36 right;by left) Logic.eq_refl (lit Offset) H19538.
 pose dag19540:=choose s 19328%num Offset dag19542.
 have H19540:carries (@Eref VarOrder.T 19540%num) dag19540:=mux 19540%num 19328%num (@Econst VarOrder.T (Fuint 1) [:: true]) (@Eref VarOrder.T (19542%num)) Offset dag19542 ltac:(do 37 right;by left) Logic.eq_refl (lit Offset) H19542.
 pose dag19539:=choose s 19320%num dag19541 dag19540.
 have H19539:carries (@Eref VarOrder.T 19539%num) dag19539:=mux 19539%num 19320%num (@Eref VarOrder.T (19541%num)) (@Eref VarOrder.T (19540%num)) dag19541 dag19540 ltac:(do 38 right;by left) Logic.eq_refl H19541 H19540.
 pose dag19537:=choose s 19315%num dag19539 dag19538.
 have H19537:carries (@Eref VarOrder.T 19537%num) dag19537:=mux 19537%num 19315%num (@Eref VarOrder.T (19539%num)) (@Eref VarOrder.T (19538%num)) dag19539 dag19538 ltac:(do 39 right;by left) Logic.eq_refl H19539 H19538.
 pose dag19536:=choose s 11610%num dag19537 Here.
 have H19536:carries (@Eref VarOrder.T 19536%num) dag19536:=mux 19536%num 11610%num (@Eref VarOrder.T (19537%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) dag19537 Here ltac:(do 40 right;by left) Logic.eq_refl H19537 (lit Here).
 have [T36 V36]:=H19536.
 pose exc:=choose s 19320%num
  (choose s 19449%num Offset (choose s 19455%num Offset (route s)))
  (choose s 19328%num Offset (choose s 19334%num Offset (route s))).
 change (TE.vtyp 19536%num te=Fuint 1) in T36.
 change (Store.acc 19536%num s=
  [::moves (choose s 11610%num (choose s 19315%num exc (route s)) Here)]) in V36.
 have U:Store.acc 19536%num s=[::moves (route s)].
 { rewrite V36. rewrite /choose Live Clean. reflexivity. }
 have [T35 V35]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
   (member lo_module_0_stmt_85324 ltac:(do 41 right;by left))) Logic.eq_refl.
 rewrite value_ref in V35. cbn [LoFirrtl.type_of_fexpr] in T35,V35.
 rewrite T36 in T35 V35.
 have [T30 V30]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _
   (member lo_module_0_stmt_85325 ltac:(do 42 right;by left))) Logic.eq_refl.
 change (TE.vtyp 19535%num te=Fuint 1) in T35.
 rewrite value_binary value_ref value_literal in V30.
 cbn [LoFirrtl.type_of_fexpr] in V30. rewrite T35 in V30.
 by rewrite V30 V35 U;case:(moves (route s)).
Qed.
End Snapshot.
End EventReplayPCMux.
Module EventReplayPCChoices.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 LoRunPrefixSamples.LoRunPrefixSamples ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortPCDestination.CSRPortPCDestination CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts C.pending C.type_env C.reg_ids S.table S.base TE.vtyp R.eval_module.
Local Notation fit:=(C.fit (Fuint 64)).
Local Notation boot:=PCPortReference.PCPortReference.boot.
Local Notation saved:=EventReplayPacket.reference.
Definition stride s:=if extract 1 0 (Store.acc 19145%num s)!=[::true;true]
 then [::false;true;false] else [::false;false;true].
Definition entry s:=CSRPortPCTrapMath.CSRPortPCTrapMath.stripped
 (CSRPortPCTrapReference.CSRPortPCTrapReference.reference s).
Definition advance s pc:=
 if is_zero (Store.acc 11610%num s) then fit pc else
 if is_zero (Store.acc 19315%num s) then
 if EventReplayPCMux.moves (route s) then fit (value s (route s)) else
 fit (LoFirrtl.addB_ext (fit pc) (stride s))
 else entry s.
Fixpoint history stores:=if stores is x::past then
 if is_zero (Store.acc 10444%num x) then advance x (history past) else boot
 else boot.
Fixpoint captured (past:seq Store.t):bits:=match past with
 |[::]=>zeros 39
 |t::older=>if is_zero (Store.acc 8924%num t) then captured older else C.fit (Fuint 39) (Store.acc 8977%num t)
 end.
Definition observed past:=fit (CommitPCContract.CommitPCContract.pc_sign_extension39 (captured past)).
Definition agrees stores:=match stores with
 |u::w::x::past=>observed past=fit (history (w::x::past))
 |_=>True end.
Lemma next {choices phase states state te} (snap:S.snapshot choices phase states state te) pc:
 let y:=C.current_values state in (active y 11610%num=true->FixedCSRXLen.FixedCSRXLen.rv64 y) ->
 PCPortReference.PCPortReference.retire pc y=advance y pc.
Proof.
 move=> y Warm. rewrite /PCPortReference.PCPortReference.retire /advance.
 case L:(is_zero (Store.acc 11610%num y));first reflexivity.
 case T:(is_zero (Store.acc 19315%num y)).
 - rewrite (EventReplayPCMux.selected snap L T) (CSRPortPCDestination.CSRPortPCDestination.actual snap)
    /PCPortReference.PCPortReference.sequential /PCPortReference.PCPortReference.inc
    (EventReplayPCStride.size_bit snap). reflexivity.
 have Live:active y 11610%num=true:=negbT L.
 have D:=CSRPortTrapDestination.CSRPortTrapDestination.actual snap (Warm Live) Live (negbT T).
 exact (CSRPortPCTrapReference.CSRPortPCTrapReference.computed snap D).
Qed.
Section Run.
Variables (choices:F.invalid_choices) (inputs:seq (VarOrder.T*seq bits)) (result:C.execution).
Hypothesis Run:generated_lo_run choices inputs=Some result.
Variable initial:C.circuit_state.
Hypothesis Init:ProtocolRun.initial_run choices inputs initial.
Import DUTIssuePCBindings.DUTIssuePCBindings.
Lemma issued past:forall xs prev ph i states (v:edge_view choices ph prev i states),
 RFObservation.logged choices initial xs prev past ->
 EventReplayPacket.issue_pc (lane_store v) past=captured past.
Proof.
 induction past as [|x past IH];move=> xs prev ph i states v Log.
 - have Nil:=RFJointActive.nil_log _ _ _ _ Log. subst prev.
   have [z [At [_ Zero]]]:=RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num)
    [::] [::] _ _ _ _ _ _ _ _ _ nutcore_top_lookup pc_decl_split pc_decl_after pc_pending_frame Init.
   have C0:=lane_current_carry v _ _ _ _ _ _ At pc_decl_split pc_decl_after pc_pending_frame.
   cbn [EventReplayPacket.issue_pc captured]. by rewrite C0 Zero.
 have [p [prev0 [j [w [Old [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log. subst x.
 cbn [EventReplayPacket.issue_pc captured].
 case E:(is_zero (Store.acc 8924%num (lane_store w)));last reflexivity.
 exact (IH _ _ _ _ _ w Old).
Qed.
Lemma path past:forall xs states rest u,RFObservation.logged choices initial xs states past ->
 samples inputs=cat xs rest ->past<>[::] ->saved u past=history past.
Proof.
 induction past as [|y past IH];first by move=> xs states rest u _ _ N;case:N.
 move=> xs states rest u Log Whole _.
 have [p [prev [i [v [Old [Y [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 subst y. have Snap:=RFStorage.snapshot v.
 have Cut:samples inputs=cat p (i::rest) by rewrite Whole Full cat_rcons.
 have [_ [_ High]]:=CSRPortModeTime.CSRPortModeTime.timing _ _ _ _ _ _ Run Cut.
 have Trace:=CSRPortEventTrace.CSRPortEventTrace.execution _ _ _ _ _ Old.
 have Warm:active (lane_store v) 11610%num=true ->FixedCSRXLen.FixedCSRXLen.rv64 (lane_store v).
 { move=> Live. destruct p as [|first tail].
   - have Nil:prev=initial.
     { unfold ProtocolRun.execute in Trace. cbn [R.execute_samples] in Trace. by injection Trace. }
     rewrite Nil in EX.
     have Off:=proj1 (proj2 (CSRPortResetWarm.CSRPortResetWarm.startup _ _ _ Init) i _ EX).
     have Fire:=EventPortCommit.EventPortCommit.from_reference Snap (negbTE Live).
     by rewrite (Off _ (S.root Snap)) in Fire.
   have Prev:=CSRPortMisaHistory.CSRPortMisaHistory.prefix _ _ _ first tail _ Init High Trace.
   have Hist:=proj2 (CSRPortMisaHistory.CSRPortMisaHistory.keep _ _ _ _ _ Prev EX) _ (S.root Snap).
   by rewrite /FixedCSRXLen.FixedCSRXLen.rv64 /lane_store Hist. }
 cbn [EventReplayPacket.reference history].
 case R0:(is_zero (Store.acc 10444%num (lane_store v)));last reflexivity.
 rewrite (next Snap _ Warm).
 have Non:past<>[::].
 { move=> Empty. subst past. have Nil:p=[::] by inversion Old.
   have High0:=CSRPortPCClock.CSRPortPCClock.reset v _ _ _ _ Run Cut EX.
   have First:(size p==0)=true by rewrite Nil.
   rewrite First in High0.
   unfold lane_store in R0,High0.
   by rewrite (path_value Snap _ _ _ _ CSRPortCursorBase.CSRPortCursorBase.master) High0 in R0. }
 by rewrite (IH _ _ _ _ Old Cut Non).
Qed.
Lemma observation stores:RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 (EventReplayPCISA.agrees stores <->agrees stores).
Proof.
 move=> Log. destruct stores as [|u [|w [|x past]]];try reflexivity.
 have [p [prev [i [v [Old [U [Full EX]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have Cut:samples inputs=cat p [::i] by rewrite Full cats1.
 change (EventReplayPCISA.produced x past=fit (saved u (w::x::past)) <-> agrees (u::w::x::past)).
 have [p1 [s0 [j [wv [LogX [_ _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Old.
 have [pre [prev0 [j0 [xv [Earlier [X _]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ LogX.
 rewrite (path _ _ _ _ _ Old Cut ltac:(discriminate)).
 subst x. unfold EventReplayPCISA.produced. rewrite (issued _ _ _ _ _ _ xv Earlier). reflexivity.
Qed.
End Run.
Definition rule choices inputs result:=forall initial stores state,
 ProtocolRun.initial_run choices inputs initial ->
 RFObservation.logged choices initial (samples inputs) (C.final_state result) stores ->
 C.state_at [::] (C.final_state result)=Some state ->
 enabled PC_now choices (R.observation_phase inputs) state ->agrees stores.
Theorem iff77 choices inputs result:generated_lo_run choices inputs=Some result ->
 (lo_assert_backend_wbu_checker_checker_assert_10_77 choices (R.observation_phase inputs) (C.final_state result)
  <->rule choices inputs result).
Proof.
 move=> Run. refine (iff_trans (EventReplayPCISA.iff77 _ _ _ Run) _).
 split;move=> H initial stores state Init Log Root On.
 - exact (proj1 (observation _ _ _ Run _ Init _ Log) (H _ _ _ Init Log Root On)).
 exact (proj2 (observation _ _ _ Run _ Init _ Log) (H _ _ _ Init Log Root On)).
Qed.
Print Assumptions iff77.
End EventReplayPCChoices.
