From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath PCPortRegisters CSRPortDecode.
From NutFixed Require Import PCPortQueue.
From NutFixed Require Import CSRPortEventQueueBanks CSRPortEventQueueRead CSRPortEventQueuePushTypes.
From NutFixed Require Import CSRPortEventQueuePush.
Module CSRPortEventQueueStep.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 ActualFlatEdgeView ActualRegisterLane PCPortQueue.PCPortQueue
 CSRPortEventQueueRead.CSRPortEventQueueRead CSRPortEventQueueBanks.CSRPortEventQueueBanks.
Import CSRPortEventQueuePush.CSRPortEventQueuePush.
Definition constant (b:bank):=match b with
 (Flag0,A)=>1707%num | (Flag0,B)=>1652%num | (Flag0,D)=>1597%num | (Flag0,E)=>1542%num | (Flag1,A)=>1708%num | (Flag1,B)=>1653%num | (Flag1,D)=>1598%num | (Flag1,E)=>1543%num | (Flag2,A)=>1709%num | (Flag2,B)=>1654%num | (Flag2,D)=>1599%num | (Flag2,E)=>1544%num | (Flag3,A)=>1710%num | (Flag3,B)=>1655%num | (Flag3,D)=>1600%num | (Flag3,E)=>1545%num | (Flag4,A)=>1711%num | (Flag4,B)=>1656%num | (Flag4,D)=>1601%num | (Flag4,E)=>1546%num | (Flag5,A)=>1712%num | (Flag5,B)=>1657%num | (Flag5,D)=>1602%num | (Flag5,E)=>1547%num | (Flag6,A)=>1713%num | (Flag6,B)=>1658%num | (Flag6,D)=>1603%num | (Flag6,E)=>1548%num | (Flag7,A)=>1714%num | (Flag7,B)=>1659%num | (Flag7,D)=>1604%num | (Flag7,E)=>1549%num | (Flag8,A)=>1715%num | (Flag8,B)=>1660%num | (Flag8,D)=>1605%num | (Flag8,E)=>1550%num | (Flag9,A)=>1716%num | (Flag9,B)=>1661%num | (Flag9,D)=>1606%num | (Flag9,E)=>1551%num | (Flag10,A)=>1717%num | (Flag10,B)=>1662%num | (Flag10,D)=>1607%num | (Flag10,E)=>1552%num | (Flag11,A)=>1718%num | (Flag11,B)=>1663%num | (Flag11,D)=>1608%num | (Flag11,E)=>1553%num | (Flag12,A)=>1719%num | (Flag12,B)=>1664%num | (Flag12,D)=>1609%num | (Flag12,E)=>1554%num | (Flag13,A)=>1720%num | (Flag13,B)=>1665%num | (Flag13,D)=>1610%num | (Flag13,E)=>1555%num | (Flag14,A)=>1721%num | (Flag14,B)=>1666%num | (Flag14,D)=>1611%num | (Flag14,E)=>1556%num | (Flag15,A)=>1722%num | (Flag15,B)=>1667%num | (Flag15,D)=>1612%num | (Flag15,E)=>1557%num | (Flag16,A)=>1723%num | (Flag16,B)=>1668%num | (Flag16,D)=>1613%num | (Flag16,E)=>1558%num | (Flag17,A)=>1724%num | (Flag17,B)=>1669%num | (Flag17,D)=>1614%num | (Flag17,E)=>1559%num | (Flag18,A)=>1725%num | (Flag18,B)=>1670%num | (Flag18,D)=>1615%num | (Flag18,E)=>1560%num | (Flag19,A)=>1726%num | (Flag19,B)=>1671%num | (Flag19,D)=>1616%num | (Flag19,E)=>1561%num | (Flag20,A)=>1727%num | (Flag20,B)=>1672%num | (Flag20,D)=>1617%num | (Flag20,E)=>1562%num | (Flag22,A)=>1729%num | (Flag22,B)=>1674%num | (Flag22,D)=>1619%num | (Flag22,E)=>1564%num | (Flag24,A)=>1731%num | (Flag24,B)=>1676%num | (Flag24,D)=>1621%num | (Flag24,E)=>1566%num | (Flag25,A)=>1732%num | (Flag25,B)=>1677%num | (Flag25,D)=>1622%num | (Flag25,E)=>1567%num | (Flag26,A)=>1733%num | (Flag26,B)=>1678%num | (Flag26,D)=>1623%num | (Flag26,E)=>1568%num | (Flag27,A)=>1734%num | (Flag27,B)=>1679%num | (Flag27,D)=>1624%num | (Flag27,E)=>1569%num end.
Definition positions (b:bank):=match b with
 (Flag0,A)=>[::101758;101978] | (Flag0,B)=>[::101813;102033] | (Flag0,D)=>[::101868;102088] | (Flag0,E)=>[::101923;102143] | (Flag1,A)=>[::101757;101977] | (Flag1,B)=>[::101812;102032] | (Flag1,D)=>[::101867;102087] | (Flag1,E)=>[::101922;102142] | (Flag2,A)=>[::101756;101976] | (Flag2,B)=>[::101811;102031] | (Flag2,D)=>[::101866;102086] | (Flag2,E)=>[::101921;102141] | (Flag3,A)=>[::101755;101975] | (Flag3,B)=>[::101810;102030] | (Flag3,D)=>[::101865;102085] | (Flag3,E)=>[::101920;102140] | (Flag4,A)=>[::101754;101974] | (Flag4,B)=>[::101809;102029] | (Flag4,D)=>[::101864;102084] | (Flag4,E)=>[::101919;102139] | (Flag5,A)=>[::101753;101973] | (Flag5,B)=>[::101808;102028] | (Flag5,D)=>[::101863;102083] | (Flag5,E)=>[::101918;102138] | (Flag6,A)=>[::101752;101972] | (Flag6,B)=>[::101807;102027] | (Flag6,D)=>[::101862;102082] | (Flag6,E)=>[::101917;102137] | (Flag7,A)=>[::101751;101971] | (Flag7,B)=>[::101806;102026] | (Flag7,D)=>[::101861;102081] | (Flag7,E)=>[::101916;102136] | (Flag8,A)=>[::101750;101970] | (Flag8,B)=>[::101805;102025] | (Flag8,D)=>[::101860;102080] | (Flag8,E)=>[::101915;102135] | (Flag9,A)=>[::101749;101969] | (Flag9,B)=>[::101804;102024] | (Flag9,D)=>[::101859;102079] | (Flag9,E)=>[::101914;102134] | (Flag10,A)=>[::101748;101968] | (Flag10,B)=>[::101803;102023] | (Flag10,D)=>[::101858;102078] | (Flag10,E)=>[::101913;102133] | (Flag11,A)=>[::101747;101967] | (Flag11,B)=>[::101802;102022] | (Flag11,D)=>[::101857;102077] | (Flag11,E)=>[::101912;102132] | (Flag12,A)=>[::101746;101966] | (Flag12,B)=>[::101801;102021] | (Flag12,D)=>[::101856;102076] | (Flag12,E)=>[::101911;102131] | (Flag13,A)=>[::101745;101965] | (Flag13,B)=>[::101800;102020] | (Flag13,D)=>[::101855;102075] | (Flag13,E)=>[::101910;102130] | (Flag14,A)=>[::101744;101964] | (Flag14,B)=>[::101799;102019] | (Flag14,D)=>[::101854;102074] | (Flag14,E)=>[::101909;102129] | (Flag15,A)=>[::101743;101963] | (Flag15,B)=>[::101798;102018] | (Flag15,D)=>[::101853;102073] | (Flag15,E)=>[::101908;102128] | (Flag16,A)=>[::101742;101962] | (Flag16,B)=>[::101797;102017] | (Flag16,D)=>[::101852;102072] | (Flag16,E)=>[::101907;102127] | (Flag17,A)=>[::101741;101961] | (Flag17,B)=>[::101796;102016] | (Flag17,D)=>[::101851;102071] | (Flag17,E)=>[::101906;102126] | (Flag18,A)=>[::101740;101960] | (Flag18,B)=>[::101795;102015] | (Flag18,D)=>[::101850;102070] | (Flag18,E)=>[::101905;102125] | (Flag19,A)=>[::101739;101959] | (Flag19,B)=>[::101794;102014] | (Flag19,D)=>[::101849;102069] | (Flag19,E)=>[::101904;102124] | (Flag20,A)=>[::101738;101958] | (Flag20,B)=>[::101793;102013] | (Flag20,D)=>[::101848;102068] | (Flag20,E)=>[::101903;102123] | (Flag22,A)=>[::101736;101956] | (Flag22,B)=>[::101791;102011] | (Flag22,D)=>[::101846;102066] | (Flag22,E)=>[::101901;102121] | (Flag24,A)=>[::101734;101954] | (Flag24,B)=>[::101789;102009] | (Flag24,D)=>[::101844;102064] | (Flag24,E)=>[::101899;102119] | (Flag25,A)=>[::101733;101953] | (Flag25,B)=>[::101788;102008] | (Flag25,D)=>[::101843;102063] | (Flag25,E)=>[::101898;102118] | (Flag26,A)=>[::101732;101952] | (Flag26,B)=>[::101787;102007] | (Flag26,D)=>[::101842;102062] | (Flag26,E)=>[::101897;102117] | (Flag27,A)=>[::101731;101951] | (Flag27,B)=>[::101786;102006] | (Flag27,D)=>[::101841;102061] | (Flag27,E)=>[::101896;102116] end.
Definition statements f := [:: @Snode VarOrder.T (constant f) (@Econst VarOrder.T (Fuint 1) (zeros 1));
 @Snode VarOrder.T (initial f) (ref (constant f))].
Lemma locations f : CheckerWiring.select (positions f) = statements f.
Proof. destruct f as [z f];destruct z,f; vm_compute; reflexivity. Qed.
Lemma bounds f : let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions f).
Proof. destruct f as [z f];destruct z,f; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Lemma member f st : List.In st (statements f) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations f). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions f)).
 move=> i M. exact (N.all_list_member _ _ _ _ (bounds f) M).
Qed.
Lemma reset {choices phase states state te} (snap:S.snapshot choices phase states state te) f :
 Store.acc (initial f) (C.current_values state) = zeros 1.
Proof.
 have [T U] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member f
  (@Snode VarOrder.T (constant f) (@Econst VarOrder.T (Fuint 1) (zeros 1))) ltac:(by left))) Logic.eq_refl.
 have [_ V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member f
  (@Snode VarOrder.T (initial f) (@Eref VarOrder.T (constant f))) ltac:(right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [L.type_of_fexpr] in V. rewrite V T U value_literal. reflexivity.
Qed.
Section Edges.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (u:edge_view choices p1 s0 i1 s1).
Local Notation x := (lane_store v).
Local Notation y := (lane_store u).
Lemma transition b :
 Store.acc (reg b) y = C.fit (Fuint (width b))
   (if is_zero (Store.acc 2%num x) then result b x (view_types v) else Store.acc (initial b) x).
Proof.
 have Snap := PCPortRegisters.PCPortRegisters.snap v.
 have Ini := typed Snap b (initial b) ltac:(by left).
 have Next := typed Snap b (data b) ltac:(right;by left).
 rewrite (carry u b _ (view_root v)) (next v b Ini Next).
 unfold lane_store. rewrite (advance Snap b). reflexivity.
Qed.
Lemma cleared f : is_zero (Store.acc 2%num x) = false -> retained f y = zeros 1.
Proof.
 move=> Rst. rewrite /retained /fitted transition Rst /lane_store (reset (PCPortRegisters.PCPortRegisters.snap v)).
 destruct f as [z f];destruct z;reflexivity.
Qed.
Lemma step f : is_zero (Store.acc 2%num x) = true -> forall z,
 retained (z,f) y = match select_source f x (view_types v) with
 | Some p => decoded z p x | None => retained (z,f) x end.
Proof.
 move=> Rst z. unfold retained,fitted. rewrite transition Rst.
 unfold result,decoded,retained,fitted,width. cbn [fst snd].
 case:(select_source f x (view_types v)) => [p|]; by rewrite !fitted_twice.
Qed.
End Edges.
Print Assumptions cleared.
Print Assumptions step.
End CSRPortEventQueueStep.
