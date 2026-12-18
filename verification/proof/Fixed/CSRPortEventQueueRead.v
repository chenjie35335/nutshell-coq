From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath.
From NutFixed Require Import PCPortQueue.
Module CSRPortEventQueueRead.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 PCPortQueue.PCPortQueue.
Inductive field:=Flag0 | Flag1 | Flag2 | Flag3 | Flag4 | Flag5 | Flag6 | Flag7 | Flag8 | Flag9 | Flag10 | Flag11 | Flag12 | Flag13 | Flag14 | Flag15 | Flag16 | Flag17 | Flag18 | Flag19 | Flag20 | Flag22 | Flag24 | Flag25 | Flag26 | Flag27.
Definition bits_of z:=match z with
 Flag0=>1 | Flag1=>1 | Flag2=>1 | Flag3=>1 | Flag4=>1 | Flag5=>1 | Flag6=>1 | Flag7=>1 | Flag8=>1 | Flag9=>1 | Flag10=>1 | Flag11=>1 | Flag12=>1 | Flag13=>1 | Flag14=>1 | Flag15=>1 | Flag16=>1 | Flag17=>1 | Flag18=>1 | Flag19=>1 | Flag20=>1 | Flag22=>1 | Flag24=>1 | Flag25=>1 | Flag26=>1 | Flag27=>1 end.
Definition output z:=match z with
 Flag0=>8945%num | Flag1=>8946%num | Flag2=>8947%num | Flag3=>8948%num | Flag4=>8949%num | Flag5=>8950%num | Flag6=>8951%num | Flag7=>8952%num | Flag8=>8953%num | Flag9=>8954%num | Flag10=>8955%num | Flag11=>8956%num | Flag12=>8957%num | Flag13=>8958%num | Flag14=>8959%num | Flag15=>8960%num | Flag16=>8961%num | Flag17=>8962%num | Flag18=>8963%num | Flag19=>8964%num | Flag20=>8965%num | Flag22=>8967%num | Flag24=>8969%num | Flag25=>8970%num | Flag26=>8971%num | Flag27=>8972%num end.
Definition alias_node z:=match z with
 Flag0=>1227%num | Flag1=>1229%num | Flag2=>1231%num | Flag3=>1233%num | Flag4=>1235%num | Flag5=>1237%num | Flag6=>1239%num | Flag7=>1241%num | Flag8=>1243%num | Flag9=>1245%num | Flag10=>1247%num | Flag11=>1249%num | Flag12=>1251%num | Flag13=>1253%num | Flag14=>1255%num | Flag15=>1257%num | Flag16=>1259%num | Flag17=>1261%num | Flag18=>1263%num | Flag19=>1265%num | Flag20=>1267%num | Flag22=>1271%num | Flag24=>1275%num | Flag25=>1277%num | Flag26=>1279%num | Flag27=>1281%num end.
Definition route z:=match z with
 Flag0=>[::16867;93959;102369] | Flag1=>[::16866;93958;102368] | Flag2=>[::16865;93957;102367] | Flag3=>[::16864;93956;102366] | Flag4=>[::16863;93955;102365] | Flag5=>[::16862;93954;102364] | Flag6=>[::16861;93953;102363] | Flag7=>[::16860;93952;102362] | Flag8=>[::16859;93951;102361] | Flag9=>[::16858;93950;102360] | Flag10=>[::16857;93949;102359] | Flag11=>[::16856;93948;102358] | Flag12=>[::16855;93947;102357] | Flag13=>[::16854;93946;102356] | Flag14=>[::16853;93945;102355] | Flag15=>[::16852;93944;102354] | Flag16=>[::16851;93943;102353] | Flag17=>[::16850;93942;102352] | Flag18=>[::16849;93941;102351] | Flag19=>[::16848;93940;102350] | Flag20=>[::16847;93939;102349] | Flag22=>[::16845;93937;102347] | Flag24=>[::16843;93935;102345] | Flag25=>[::16842;93934;102344] | Flag26=>[::16841;93933;102343] | Flag27=>[::16840;93932;102342] end.
Definition positions z:=match z with
 Flag0=>[::101244;101245;101246;101247;102197] | Flag1=>[::101240;101241;101242;101243;102196] | Flag2=>[::101236;101237;101238;101239;102195] | Flag3=>[::101232;101233;101234;101235;102194] | Flag4=>[::101228;101229;101230;101231;102193] | Flag5=>[::101224;101225;101226;101227;102192] | Flag6=>[::101220;101221;101222;101223;102191] | Flag7=>[::101216;101217;101218;101219;102190] | Flag8=>[::101212;101213;101214;101215;102189] | Flag9=>[::101208;101209;101210;101211;102188] | Flag10=>[::101204;101205;101206;101207;102187] | Flag11=>[::101200;101201;101202;101203;102186] | Flag12=>[::101308;101309;101310;101311;102213] | Flag13=>[::101304;101305;101306;101307;102212] | Flag14=>[::101300;101301;101302;101303;102211] | Flag15=>[::101296;101297;101298;101299;102210] | Flag16=>[::101292;101293;101294;101295;102209] | Flag17=>[::101288;101289;101290;101291;102208] | Flag18=>[::101284;101285;101286;101287;102207] | Flag19=>[::101280;101281;101282;101283;102206] | Flag20=>[::101276;101277;101278;101279;102205] | Flag22=>[::101268;101269;101270;101271;102203] | Flag24=>[::101260;101261;101262;101263;102201] | Flag25=>[::101256;101257;101258;101259;102200] | Flag26=>[::101252;101253;101254;101255;102199] | Flag27=>[::101248;101249;101250;101251;102198] end.
Definition regA z:=match z with
 Flag0=>875%num | Flag1=>878%num | Flag2=>881%num | Flag3=>884%num | Flag4=>887%num | Flag5=>890%num | Flag6=>893%num | Flag7=>896%num | Flag8=>899%num | Flag9=>902%num | Flag10=>905%num | Flag11=>908%num | Flag12=>911%num | Flag13=>914%num | Flag14=>917%num | Flag15=>920%num | Flag16=>923%num | Flag17=>926%num | Flag18=>929%num | Flag19=>932%num | Flag20=>935%num | Flag22=>941%num | Flag24=>947%num | Flag25=>950%num | Flag26=>953%num | Flag27=>956%num end.
Definition regB z:=match z with
 Flag0=>710%num | Flag1=>713%num | Flag2=>716%num | Flag3=>719%num | Flag4=>722%num | Flag5=>725%num | Flag6=>728%num | Flag7=>731%num | Flag8=>734%num | Flag9=>737%num | Flag10=>740%num | Flag11=>743%num | Flag12=>746%num | Flag13=>749%num | Flag14=>752%num | Flag15=>755%num | Flag16=>758%num | Flag17=>761%num | Flag18=>764%num | Flag19=>767%num | Flag20=>770%num | Flag22=>776%num | Flag24=>782%num | Flag25=>785%num | Flag26=>788%num | Flag27=>791%num end.
Definition regD z:=match z with
 Flag0=>545%num | Flag1=>548%num | Flag2=>551%num | Flag3=>554%num | Flag4=>557%num | Flag5=>560%num | Flag6=>563%num | Flag7=>566%num | Flag8=>569%num | Flag9=>572%num | Flag10=>575%num | Flag11=>578%num | Flag12=>581%num | Flag13=>584%num | Flag14=>587%num | Flag15=>590%num | Flag16=>593%num | Flag17=>596%num | Flag18=>599%num | Flag19=>602%num | Flag20=>605%num | Flag22=>611%num | Flag24=>617%num | Flag25=>620%num | Flag26=>623%num | Flag27=>626%num end.
Definition regE z:=match z with
 Flag0=>380%num | Flag1=>383%num | Flag2=>386%num | Flag3=>389%num | Flag4=>392%num | Flag5=>395%num | Flag6=>398%num | Flag7=>401%num | Flag8=>404%num | Flag9=>407%num | Flag10=>410%num | Flag11=>413%num | Flag12=>416%num | Flag13=>419%num | Flag14=>422%num | Flag15=>425%num | Flag16=>428%num | Flag17=>431%num | Flag18=>434%num | Flag19=>437%num | Flag20=>440%num | Flag22=>446%num | Flag24=>452%num | Flag25=>455%num | Flag26=>458%num | Flag27=>461%num end.
Definition base_node z:=match z with
 Flag0=>2122%num | Flag1=>2125%num | Flag2=>2128%num | Flag3=>2131%num | Flag4=>2134%num | Flag5=>2137%num | Flag6=>2140%num | Flag7=>2143%num | Flag8=>2146%num | Flag9=>2149%num | Flag10=>2152%num | Flag11=>2155%num | Flag12=>2074%num | Flag13=>2077%num | Flag14=>2080%num | Flag15=>2083%num | Flag16=>2086%num | Flag17=>2089%num | Flag18=>2092%num | Flag19=>2095%num | Flag20=>2098%num | Flag22=>2104%num | Flag24=>2110%num | Flag25=>2113%num | Flag26=>2116%num | Flag27=>2119%num end.
Definition second z:=match z with
 Flag0=>2121%num | Flag1=>2124%num | Flag2=>2127%num | Flag3=>2130%num | Flag4=>2133%num | Flag5=>2136%num | Flag6=>2139%num | Flag7=>2142%num | Flag8=>2145%num | Flag9=>2148%num | Flag10=>2151%num | Flag11=>2154%num | Flag12=>2073%num | Flag13=>2076%num | Flag14=>2079%num | Flag15=>2082%num | Flag16=>2085%num | Flag17=>2088%num | Flag18=>2091%num | Flag19=>2094%num | Flag20=>2097%num | Flag22=>2103%num | Flag24=>2109%num | Flag25=>2112%num | Flag26=>2115%num | Flag27=>2118%num end.
Definition third z:=match z with
 Flag0=>2120%num | Flag1=>2123%num | Flag2=>2126%num | Flag3=>2129%num | Flag4=>2132%num | Flag5=>2135%num | Flag6=>2138%num | Flag7=>2141%num | Flag8=>2144%num | Flag9=>2147%num | Flag10=>2150%num | Flag11=>2153%num | Flag12=>2072%num | Flag13=>2075%num | Flag14=>2078%num | Flag15=>2081%num | Flag16=>2084%num | Flag17=>2087%num | Flag18=>2090%num | Flag19=>2093%num | Flag20=>2096%num | Flag22=>2102%num | Flag24=>2108%num | Flag25=>2111%num | Flag26=>2114%num | Flag27=>2117%num end.
Definition fourth z:=match z with
 Flag0=>1488%num | Flag1=>1489%num | Flag2=>1490%num | Flag3=>1491%num | Flag4=>1492%num | Flag5=>1493%num | Flag6=>1494%num | Flag7=>1495%num | Flag8=>1496%num | Flag9=>1497%num | Flag10=>1498%num | Flag11=>1499%num | Flag12=>1472%num | Flag13=>1473%num | Flag14=>1474%num | Flag15=>1475%num | Flag16=>1476%num | Flag17=>1477%num | Flag18=>1478%num | Flag19=>1479%num | Flag20=>1480%num | Flag22=>1482%num | Flag24=>1484%num | Flag25=>1485%num | Flag26=>1486%num | Flag27=>1487%num end.
Definition lane z f := match f with A=>regA z|B=>regB z|D=>regD z|E=>regE z end.
Definition select_node out f l r := @Snode VarOrder.T out
 (@Emux VarOrder.T (cond f 312%num) (ref l) (ref r)).
Definition statements z :=
 [:: @Snode VarOrder.T (base_node z) (@Evalidif VarOrder.T (cond A 312%num) (ref (regA z)));
  select_node (second z) B (regB z) (base_node z);
  select_node (third z) D (regD z) (second z);
  select_node (fourth z) E (regE z) (third z);
  @Snode VarOrder.T (alias_node z) (ref (fourth z))].
Lemma locations z : CheckerWiring.select (positions z) = statements z.
Proof. destruct z; vm_compute; reflexivity. Qed.
Lemma bounds z : let n:=size lo_module_0_stmts in all (fun i=>i<n) (positions z).
Proof. destruct z; vm_compute; reflexivity. Qed.
Lemma path z : chain S.table S.base CheckerWiring.regs (bits_of z) (output z) (alias_node z) (route z).
Proof. destruct z; vm_compute; reflexivity. Qed.
Lemma widths z f : check_wire S.table S.base (lane z f) (bits_of z).
Proof. destruct z,f; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member z st : List.In st (statements z) -> List.In st lo_module_0_stmts.
Proof.
 rewrite -(locations z). apply (selected_nth_member (@Sskip VarOrder.T) _ (positions z)).
 move=> i M. exact (N.all_list_member _ _ _ _ (bounds z) M).
Qed.
Section Snapshot.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma select_field z d k l r :
 List.In (select_node d k l r) (statements z) ->
 TE.vtyp l te = Fuint (bits_of z) -> TE.vtyp r te = Fuint (bits_of z) ->
 TE.vtyp d te = Fuint (bits_of z) /\
 Store.acc d s = C.fit (Fuint (bits_of z)) (if is_zero (C.value (cond k 312%num) s te) then Store.acc r s else Store.acc l s).
Proof.
 move=> M X Y. unfold select_node,ref in M. have [T V] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member _ _ M)) Logic.eq_refl.
 rewrite value_mux !value_ref in V. cbn [L.type_of_fexpr ref] in T,V.
 rewrite X Y in T,V. split; first by rewrite T maxnn.
 rewrite V ?Nat.max_id ?maxnn ?subnn ?zext0. by case:(is_zero _).
Qed.
Lemma joint f : Store.acc 312%num s = index f -> forall z,
 Store.acc (output z) s = C.fit (Fuint (bits_of z)) (Store.acc (lane z f) s).
Proof.
 move=> Pos z. have /andP[_ /andP[X _]]:=PCPortQueue.PCPortQueue.wires.
 have [T [word [Eval Eq]]] := S.nodes snap _ _ (member z
   (@Snode VarOrder.T (base_node z) (@Evalidif VarOrder.T (cond A 312%num) (ref (regA z)))) ltac:(by left)).
 have TA : TE.vtyp (regA z) te = Fuint (bits_of z) := wire snap _ _ (widths z A).
 cbn [L.type_of_fexpr ref] in T,Eq. rewrite TA in T,Eq.
 have [U J] := select_field z (second z) B (regB z) (base_node z) ltac:(right;by left) (wire snap _ _ (widths z B)) T.
 have [V K] := select_field z (third z) D (regD z) (second z) ltac:(do 2 right;by left) (wire snap _ _ (widths z D)) U.
 have [W M] := select_field z (fourth z) E (regE z) (third z) ltac:(do 3 right;by left) (wire snap _ _ (widths z E)) V.
 have [_ H] := node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (member z
   (@Snode VarOrder.T (alias_node z) (ref (fourth z))) ltac:(do 4 right;by left))) Logic.eq_refl.
 rewrite value_ref in H. cbn [L.type_of_fexpr ref] in H. rewrite W in H.
 rewrite (path_value snap _ _ _ _ (path z)) H M K J !(equal_slot _ _ f (wire snap _ _ X) Pos).
 destruct f.
 - cbn [F.formal_value F.formal_value_at L.type_of_fexpr ref cond] in Eval.
   rewrite Pos (wire snap _ _ X) in Eval.
   change (Some (Store.acc (regA z) s)=Some word) in Eval.
   rewrite Eq -(Some_inj Eval). cbn [index lane]. by rewrite !fitted_twice.
 all: cbn [index lane]; by rewrite !fitted_twice.
Qed.
End Snapshot.
Print Assumptions joint.
End CSRPortEventQueueRead.
