From NutFixed Require SharedCircuitAliases.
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
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import CheckerRows CheckerWiring PCPortRegisters CSRTypePath
 CSRPortCursorBase RFPortRun RFPortObservation CSRPortData CSRZero.
From NutFixed Require LatestVisibleWrite.
Module RFJointCounterEdges.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows.
Inductive bank:=DCycle|DInstret|RCycle|RInstret.
Definition reg b:= match b with DCycle=>76656%num|DInstret=>76652%num|RCycle=>11327%num|RInstret=>11325%num end.
Definition width (_:bank):=64.
Definition clock b:=match b with DCycle|DInstret=>76043%num|_=>10445%num end.
Definition decl b:=match b with DCycle=>19667|DInstret=>19669|RCycle=>88993|RInstret=>88994 end.
Definition drive b:=match b with DCycle=>22854|DInstret=>22856|RCycle=>90884|RInstret=>90885 end.
Definition ref v:=@Eref VarOrder.T v.
Definition body b:=match b with
| DCycle=>@Emux VarOrder.T (ref 76042%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) (ref 76655%num)
| DInstret=>@Emux VarOrder.T (ref 76042%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) (ref 76651%num)
| RCycle=>@Emux VarOrder.T (ref 10444%num) (ref 11877%num) (ref 11876%num)
| RInstret=>@Emux VarOrder.T (ref 10444%num) (ref 11875%num) (ref 11874%num)
end.
Definition banks:=[::DCycle;DInstret;RCycle;RInstret].
Lemma listed b : List.In b banks.
Proof. destruct b; cbn [banks List.In];tauto. Qed.
Definition before i := take i lo_module_0_stmts.
Definition after i := drop i.+1 lo_module_0_stmts.
Lemma declarations : map (fun b=>nth (@Sskip VarOrder.T) lo_module_0_stmts (decl b)) banks =
 map (fun b=>@Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg b) (width b) (clock b))) banks.
Proof. vm_compute. reflexivity. Qed.
Lemma drivers : map (fun b=>nth (@Sskip VarOrder.T) lo_module_0_stmts (drive b)) banks =
 map (fun b=>@Sfcnct VarOrder.T (reg b) (body b)) banks.
Proof. vm_compute. reflexivity. Qed.
Definition valid ss (regs:seq VarOrder.T) pending n b :=
 (decl b < n) && ((drive b < n) && ((reg b \in regs) &&
 (all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg b)) (take (decl b) ss) &&
 (all (LoRFRegisterFacts.LoRFRegisterFacts.reg_outside (reg b)) (drop (decl b).+1 ss) &&
 (all (register_outside (reg b)) (drop (drive b).+1 ss) &&
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets (reg b)) pending))))).
Lemma checked : all (valid lo_module_0_stmts (C.reg_ids lo_module_0_stmts) nut_pending (size lo_module_0_stmts)) banks.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp.
Lemma mapped (A B:Type) (f g:A->B) xs : map f xs = map g xs ->
 forall b, List.In b xs -> f b = g b.
Proof.
 elim: xs => [|x xs IH] Eq b; first by move=> [].
 injection Eq => Tail Head. move=> [<-|M]; first exact Head. exact (IH Tail b M).
Qed.
Lemma declared b : lo_module_0_stmts = before (decl b) ++
 @Sreg VarOrder.T (LoRFRegisterFacts.LoRFRegisterFacts.inactive_self_register (reg b) (width b) (clock b))::after (decl b).
Proof.
 have /andP [B _] := N.all_list_member _ _ _ _ checked (listed b).
 have A := mapped _ _ _ _ _ declarations b (listed b).
 rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ B) A. reflexivity.
Qed.
Lemma driven b : lo_module_0_stmts = before (drive b) ++
 @Sfcnct VarOrder.T (reg b) (body b)::after (drive b).
Proof.
 have /andP [_ /andP[B _]] := N.all_list_member _ _ _ _ checked (listed b).
 have A := mapped _ _ _ _ _ drivers b (listed b).
 rewrite (LoRFRegisterFacts.LoRFRegisterFacts.nth_split _ (@Sskip VarOrder.T) _ _ B) A. reflexivity.
Qed.
Section Runtime.
Context {choices phase previous inputs states} (v:edge_view choices phase previous inputs states).
Lemma next b :
 Store.acc (reg b) (C.next_registers (view_state v)) =
 C.fit (Fuint (width b)) (C.value (body b) (lane_store v) (view_types v)).
Proof.
 have /andP[_ /andP[_ /andP[M /andP[P /andP[Q /andP[R _]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 have [word [Ev Eq]]:=lane_driver_value v _ _ _ _ _ _ _ _ (declared b) (driven b) M P Q R.
 have Free : F.invalid_free (body b)=true by destruct b.
 rewrite (F.invalid_free_value (body b) choices phase [::] (F.ConnectionBody (reg b))
   (lane_store v) (view_types v) Free) in Ev.
 by rewrite Eq -(Some_inj Ev).
Qed.
Lemma carry b prior : C.state_at [::] previous = Some prior ->
 Store.acc (reg b) (lane_store v) = Store.acc (reg b) (C.next_registers prior).
Proof.
 move=> Root. have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed b).
 exact (lane_current_carry v _ _ _ _ _ prior Root (declared b) Q Frame).
Qed.
End Runtime.
Lemma initial choices sample states bank :
 R.eval_module choices F.Initial 1 [::lo_module_0] (0%num) [::] [::] sample true = Some states ->
 exists state, C.state_at [::] states = Some state /\
 Store.acc (reg bank) (C.current_values state) = zeros 64 /\
 Store.acc (reg bank) (C.next_registers state) = zeros 64.
Proof.
 move=> Init.
 have /andP[_ /andP[_ /andP[_ /andP[_ /andP[Q /andP[_ Frame]]]]]] :=
   N.all_list_member _ _ _ _ checked (listed bank).
 exact (RFInitializationBase.initial_evaluation_register_zero choices F.Initial 1 [::lo_module_0] (0%num)
    [::] [::] sample states _ _ _ _ _ _ _ nutcore_top_lookup (declared bank) Q Frame Init).
Qed.
End RFJointCounterEdges.
Module RFJointCounterPins.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows RFJointCounterEdges.
Definition positions:=[::21496;21497;19937;19723;19777;19778;19721;19780;19781;19782;
 19768;19784;19785;19786;19762;19788;19789;19790;19690;19792;
 19793;19794;19729;19796;19797;19798;19686;19800;19801;19802;
 19692;19804;19805;19806;19742;19808;19809;19810;19736;19812;
 19813;19814;19722;19816;19817;19818;19820;19821;19822;19593;
 19713;19592;19714;19715;19591;19716;19717;19590;19708;19589;
 19709;19710;19588;19711;19712;19718;19587;19702;19586;19703;
 19704;19585;19705;19706;19584;19697;19583;19698;19699;19582;
 19700;19701;19707;19719;19824;19825;19826;19650;19828;19829;
 19830;19734;19832;19833;19834;19732;19836;19837;19838;19673;
 19840;19841;19842;19772;19844;19845;19846;19696;19848;19849;
 19850;19728;19852;19853;19854;19726;19856;19857;19858;19671;
 19860;19861;19862;19766;19864;19865;19866;19752;19753;19750;
 19751;19754;19747;19748;19745;19746;19749;19755;19756;19868;
 19869;19870;19675;19872;19873;19874;19764;19876;19877;19878;
 19730;19880;19881;19882;19770;19884;19885;19886;19724;19888;
 19889;19890;19760;19892;19893;19894;19738;19896;19897;19898;
 19725;19900;19901;19902;19740;19904;19905;19906;19744;19908;
 19909;19910;19688;19912;19913;19914;19758;19916;19917;19918;
 19694;19920;19921;19922;19923;19924;19925;19938;19943;19926;
 19927;19939;19944;19774;19775;19940;19945;19928;19941;19946;
 19929;19930;19942;19947;19948;19670;20172;20173;20174;20175;
 20176;21501;21510;21511;21506;21507;19674;20186;20187;20188;
 20189;20190;21509;21513;89737;89738;89739;89740;89741;89742;
 89262;89263;54829;64010;64011;64012;55793;28322;28324;28326;
 28328;28330;28332;28334;28336;28338;28340;28342;28347;28352;
 28357;28362;28367;28372;28377;28382;28387;28392;28397;28402;
 28407;28411;28415;28420;28426;28434;28442;28446;28457;28466;
 28480;28484;28492;28500;28504;28509;28514;28519;28524;28529;
 28531;28533;28535;28537;28538;28540;28542;28544;28546;28548;
 28553;28558;28563;28568;28573;28578;28583;28588;28593;28598;
 28600;28602;28604;28606;28608;28610;28612;28614;28616;28617;
 28618;28619;28621;28623;28625;28627;28629;28630;28631;28632;
 28633;28634;28635;28637;28638;28639;28640;28641;28642;28643;
 28644;28645;28646;28647;28648;28649;28650;28651;28652;28653;
 28654;28655;28656;28657;28658;28659;28660;28661;28662;28663;
 28664;28665;28666;28667;28668;28669;28670;28671;28672;28673;
 28674;28675;28676;28677;28678;28679;28680;28681;28682;28683;
 28684;28685;28686;28687;28688;28689;28690;28691;28692;28693;
 28694;28695;28696;28697;28698;28699;28700;28701;28702;28703;
 28704;28705;28706;28707;28708;28709;28710;28711;28712;28713;
 28714;28715;28716;28717;28718;28719;28720;28721;28722;28723;
 28724;28725;28726;55794;55795;55796;64013;64014;64015;64017;
 64018;64019;64020;64021;64022;64024;64025;64026;57004;57005;
 57006;64027;64028;64029;64031;64032;64033;64034;64035;64036;
 64038;64039;64040;57014;64041;64042;64043;64045;64046;64047;
 64048;64049;64050;64052;64053;64054;58222;26415;26416;26417;
 26418;26419;26420;26421;26422;26423;26424;26425;26426;26427;
 26428;26429;26430;26431;26432;26433;26434;26435;26436;26437;
 26438;26439;26440;26441;26442;26443;26444;26445;26446;28727;
 28728;28729;28730;28731;28732;28733;28734;28735;28736;28737;
 28738;28739;28740;28741;28742;28743;28744;28745;28746;28747;
 28748;28749;28750;28751;28752;28753;28754;28755;28756;28757;
 28758;58223;58224;58225;64055;64056;64057;64059;64060;64061;
 64062;64063;64064;64066;64067;64068;59433;59434;59435;64069;
 64070;64071;64073;64074;64075;64076;64077;64078;64080;64081;
 64082;64083;64084;64085;64086;63999;64000;64001;64003;64002;
 64004;64005;64006;64087;64088;64089;64090;64091;64092;64093;
 64094;64095;64096;64097;64098;64099;64100;64101;64102;64103;
 64104;64105;64106;64107;64108;64109;64110;64111;64112;64113;
 64114;64115;64116;64117;64118;64119;64120;54827;64136;64137;
 64138;64139;64140;64141;64143;64144;64145;64146;64147;64148;
 64150;64151;64152;64153;64154;64155;64157;64158;64159;64160;
 64161;64162;64164;64165;64166;64167;64168;64169;64171;64172;
 64173;64174;64175;64176;64178;64179;64180;64181;64182;64183;
 64185;64186;64187;64188;64189;64190;64192;64193;64194;64195;
 64196;64197;64199;64200;64201;64202;64203;64204;64206;64207;
 64208;64209;64210;64211;64212;64125;64126;64127;64129;64128;
 64130;64131;64132;64213;64214;64215;64216;64217;64218;64219;
 64220;64221;64222;64223;64224;64225;64226;64227;64228;64229;
 64230;64231;64232;64233;64234;64235;64236;64237;64238;64239;
 64240;64241;64242;64243;64244;64245;64246].
Definition leaves:=[::10290%num;10291%num;11326%num;11328%num;11538%num;11540%num;11542%num;11544%num;11546%num;11548%num;
 11550%num;11552%num;11554%num;11556%num;11558%num;11560%num;11562%num;11564%num;11566%num;11568%num;
 11570%num;11572%num;11574%num;11576%num;11578%num;11580%num;11582%num;11584%num;11586%num;11588%num;
 11590%num;11592%num;11594%num;11596%num;11598%num;11600%num;12405%num;12407%num;76039%num;76549%num;
 76551%num;76553%num;76555%num;76557%num;76559%num;76561%num;76563%num;76565%num;76567%num;76569%num;
 76571%num;76573%num;76575%num;76577%num;76579%num;76581%num;76583%num;76585%num;76589%num;76591%num;
 76593%num;76595%num;76597%num;76599%num;76601%num;76603%num;76605%num;76607%num;76609%num;76652%num;
 76654%num;76656%num].
Definition pins:=[::76655%num;76651%num;11877%num;11875%num;11876%num;11874%num;40938%num;40824%num;77888%num;77887%num;
 77876%num;77875%num;77880%num;77879%num;79082%num;76652%num;10291%num;10290%num;12407%num;12405%num;
 40939%num;21073%num;40825%num;21070%num].
Definition mp:=[::21498;21499;21500;92731;89737;89738;89739;89740;89741;89742;
 21501;21513;21509;20190;89262;89263;64121;64247;64120;64246].
Definition nodes:=[::lo_module_0_stmt_21498;lo_module_0_stmt_21499;lo_module_0_stmt_21500;lo_module_0_stmt_92731;lo_module_0_stmt_89737;lo_module_0_stmt_89738;lo_module_0_stmt_89739;lo_module_0_stmt_89740;lo_module_0_stmt_89741;lo_module_0_stmt_89742;
 lo_module_0_stmt_21501;lo_module_0_stmt_21513;lo_module_0_stmt_21509;lo_module_0_stmt_20190;lo_module_0_stmt_89262;lo_module_0_stmt_89263;lo_module_0_stmt_64121;lo_module_0_stmt_64247;lo_module_0_stmt_64120;lo_module_0_stmt_64246].
Definition ts := CheckerWiring.select positions.
Lemma extent: all (fun i=>i<size lo_module_0_stmts) (positions++mp).
Proof. vm_compute. reflexivity. Qed.
Lemma found:CheckerWiring.select mp=nodes.
Proof. vm_compute. reflexivity. Qed.
Lemma frame:all (fun i=>S.lookup i S.table==None) leaves.
Proof. vm_compute. reflexivity. Qed.
Lemma ready: CSRTypePath.CSRTypePath.ready leaves ts.
Proof. vm_compute. reflexivity. Qed.
Lemma wide:let actual:=CSRTypePath.CSRTypePath.infer S.base ts in
 all (fun i=>TE.vtyp i actual==Fuint 64) pins.
Proof. vm_compute. reflexivity. Qed.
Lemma available:let ids:=CSRTypePath.CSRTypePath.outputs leaves ts in
 all (fun i=>i \in ids) pins.
Proof. vm_compute. reflexivity. Qed.
Lemma p77877:chain S.table S.base regs 1 77877%num 9610%num [::21512;23624;94127;93614;93045].
Proof. vm_compute. reflexivity. Qed.
Lemma p12407:chain S.table S.base regs 64 12407%num 13667%num [::88664].
Proof. vm_compute. reflexivity. Qed.
Lemma p12405:chain S.table S.base regs 64 12405%num 13666%num [::88665].
Proof. vm_compute. reflexivity. Qed.
Lemma p21073:chain S.table S.base regs 64 21073%num 11327%num [::54829;91164].
Proof. vm_compute. reflexivity. Qed.
Lemma p21070:chain S.table S.base regs 64 21070%num 11325%num [::54827;91165].
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env C.pending TE.vtyp S.table S.base R.eval_module.
Lemma in_ts st:List.In st ts -> List.In st lo_module_0_stmts.
Proof.
 apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i M. have extent_tmp:=extent. rewrite all_cat in extent_tmp.
 exact (N.all_list_member _ _ _ _ (proj1 (elimT andP extent_tmp)) M).
Qed.
Lemma in_nodes st:List.In st nodes -> List.In st lo_module_0_stmts.
Proof.
 rewrite -found. apply (selected_nth_member (@Sskip VarOrder.T) _ mp).
 move=> i M. have E:=extent. rewrite all_cat in E.
 exact (N.all_list_member _ _ _ _ (proj2 (elimT andP E)) M).
Qed.
Section Edge.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation x:=(C.current_values state).
Lemma widths i:List.In i pins -> TE.vtyp i te=Fuint 64.
Proof.
 move=> M.
 have A:CSRTypePath.CSRTypePath.agrees leaves te S.base.
 { move=> j In. exact (S.frame snap j (elimT eqP (N.all_list_member _ _ _ _ frame In))). }
 have T:forall v e,List.In (@Snode VarOrder.T v e) ts -> TE.vtyp v te=LoFirrtl.type_of_fexpr e te.
 { move=> v e H. exact (proj1 (S.nodes snap _ _ (in_ts _ H))). }
 have Agree:=CSRTypePath.CSRTypePath.infer_sound te ts leaves S.base T ready A.
 rewrite (Agree i (CSRTypePath.CSRTypePath.available _ _ (N.all_list_member _ _ _ _ available M))).
 exact (elimT eqP (N.all_list_member _ _ _ _ wide M)).
Qed.
Lemma t76655:TE.vtyp 76655%num te=Fuint 64.
Proof. exact (widths 76655%num ltac:(left;reflexivity)). Qed.
Lemma t76651:TE.vtyp 76651%num te=Fuint 64.
Proof. exact (widths 76651%num ltac:(do 1 right; left;reflexivity)). Qed.
Lemma t11877:TE.vtyp 11877%num te=Fuint 64.
Proof. exact (widths 11877%num ltac:(do 2 right; left;reflexivity)). Qed.
Lemma t11875:TE.vtyp 11875%num te=Fuint 64.
Proof. exact (widths 11875%num ltac:(do 3 right; left;reflexivity)). Qed.
Lemma t11876:TE.vtyp 11876%num te=Fuint 64.
Proof. exact (widths 11876%num ltac:(do 4 right; left;reflexivity)). Qed.
Lemma t11874:TE.vtyp 11874%num te=Fuint 64.
Proof. exact (widths 11874%num ltac:(do 5 right; left;reflexivity)). Qed.
Lemma t40938:TE.vtyp 40938%num te=Fuint 64.
Proof. exact (widths 40938%num ltac:(do 6 right; left;reflexivity)). Qed.
Lemma t40824:TE.vtyp 40824%num te=Fuint 64.
Proof. exact (widths 40824%num ltac:(do 7 right; left;reflexivity)). Qed.
Lemma t77888:TE.vtyp 77888%num te=Fuint 64.
Proof. exact (widths 77888%num ltac:(do 8 right; left;reflexivity)). Qed.
Lemma t77887:TE.vtyp 77887%num te=Fuint 64.
Proof. exact (widths 77887%num ltac:(do 9 right; left;reflexivity)). Qed.
Lemma t77876:TE.vtyp 77876%num te=Fuint 64.
Proof. exact (widths 77876%num ltac:(do 10 right; left;reflexivity)). Qed.
Lemma t77875:TE.vtyp 77875%num te=Fuint 64.
Proof. exact (widths 77875%num ltac:(do 11 right; left;reflexivity)). Qed.
Lemma t77880:TE.vtyp 77880%num te=Fuint 64.
Proof. exact (widths 77880%num ltac:(do 12 right; left;reflexivity)). Qed.
Lemma t77879:TE.vtyp 77879%num te=Fuint 64.
Proof. exact (widths 77879%num ltac:(do 13 right; left;reflexivity)). Qed.
Lemma t79082:TE.vtyp 79082%num te=Fuint 64.
Proof. exact (widths 79082%num ltac:(do 14 right; left;reflexivity)). Qed.
Lemma t76652:TE.vtyp 76652%num te=Fuint 64.
Proof. exact (widths 76652%num ltac:(do 15 right; left;reflexivity)). Qed.
Lemma t10291:TE.vtyp 10291%num te=Fuint 64.
Proof. exact (widths 10291%num ltac:(do 16 right; left;reflexivity)). Qed.
Lemma t10290:TE.vtyp 10290%num te=Fuint 64.
Proof. exact (widths 10290%num ltac:(do 17 right; left;reflexivity)). Qed.
Lemma t12407:TE.vtyp 12407%num te=Fuint 64.
Proof. exact (widths 12407%num ltac:(do 18 right; left;reflexivity)). Qed.
Lemma t12405:TE.vtyp 12405%num te=Fuint 64.
Proof. exact (widths 12405%num ltac:(do 19 right; left;reflexivity)). Qed.
Lemma t40939:TE.vtyp 40939%num te=Fuint 64.
Proof. exact (widths 40939%num ltac:(do 20 right; left;reflexivity)). Qed.
Lemma t21073:TE.vtyp 21073%num te=Fuint 64.
Proof. exact (widths 21073%num ltac:(do 21 right; left;reflexivity)). Qed.
Lemma t40825:TE.vtyp 40825%num te=Fuint 64.
Proof. exact (widths 40825%num ltac:(do 22 right; left;reflexivity)). Qed.
Lemma t21070:TE.vtyp 21070%num te=Fuint 64.
Proof. exact (widths 21070%num ltac:(do 23 right; left;reflexivity)). Qed.
Lemma m21498:List.In lo_module_0_stmt_21498 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_21498 ltac:(left;reflexivity)). Qed.
Lemma m21499:List.In lo_module_0_stmt_21499 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_21499 ltac:(do 1 right; left;reflexivity)). Qed.
Lemma m21500:List.In lo_module_0_stmt_21500 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_21500 ltac:(do 2 right; left;reflexivity)). Qed.
Lemma m92731:List.In lo_module_0_stmt_92731 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_92731 ltac:(do 3 right; left;reflexivity)). Qed.
Lemma m89737:List.In lo_module_0_stmt_89737 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_89737 ltac:(do 4 right; left;reflexivity)). Qed.
Lemma m89738:List.In lo_module_0_stmt_89738 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_89738 ltac:(do 5 right; left;reflexivity)). Qed.
Lemma m89739:List.In lo_module_0_stmt_89739 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_89739 ltac:(do 6 right; left;reflexivity)). Qed.
Lemma m89740:List.In lo_module_0_stmt_89740 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_89740 ltac:(do 7 right; left;reflexivity)). Qed.
Lemma m89741:List.In lo_module_0_stmt_89741 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_89741 ltac:(do 8 right; left;reflexivity)). Qed.
Lemma m89742:List.In lo_module_0_stmt_89742 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_89742 ltac:(do 9 right; left;reflexivity)). Qed.
Lemma m21501:List.In lo_module_0_stmt_21501 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_21501 ltac:(do 10 right; left;reflexivity)). Qed.
Lemma m21513:List.In lo_module_0_stmt_21513 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_21513 ltac:(do 11 right; left;reflexivity)). Qed.
Lemma m21509:List.In lo_module_0_stmt_21509 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_21509 ltac:(do 12 right; left;reflexivity)). Qed.
Lemma m20190:List.In lo_module_0_stmt_20190 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_20190 ltac:(do 13 right; left;reflexivity)). Qed.
Lemma m89262:List.In lo_module_0_stmt_89262 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_89262 ltac:(do 14 right; left;reflexivity)). Qed.
Lemma m89263:List.In lo_module_0_stmt_89263 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_89263 ltac:(do 15 right; left;reflexivity)). Qed.
Lemma m64121:List.In lo_module_0_stmt_64121 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_64121 ltac:(do 16 right; left;reflexivity)). Qed.
Lemma m64247:List.In lo_module_0_stmt_64247 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_64247 ltac:(do 17 right; left;reflexivity)). Qed.
Lemma m64120:List.In lo_module_0_stmt_64120 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_64120 ltac:(do 18 right; left;reflexivity)). Qed.
Lemma m64246:List.In lo_module_0_stmt_64246 lo_module_0_stmts.
Proof. exact (in_nodes lo_module_0_stmt_64246 ltac:(do 19 right; left;reflexivity)). Qed.
Import CSRPortData.CSRPortData ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma gate o c a b:
 N.final_node_equation choices phase [::] te x o (@Emux VarOrder.T (ref c) (ref a) (ref b)) ->
 TE.vtyp a te=Fuint 64 -> TE.vtyp b te=Fuint 64 ->
 Store.acc o x=(if active x c then norm (Store.acc a x) else norm (Store.acc b x)).
Proof.
 move=> E A B. have [_ V]:=CSRZero.CSRZero.node choices phase [::] te x _ _ E Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr ref] in V. rewrite A B in V.
 have D:C.value (@Emux VarOrder.T (ref c) (ref a) (ref b)) x te =
   (if active x c then Store.acc a x else Store.acc b x).
 { unfold C.value,ref. simpl. rewrite A B. by rewrite /active /= !zext0. }
 rewrite D in V. case:(active x c) V=>V;exact V.
Qed.
Lemma cycle_on: Store.acc 77889%num x=[::true].
Proof.
 have [T0 A0]:=CSRZero.CSRZero.node _ _ _ _ _ _ _ (S.nodes snap _ _ m21498) Logic.eq_refl.
 have [T1 A1]:=CSRZero.CSRZero.node _ _ _ _ _ _ _ (S.nodes snap _ _ m21499) Logic.eq_refl.
 rewrite value_ref in A1. cbn [LoFirrtl.type_of_fexpr] in T1,A1. rewrite T0 A0 in A1. rewrite T0 in T1.
 have [T2 A2]:=CSRZero.CSRZero.node _ _ _ _ _ _ _ (S.nodes snap _ _ m21500) Logic.eq_refl.
 rewrite value_ref in A2. cbn [LoFirrtl.type_of_fexpr] in T2,A2. rewrite T1 A1 in A2. rewrite T1 in T2.
 rewrite A2. reflexivity.
Qed.
Lemma double_off: Store.acc 9610%num x=[::false].
Proof.
 have [T0 A0]:=CSRZero.CSRZero.node _ _ _ _ _ _ _ (S.nodes snap _ _ m92731) Logic.eq_refl.
 rewrite A0. reflexivity.
Qed.
Lemma zero_c: Store.acc 11877%num x=zeros 64.
Proof.
 have [T0 A0]:=CSRZero.CSRZero.node _ _ _ _ _ _ _ (S.nodes snap _ _ m89737) Logic.eq_refl.
 have [T1 A1]:=CSRZero.CSRZero.node _ _ _ _ _ _ _ (S.nodes snap _ _ m89738) Logic.eq_refl.
 rewrite value_ref in A1. cbn [LoFirrtl.type_of_fexpr] in T1,A1. rewrite T0 A0 in A1. rewrite T0 in T1.
 have [T2 A2]:=CSRZero.CSRZero.node _ _ _ _ _ _ _ (S.nodes snap _ _ m89739) Logic.eq_refl.
 rewrite value_ref in A2. cbn [LoFirrtl.type_of_fexpr] in T2,A2. rewrite T1 A1 in A2. rewrite T1 in T2.
 rewrite A2. reflexivity.
Qed.
Lemma zero_i: Store.acc 11875%num x=zeros 64.
Proof.
 have [T0 A0]:=CSRZero.CSRZero.node _ _ _ _ _ _ _ (S.nodes snap _ _ m89740) Logic.eq_refl.
 have [T1 A1]:=CSRZero.CSRZero.node _ _ _ _ _ _ _ (S.nodes snap _ _ m89741) Logic.eq_refl.
 rewrite value_ref in A1. cbn [LoFirrtl.type_of_fexpr] in T1,A1. rewrite T0 A0 in A1. rewrite T0 in T1.
 have [T2 A2]:=CSRZero.CSRZero.node _ _ _ _ _ _ _ (S.nodes snap _ _ m89742) Logic.eq_refl.
 rewrite value_ref in A2. cbn [LoFirrtl.type_of_fexpr] in T2,A2. rewrite T1 A1 in A2. rewrite T1 in T2.
 rewrite A2. reflexivity.
Qed.
Lemma single:Store.acc 77877%num x=[::false].
Proof. rewrite (path_value snap _ _ _ _ p77877) double_off. reflexivity. Qed.
Lemma cycle:Store.acc 76655%num x=norm (Store.acc 77888%num x).
Proof.
 rewrite (gate _ _ _ _ (S.nodes snap _ _ m21501) t77888 t77887) /active cycle_on. reflexivity.
Qed.
Lemma instret:Store.acc 76651%num x=
 if active x 77881%num then norm (Store.acc 77880%num x)
 else if active x 79083%num then norm (Store.acc 79082%num x) else norm (Store.acc 76652%num x).
Proof.
 have D:active x 77877%num=false by rewrite /active single.
 rewrite (gate _ _ _ _ (S.nodes snap _ _ m21513) t77876 t77875) D.
 rewrite (gate _ _ _ _ (S.nodes snap _ _ m21509) t77880 t77879).
 rewrite (gate _ _ _ _ (S.nodes snap _ _ m20190) t79082 t76652).
 by case:(active x 77881%num);case:(active x 79083%num);rewrite !twice.
Qed.
Lemma pin11876:Store.acc 11876%num x=
 if active x 11610%num then norm (Store.acc 40939%num x) else norm (Store.acc 11327%num x).
Proof.
 have Off:active x 10430%num=false by rewrite /active (CSRPortCursorBase.CSRPortCursorBase.no_sync snap).
 have [_ A]:=CSRZero.CSRZero.node _ _ _ _ _ _ _ (S.nodes snap _ _ m64121) Logic.eq_refl.
 change (Store.acc 13667%num x=C.fit (TE.vtyp 40938%num te) (Store.acc 40938%num x)) in A.
 rewrite t40938 in A.
 rewrite (gate _ _ _ _ (S.nodes snap _ _ m89262) t10291 t12407) Off.
 rewrite (path_value snap _ _ _ _ p12407) A (gate _ _ _ _ (S.nodes snap _ _ m64120) t40939 t21073).
 rewrite (path_value snap _ _ _ _ p21073).
 change (norm (norm (norm (if active x 11610%num then norm (Store.acc 40939%num x) else norm (norm (Store.acc 11327%num x)))))=if active x 11610%num then norm (Store.acc 40939%num x) else norm (Store.acc 11327%num x)).
 by case:(active x 11610%num);rewrite !twice.
Qed.
Lemma pin11874:Store.acc 11874%num x=
 if active x 11610%num then norm (Store.acc 40825%num x) else norm (Store.acc 11325%num x).
Proof.
 have Off:active x 10430%num=false by rewrite /active (CSRPortCursorBase.CSRPortCursorBase.no_sync snap).
 have [_ A]:=CSRZero.CSRZero.node _ _ _ _ _ _ _ (S.nodes snap _ _ m64247) Logic.eq_refl.
 change (Store.acc 13666%num x=C.fit (TE.vtyp 40824%num te) (Store.acc 40824%num x)) in A.
 rewrite t40824 in A.
 rewrite (gate _ _ _ _ (S.nodes snap _ _ m89263) t10290 t12405) Off.
 rewrite (path_value snap _ _ _ _ p12405) A (gate _ _ _ _ (S.nodes snap _ _ m64246) t40825 t21070).
 rewrite (path_value snap _ _ _ _ p21070).
 change (norm (norm (norm (if active x 11610%num then norm (Store.acc 40825%num x) else norm (norm (Store.acc 11325%num x)))))=if active x 11610%num then norm (Store.acc 40825%num x) else norm (Store.acc 11325%num x)).
 by case:(active x 11610%num);rewrite !twice.
Qed.
End Edge.
Import CSRPortData.CSRPortData.
Definition issued (b:bank) (x:Store.t):option bits:=
 if active x (match b with DCycle|DInstret=>76042%num|_=>10444%num end) then Some (zeros 64)
 else match b with
 | DCycle=>Some (Store.acc 77888%num x)
 | DInstret=>if active x 77881%num then Some (Store.acc 77880%num x)
    else if active x 79083%num then Some (Store.acc 79082%num x) else None
 | RCycle=>if active x 11610%num then Some (Store.acc 40939%num x) else None
 | RInstret=>if active x 11610%num then Some (Store.acc 40825%num x) else None
 end.
Definition replay b:=LatestVisibleWrite.latest (issued b) norm (zeros 64).
Lemma normalized b past: norm (replay b past)=replay b past.
Proof.
 unfold replay. elim:past=>[|h t IH];first reflexivity.
 cbn [LatestVisibleWrite.latest]. case:(issued b h)=>[a|];[exact (twice a)|exact IH].
Qed.
Lemma rst64 te x y: TE.vtyp y te=Fuint 64 ->
 norm (C.value (@Emux VarOrder.T (ref 76042%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) (ref y)) x te)=
 if active x 76042%num then zeros 64 else norm (Store.acc y x).
Proof.
 move=> T. unfold C.value,ref. simpl. rewrite T /active /= !zext0.
 by case:(is_zero (Store.acc 76042%num x)).
Qed.
Lemma reset64 te x y z: TE.vtyp y te=Fuint 64 -> TE.vtyp z te=Fuint 64 -> Store.acc y x=zeros 64 ->
 norm (C.value (@Emux VarOrder.T (ref 10444%num) (ref y) (ref z)) x te)=
 if active x 10444%num then zeros 64 else norm (Store.acc z x).
Proof.
 move=> T U Z. unfold C.value,ref. simpl. rewrite T U Z /active /= !zext0.
 by case:(is_zero (Store.acc 10444%num x)).
Qed.
Lemma update {choices phase previous input states} (v:edge_view choices phase previous input states) b:
 Store.acc (reg b) (C.next_registers (view_state v))=
 norm (resolve (issued b (lane_store v)) (Store.acc (reg b) (lane_store v))).
Proof.
 have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 rewrite (next v b). unfold lane_store,issued. destruct b;cbn [body reg width].
 - unfold RFJointCounterEdges.width. fold norm. rewrite (rst64 _ _ _ (t76655 Snap)) (cycle Snap).
   case:(active (C.current_values (view_state v)) 76042%num);first reflexivity.
   exact (twice _).
 - unfold RFJointCounterEdges.width. fold norm. rewrite (rst64 _ _ _ (t76651 Snap)) (instret Snap).
   case:(active (C.current_values (view_state v)) 76042%num);first reflexivity.
   case:(active (C.current_values (view_state v)) 77881%num);case:(active (C.current_values (view_state v)) 79083%num);exact (twice _).
 - unfold RFJointCounterEdges.width. fold norm. rewrite (reset64 _ _ _ _ (t11877 Snap) (t11876 Snap) (zero_c Snap)) (pin11876 Snap).
   case:(active (C.current_values (view_state v)) 10444%num);first reflexivity.
   case:(active (C.current_values (view_state v)) 11610%num);exact (twice _).
 - unfold RFJointCounterEdges.width. fold norm. rewrite (reset64 _ _ _ _ (t11875 Snap) (t11874 Snap) (zero_i Snap)) (pin11874 Snap).
   case:(active (C.current_values (view_state v)) 10444%num);first reflexivity.
   case:(active (C.current_values (view_state v)) 11610%num);exact (twice _).
Qed.
Theorem history choices input initial xs final past b:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true=Some initial ->
 RFObservation.logged choices initial xs final past ->
 exists state,C.state_at [::] final=Some state /\
   Store.acc (reg b) (C.next_registers state)=replay b past.
Proof.
 move=> Init Log. induction Log as [|p prev prior sample states st Log IH Eval Root].
 - have [state [Here [_ Z]]]:=RFJointCounterEdges.initial _ _ _ b Init.
   exists state. exact (conj Here Z).
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 have [old [Top Held]]:=IH.
 have Read:=Logic.eq_trans (carry v b old Top) Held.
 exists (view_state v). split;first exact (view_root v).
 rewrite (update v b) Read.
 change (norm (resolve (issued b (lane_store v)) (replay b prior))=replay b (lane_store v::prior)).
 unfold replay. cbn [LatestVisibleWrite.latest].
 case:(issued b (lane_store v))=>[payload|];first reflexivity.
 exact (normalized b prior).
Qed.
Theorem previous choices input initial xs final x past b:
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] input true=Some initial ->
 RFObservation.logged choices initial xs final (x::past) ->
 Store.acc (reg b) x=replay b past.
Proof.
 move=> Init Log. inversion Log as [|p prev prior sample states st Earlier Eval Root];subst.
 have [v _]:=successful_edge_view _ _ _ _ _ Eval.
 rewrite (view_root v) in Root. have E:=Some_inj Root. subst st.
 have [old [Top Held]]:=history _ _ _ _ _ _ b Init Earlier.
 exact (Logic.eq_trans (carry v b old Top) Held).
Qed.
End RFJointCounterPins.

Definition counter_edges_audit :=
 (@RFJointCounterPins.cycle_on,
  @RFJointCounterPins.single,
  @RFJointCounterPins.cycle,
  @RFJointCounterPins.instret,
  @RFJointCounterPins.pin11876,
  @RFJointCounterPins.pin11874,
  @RFJointCounterPins.update,
  @RFJointCounterPins.history,
  @RFJointCounterPins.previous).
Print Assumptions counter_edges_audit.
