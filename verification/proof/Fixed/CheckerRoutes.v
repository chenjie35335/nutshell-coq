From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.

From NutFixed Require Import CheckerRows CheckerWiring.
Import CheckerRows.CheckerRows.

(* Positions refer to the generated module, starting at zero. Each row
   contains the DUT source and path, followed by the reference source and path. *)
Definition route_event_exceptionInst := Route event_exceptionInst
  76612%num [::92668;93326;93004;94241;93856;23225;22579;22558]
  13842%num [::90171;88489].
Definition route_event_exceptionPC := Route event_exceptionPC
  76614%num [::92667;93325;93003;94240;93855;23224;22578;22557]
  13843%num [::90170;88488].
Definition route_event_cause := Route event_cause
  76933%num [::92666;93324;93002;94239;93854;23223;22577]
  13844%num [::90169;88487].
Definition route_event_intrNO := Route event_intrNO
  76934%num [::92665;93323;93001;94238;93853;23222;22576]
  13845%num [::90168;88486].
Definition route_event_valid := Route event_valid
  76623%num [::92664;93322;93000;94237;93852;23221;22575;22554]
  13846%num [::90167;88485].
Definition route_CSR_pmpaddr3 := Route CSR_pmpaddr3
  76550%num [::92471;93128;92807;94285;93658;23269;22623;22113]
  13728%num [::90554;88603].
Definition route_CSR_pmpaddr2 := Route CSR_pmpaddr2
  76552%num [::92470;93127;92806;94284;93657;23268;22622;22112]
  13729%num [::90553;88602].
Definition route_CSR_pmpaddr1 := Route CSR_pmpaddr1
  76554%num [::92469;93126;92805;94283;93656;23267;22621;22111]
  13730%num [::90552;88601].
Definition route_CSR_pmpaddr0 := Route CSR_pmpaddr0
  76556%num [::92468;93125;92804;94282;93655;23266;22620;22110]
  13731%num [::90551;88600].
Definition route_CSR_pmpcfg3 := Route CSR_pmpcfg3
  76558%num [::92455;93112;92791;94269;93642;23253;22607;22085]
  13744%num [::90538;88587].
Definition route_CSR_pmpcfg2 := Route CSR_pmpcfg2
  76560%num [::92454;93111;92790;94268;93641;23252;22606;22084]
  13745%num [::90537;88586].
Definition route_CSR_pmpcfg1 := Route CSR_pmpcfg1
  76562%num [::92453;93110;92789;94267;93640;23251;22605;22083]
  13746%num [::90536;88585].
Definition route_CSR_pmpcfg0 := Route CSR_pmpcfg0
  76564%num [::92452;93109;92788;94266;93639;23250;22604;22082]
  13747%num [::90535;88584].
Definition route_CSR_satp := Route CSR_satp
  76566%num [::92661;93318;92997;94475;93848;23459;22813;22486]
  13538%num [::90744;88793].
Definition route_CSR_sscratch := Route CSR_sscratch
  76568%num [::92657;93314;92993;94471;93844;23455;22809;22482]
  13542%num [::90740;88789].
Definition route_CSR_sip := Route CSR_sip
  76588%num [::92446;93103;92782;94260;93633;23244;22598;22072]
  13753%num [::90529;88578].
Definition route_CSR_sie := Route CSR_sie
  76586%num [::92438;93095;92774;94252;93625;23236;22590;22062]
  13761%num [::90521;88570].
Definition route_CSR_sstatus := Route CSR_sstatus
  76600%num [::92434;93091;92770;94248;93621;23232;22586;22058]
  13765%num [::90517;88566].
Definition route_CSR_stval := Route CSR_stval
  76570%num [::92660;93317;92996;94474;93847;23458;22812;22485]
  13539%num [::90743;88792].
Definition route_CSR_sepc := Route CSR_sepc
  76572%num [::92658;93315;92994;94472;93845;23456;22810;22483]
  13541%num [::90741;88790].
Definition route_CSR_stvec := Route CSR_stvec
  76574%num [::92653;93310;92989;94467;93840;23451;22805;22476]
  13546%num [::90736;88785].
Definition route_CSR_scause := Route CSR_scause
  76576%num [::92659;93316;92995;94473;93846;23457;22811;22484]
  13540%num [::90742;88791].
Definition route_CSR_scounteren := Route CSR_scounteren
  76578%num [::92654;93311;92990;94468;93841;23452;22806;22477]
  13545%num [::90737;88786].
Definition route_CSR_mideleg := Route CSR_mideleg
  76590%num [::92437;93094;92773;94251;93624;23235;22589;22061]
  13762%num [::90520;88569].
Definition route_CSR_medeleg := Route CSR_medeleg
  76592%num [::92436;93093;92772;94250;93623;23234;22588;22060]
  13763%num [::90519;88568].
Definition route_CSR_mtval := Route CSR_mtval
  76580%num [::92447;93104;92783;94261;93634;23245;22599;22073]
  13752%num [::90530;88579].
Definition route_CSR_mcause := Route CSR_mcause
  76582%num [::92445;93102;92781;94259;93632;23243;22597;22071]
  13754%num [::90528;88577].
Definition route_CSR_mepc := Route CSR_mepc
  76584%num [::92444;93101;92780;94258;93631;23242;22596;22070]
  13755%num [::90527;88576].
Definition route_CSR_mie := Route CSR_mie
  76586%num [::92438;93095;92774;94252;93625;23236;22590;22062]
  13761%num [::90521;88570].
Definition route_CSR_mip := Route CSR_mip
  76588%num [::92446;93103;92782;94260;93633;23244;22598;22072]
  13753%num [::90529;88578].
Definition route_CSR_mcounteren := Route CSR_mcounteren
  76594%num [::92440;93097;92776;94254;93627;23238;22592;22064]
  13759%num [::90523;88572].
Definition route_CSR_mtvec := Route CSR_mtvec
  76596%num [::92439;93096;92775;94253;93626;23237;22591;22063]
  13760%num [::90522;88571].
Definition route_CSR_mscratch := Route CSR_mscratch
  76598%num [::92443;93100;92779;94257;93630;23241;22595;22069]
  13756%num [::90526;88575].
Definition route_CSR_mstatus := Route CSR_mstatus
  76600%num [::92434;93091;92770;94248;93621;23232;22586;22058]
  13765%num [::90517;88566].
Definition route_CSR_mhartid := Route CSR_mhartid
  76602%num [::92432;93089;92768;94246;93619;23230;22584;22055]
  13767%num [::90515;88564].
Definition route_CSR_mimpid := Route CSR_mimpid
  76604%num [::92431;93088;92767;94245;93618;23229;22583;22054]
  13768%num [::90514;88563].
Definition route_CSR_marchid := Route CSR_marchid
  76606%num [::92430;93087;92766;94244;93617;23228;22582;22053]
  13769%num [::90513;88562].
Definition route_CSR_mvendorid := Route CSR_mvendorid
  76929%num [::92429;93086;92765;94243;93616;23227;22581]
  13770%num [::90512;88561].
Definition route_CSR_misa := Route CSR_misa
  76610%num [::92435;93092;92771;94249;93622;23233;22587;22059]
  13764%num [::90518;88567].
Definition route_RF_next_31 := Route RF_next_31
  81088%num [::92427;93085;92763;94236;93889;16921;16828]
  13772%num [::90510;88559].
Definition route_RF_next_30 := Route RF_next_30
  81091%num [::92426;93084;92762;94235;93888;16920;16827]
  13773%num [::90509;88558].
Definition route_RF_next_29 := Route RF_next_29
  81094%num [::92425;93083;92761;94234;93887;16919;16826]
  13774%num [::90508;88557].
Definition route_RF_next_28 := Route RF_next_28
  81097%num [::92424;93082;92760;94233;93886;16918;16825]
  13775%num [::90507;88556].
Definition route_RF_next_27 := Route RF_next_27
  81100%num [::92423;93081;92759;94232;93885;16917;16824]
  13776%num [::90506;88555].
Definition route_RF_next_26 := Route RF_next_26
  81103%num [::92422;93080;92758;94231;93884;16916;16823]
  13777%num [::90505;88554].
Definition route_RF_next_25 := Route RF_next_25
  81106%num [::92421;93079;92757;94230;93883;16915;16822]
  13778%num [::90504;88553].
Definition route_RF_next_24 := Route RF_next_24
  81109%num [::92420;93078;92756;94229;93882;16914;16821]
  13779%num [::90503;88552].
Definition route_RF_next_23 := Route RF_next_23
  81112%num [::92419;93077;92755;94228;93881;16913;16820]
  13780%num [::90502;88551].
Definition route_RF_next_22 := Route RF_next_22
  81115%num [::92418;93076;92754;94227;93880;16912;16819]
  13781%num [::90501;88550].
Definition route_RF_next_21 := Route RF_next_21
  81118%num [::92417;93075;92753;94226;93879;16911;16818]
  13782%num [::90500;88549].
Definition route_RF_next_20 := Route RF_next_20
  81121%num [::92416;93074;92752;94225;93878;16910;16817]
  13783%num [::90499;88548].
Definition route_RF_next_19 := Route RF_next_19
  81124%num [::92415;93073;92751;94224;93877;16909;16816]
  13784%num [::90498;88547].
Definition route_RF_next_18 := Route RF_next_18
  81127%num [::92414;93072;92750;94223;93876;16908;16815]
  13785%num [::90497;88546].
Definition route_RF_next_17 := Route RF_next_17
  81130%num [::92413;93071;92749;94222;93875;16907;16814]
  13786%num [::90496;88545].
Definition route_RF_next_16 := Route RF_next_16
  81133%num [::92412;93070;92748;94221;93874;16906;16813]
  13787%num [::90495;88544].
Definition route_RF_next_15 := Route RF_next_15
  81136%num [::92411;93069;92747;94220;93873;16905;16812]
  13788%num [::90494;88543].
Definition route_RF_next_14 := Route RF_next_14
  81139%num [::92410;93068;92746;94219;93872;16904;16811]
  13789%num [::90493;88542].
Definition route_RF_next_13 := Route RF_next_13
  81142%num [::92409;93067;92745;94218;93871;16903;16810]
  13790%num [::90492;88541].
Definition route_RF_next_12 := Route RF_next_12
  81145%num [::92408;93066;92744;94217;93870;16902;16809]
  13791%num [::90491;88540].
Definition route_RF_next_11 := Route RF_next_11
  81148%num [::92407;93065;92743;94216;93869;16901;16808]
  13792%num [::90490;88539].
Definition route_RF_next_10 := Route RF_next_10
  81151%num [::92406;93064;92742;94215;93868;16900;16807]
  13793%num [::90489;88538].
Definition route_RF_next_9 := Route RF_next_9
  81154%num [::92405;93063;92741;94214;93867;16899;16806]
  13794%num [::90488;88537].
Definition route_RF_next_8 := Route RF_next_8
  81157%num [::92404;93062;92740;94213;93866;16898;16805]
  13795%num [::90487;88536].
Definition route_RF_next_7 := Route RF_next_7
  81160%num [::92403;93061;92739;94212;93865;16897;16804]
  13796%num [::90486;88535].
Definition route_RF_next_6 := Route RF_next_6
  81163%num [::92402;93060;92738;94211;93864;16896;16803]
  13797%num [::90485;88534].
Definition route_RF_next_5 := Route RF_next_5
  81166%num [::92401;93059;92737;94210;93863;16895;16802]
  13798%num [::90484;88533].
Definition route_RF_next_4 := Route RF_next_4
  81169%num [::92400;93058;92736;94209;93862;16894;16801]
  13799%num [::90483;88532].
Definition route_RF_next_3 := Route RF_next_3
  81172%num [::92399;93057;92735;94208;93861;16893;16800]
  13800%num [::90482;88531].
Definition route_RF_next_2 := Route RF_next_2
  81175%num [::92398;93056;92734;94207;93860;16892;16799]
  13801%num [::90481;88530].
Definition route_RF_next_1 := Route RF_next_1
  81178%num [::92397;93055;92733;94206;93859;16891;16798]
  13802%num [::90480;88529].
Definition route_RF_next_0 := Route RF_next_0
  81217%num [::92396;93054;92732;94205;93858;16890]
  13803%num [::90479;88528].
Definition route_PC_now := Route PC_now
  8988%num [::92393;93051]
  11601%num [::90209].
Definition route_TLB_Anotherread_2_addr := Route TLB_Anotherread_2_addr
  10750%num [::91687]
  13827%num [::90186;88504].
Definition route_TLB_Anotherread_1_addr := Route TLB_Anotherread_1_addr
  10821%num [::91603]
  13830%num [::90183;88501].
Definition route_TLB_Anotherread_0_addr := Route TLB_Anotherread_0_addr
  10892%num [::91519]
  13833%num [::90180;88498].
Definition route_store_width := Route store_width
  10960%num [::91437]
  13836%num [::90177;88495].
Definition route_store_addr := Route store_addr
  10962%num [::91435]
  13837%num [::90176;88494].
Definition route_load_width := Route load_width
  11030%num [::91353]
  13839%num [::90174;88492].
Definition route_load_addr := Route load_addr
  11032%num [::91351]
  13840%num [::90173;88491].
Definition routes := [::
 route_event_exceptionInst;
 route_event_exceptionPC;
 route_event_cause;
 route_event_intrNO;
 route_event_valid;
 route_CSR_pmpaddr3;
 route_CSR_pmpaddr2;
 route_CSR_pmpaddr1;
 route_CSR_pmpaddr0;
 route_CSR_pmpcfg3;
 route_CSR_pmpcfg2;
 route_CSR_pmpcfg1;
 route_CSR_pmpcfg0;
 route_CSR_satp;
 route_CSR_sscratch;
 route_CSR_sip;
 route_CSR_sie;
 route_CSR_sstatus;
 route_CSR_stval;
 route_CSR_sepc;
 route_CSR_stvec;
 route_CSR_scause;
 route_CSR_scounteren;
 route_CSR_mideleg;
 route_CSR_medeleg;
 route_CSR_mtval;
 route_CSR_mcause;
 route_CSR_mepc;
 route_CSR_mie;
 route_CSR_mip;
 route_CSR_mcounteren;
 route_CSR_mtvec;
 route_CSR_mscratch;
 route_CSR_mstatus;
 route_CSR_mhartid;
 route_CSR_mimpid;
 route_CSR_marchid;
 route_CSR_mvendorid;
 route_CSR_misa;
 route_RF_next_31;
 route_RF_next_30;
 route_RF_next_29;
 route_RF_next_28;
 route_RF_next_27;
 route_RF_next_26;
 route_RF_next_25;
 route_RF_next_24;
 route_RF_next_23;
 route_RF_next_22;
 route_RF_next_21;
 route_RF_next_20;
 route_RF_next_19;
 route_RF_next_18;
 route_RF_next_17;
 route_RF_next_16;
 route_RF_next_15;
 route_RF_next_14;
 route_RF_next_13;
 route_RF_next_12;
 route_RF_next_11;
 route_RF_next_10;
 route_RF_next_9;
 route_RF_next_8;
 route_RF_next_7;
 route_RF_next_6;
 route_RF_next_5;
 route_RF_next_4;
 route_RF_next_3;
 route_RF_next_2;
 route_RF_next_1;
 route_RF_next_0;
 route_PC_now;
 route_TLB_Anotherread_2_addr;
 route_TLB_Anotherread_1_addr;
 route_TLB_Anotherread_0_addr;
 route_store_width;
 route_store_addr;
 route_load_width;
 route_load_addr].

Lemma all_targets : map target routes = rows.
Proof. reflexivity. Qed.
Lemma all_routes_checked : all (checked_route S.table S.base regs) routes.
Proof. vm_compute. reflexivity. Qed.

Local Opaque lo_module_0_stmts C.reg_ids C.type_env S.table TE.vtyp.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem from_sources path : List.In path routes ->
 (enabled (target path) choices phase state ->
  C.fit (Fuint (width (target path))) (Store.acc (left_source path) s) =
  C.fit (Fuint (width (target path))) (Store.acc (right_source path) s)) ->
 property (target path) choices phase states.
Proof.
 move=> Member Agree.
 have Checked := N.all_list_member _ _ _ _ all_routes_checked Member.
 have [Left Right] := routed_operands snap path Checked.
 apply (from_operands snap (target path)).
 - rewrite -all_targets. apply List.in_map. exact Member.
 - move=> On. rewrite Left Right. exact (Agree On).
Qed.
End Runtime.
Print Assumptions from_sources.
