From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import CheckerRows CheckerWiring.
Import CheckerRows.CheckerRows.

(* Positions refer to the generated module, starting at zero. Each row
   contains the DUT source and path, followed by the reference source and path. *)
Definition route_event_exceptionInst := Route event_exceptionInst
  76600%num [::92650;93308;92986;94223;93838;23219;22573;22552]
  13842%num [::90153;88471].
Definition route_event_exceptionPC := Route event_exceptionPC
  76602%num [::92649;93307;92985;94222;93837;23218;22572;22551]
  13843%num [::90152;88470].
Definition route_event_cause := Route event_cause
  76921%num [::92648;93306;92984;94221;93836;23217;22571]
  13844%num [::90151;88469].
Definition route_event_intrNO := Route event_intrNO
  76922%num [::92647;93305;92983;94220;93835;23216;22570]
  13845%num [::90150;88468].
Definition route_event_valid := Route event_valid
  76611%num [::92646;93304;92982;94219;93834;23215;22569;22548]
  13846%num [::90149;88467].
Definition route_CSR_pmpaddr3 := Route CSR_pmpaddr3
  76538%num [::92453;93110;92789;94267;93640;23263;22617;22107]
  13728%num [::90536;88585].
Definition route_CSR_pmpaddr2 := Route CSR_pmpaddr2
  76540%num [::92452;93109;92788;94266;93639;23262;22616;22106]
  13729%num [::90535;88584].
Definition route_CSR_pmpaddr1 := Route CSR_pmpaddr1
  76542%num [::92451;93108;92787;94265;93638;23261;22615;22105]
  13730%num [::90534;88583].
Definition route_CSR_pmpaddr0 := Route CSR_pmpaddr0
  76544%num [::92450;93107;92786;94264;93637;23260;22614;22104]
  13731%num [::90533;88582].
Definition route_CSR_pmpcfg3 := Route CSR_pmpcfg3
  76546%num [::92437;93094;92773;94251;93624;23247;22601;22079]
  13744%num [::90520;88569].
Definition route_CSR_pmpcfg2 := Route CSR_pmpcfg2
  76548%num [::92436;93093;92772;94250;93623;23246;22600;22078]
  13745%num [::90519;88568].
Definition route_CSR_pmpcfg1 := Route CSR_pmpcfg1
  76550%num [::92435;93092;92771;94249;93622;23245;22599;22077]
  13746%num [::90518;88567].
Definition route_CSR_pmpcfg0 := Route CSR_pmpcfg0
  76552%num [::92434;93091;92770;94248;93621;23244;22598;22076]
  13747%num [::90517;88566].
Definition route_CSR_satp := Route CSR_satp
  76554%num [::92643;93300;92979;94457;93830;23453;22807;22480]
  13538%num [::90726;88775].
Definition route_CSR_sscratch := Route CSR_sscratch
  76556%num [::92639;93296;92975;94453;93826;23449;22803;22476]
  13542%num [::90722;88771].
Definition route_CSR_sip := Route CSR_sip
  76576%num [::92428;93085;92764;94242;93615;23238;22592;22066]
  13753%num [::90511;88560].
Definition route_CSR_sie := Route CSR_sie
  76574%num [::92420;93077;92756;94234;93607;23230;22584;22056]
  13761%num [::90503;88552].
Definition route_CSR_sstatus := Route CSR_sstatus
  76588%num [::92416;93073;92752;94230;93603;23226;22580;22052]
  13765%num [::90499;88548].
Definition route_CSR_stval := Route CSR_stval
  76558%num [::92642;93299;92978;94456;93829;23452;22806;22479]
  13539%num [::90725;88774].
Definition route_CSR_sepc := Route CSR_sepc
  76560%num [::92640;93297;92976;94454;93827;23450;22804;22477]
  13541%num [::90723;88772].
Definition route_CSR_stvec := Route CSR_stvec
  76562%num [::92635;93292;92971;94449;93822;23445;22799;22470]
  13546%num [::90718;88767].
Definition route_CSR_scause := Route CSR_scause
  76564%num [::92641;93298;92977;94455;93828;23451;22805;22478]
  13540%num [::90724;88773].
Definition route_CSR_scounteren := Route CSR_scounteren
  76566%num [::92636;93293;92972;94450;93823;23446;22800;22471]
  13545%num [::90719;88768].
Definition route_CSR_mideleg := Route CSR_mideleg
  76578%num [::92419;93076;92755;94233;93606;23229;22583;22055]
  13762%num [::90502;88551].
Definition route_CSR_medeleg := Route CSR_medeleg
  76580%num [::92418;93075;92754;94232;93605;23228;22582;22054]
  13763%num [::90501;88550].
Definition route_CSR_mtval := Route CSR_mtval
  76568%num [::92429;93086;92765;94243;93616;23239;22593;22067]
  13752%num [::90512;88561].
Definition route_CSR_mcause := Route CSR_mcause
  76570%num [::92427;93084;92763;94241;93614;23237;22591;22065]
  13754%num [::90510;88559].
Definition route_CSR_mepc := Route CSR_mepc
  76572%num [::92426;93083;92762;94240;93613;23236;22590;22064]
  13755%num [::90509;88558].
Definition route_CSR_mie := Route CSR_mie
  76574%num [::92420;93077;92756;94234;93607;23230;22584;22056]
  13761%num [::90503;88552].
Definition route_CSR_mip := Route CSR_mip
  76576%num [::92428;93085;92764;94242;93615;23238;22592;22066]
  13753%num [::90511;88560].
Definition route_CSR_mcounteren := Route CSR_mcounteren
  76582%num [::92422;93079;92758;94236;93609;23232;22586;22058]
  13759%num [::90505;88554].
Definition route_CSR_mtvec := Route CSR_mtvec
  76584%num [::92421;93078;92757;94235;93608;23231;22585;22057]
  13760%num [::90504;88553].
Definition route_CSR_mscratch := Route CSR_mscratch
  76586%num [::92425;93082;92761;94239;93612;23235;22589;22063]
  13756%num [::90508;88557].
Definition route_CSR_mstatus := Route CSR_mstatus
  76588%num [::92416;93073;92752;94230;93603;23226;22580;22052]
  13765%num [::90499;88548].
Definition route_CSR_mhartid := Route CSR_mhartid
  76590%num [::92414;93071;92750;94228;93601;23224;22578;22049]
  13767%num [::90497;88546].
Definition route_CSR_mimpid := Route CSR_mimpid
  76592%num [::92413;93070;92749;94227;93600;23223;22577;22048]
  13768%num [::90496;88545].
Definition route_CSR_marchid := Route CSR_marchid
  76594%num [::92412;93069;92748;94226;93599;23222;22576;22047]
  13769%num [::90495;88544].
Definition route_CSR_mvendorid := Route CSR_mvendorid
  76917%num [::92411;93068;92747;94225;93598;23221;22575]
  13770%num [::90494;88543].
Definition route_CSR_misa := Route CSR_misa
  76598%num [::92417;93074;92753;94231;93604;23227;22581;22053]
  13764%num [::90500;88549].
Definition route_RF_next_31 := Route RF_next_31
  81076%num [::92409;93067;92745;94218;93871;16915;16822]
  13772%num [::90492;88541].
Definition route_RF_next_30 := Route RF_next_30
  81079%num [::92408;93066;92744;94217;93870;16914;16821]
  13773%num [::90491;88540].
Definition route_RF_next_29 := Route RF_next_29
  81082%num [::92407;93065;92743;94216;93869;16913;16820]
  13774%num [::90490;88539].
Definition route_RF_next_28 := Route RF_next_28
  81085%num [::92406;93064;92742;94215;93868;16912;16819]
  13775%num [::90489;88538].
Definition route_RF_next_27 := Route RF_next_27
  81088%num [::92405;93063;92741;94214;93867;16911;16818]
  13776%num [::90488;88537].
Definition route_RF_next_26 := Route RF_next_26
  81091%num [::92404;93062;92740;94213;93866;16910;16817]
  13777%num [::90487;88536].
Definition route_RF_next_25 := Route RF_next_25
  81094%num [::92403;93061;92739;94212;93865;16909;16816]
  13778%num [::90486;88535].
Definition route_RF_next_24 := Route RF_next_24
  81097%num [::92402;93060;92738;94211;93864;16908;16815]
  13779%num [::90485;88534].
Definition route_RF_next_23 := Route RF_next_23
  81100%num [::92401;93059;92737;94210;93863;16907;16814]
  13780%num [::90484;88533].
Definition route_RF_next_22 := Route RF_next_22
  81103%num [::92400;93058;92736;94209;93862;16906;16813]
  13781%num [::90483;88532].
Definition route_RF_next_21 := Route RF_next_21
  81106%num [::92399;93057;92735;94208;93861;16905;16812]
  13782%num [::90482;88531].
Definition route_RF_next_20 := Route RF_next_20
  81109%num [::92398;93056;92734;94207;93860;16904;16811]
  13783%num [::90481;88530].
Definition route_RF_next_19 := Route RF_next_19
  81112%num [::92397;93055;92733;94206;93859;16903;16810]
  13784%num [::90480;88529].
Definition route_RF_next_18 := Route RF_next_18
  81115%num [::92396;93054;92732;94205;93858;16902;16809]
  13785%num [::90479;88528].
Definition route_RF_next_17 := Route RF_next_17
  81118%num [::92395;93053;92731;94204;93857;16901;16808]
  13786%num [::90478;88527].
Definition route_RF_next_16 := Route RF_next_16
  81121%num [::92394;93052;92730;94203;93856;16900;16807]
  13787%num [::90477;88526].
Definition route_RF_next_15 := Route RF_next_15
  81124%num [::92393;93051;92729;94202;93855;16899;16806]
  13788%num [::90476;88525].
Definition route_RF_next_14 := Route RF_next_14
  81127%num [::92392;93050;92728;94201;93854;16898;16805]
  13789%num [::90475;88524].
Definition route_RF_next_13 := Route RF_next_13
  81130%num [::92391;93049;92727;94200;93853;16897;16804]
  13790%num [::90474;88523].
Definition route_RF_next_12 := Route RF_next_12
  81133%num [::92390;93048;92726;94199;93852;16896;16803]
  13791%num [::90473;88522].
Definition route_RF_next_11 := Route RF_next_11
  81136%num [::92389;93047;92725;94198;93851;16895;16802]
  13792%num [::90472;88521].
Definition route_RF_next_10 := Route RF_next_10
  81139%num [::92388;93046;92724;94197;93850;16894;16801]
  13793%num [::90471;88520].
Definition route_RF_next_9 := Route RF_next_9
  81142%num [::92387;93045;92723;94196;93849;16893;16800]
  13794%num [::90470;88519].
Definition route_RF_next_8 := Route RF_next_8
  81145%num [::92386;93044;92722;94195;93848;16892;16799]
  13795%num [::90469;88518].
Definition route_RF_next_7 := Route RF_next_7
  81148%num [::92385;93043;92721;94194;93847;16891;16798]
  13796%num [::90468;88517].
Definition route_RF_next_6 := Route RF_next_6
  81151%num [::92384;93042;92720;94193;93846;16890;16797]
  13797%num [::90467;88516].
Definition route_RF_next_5 := Route RF_next_5
  81154%num [::92383;93041;92719;94192;93845;16889;16796]
  13798%num [::90466;88515].
Definition route_RF_next_4 := Route RF_next_4
  81157%num [::92382;93040;92718;94191;93844;16888;16795]
  13799%num [::90465;88514].
Definition route_RF_next_3 := Route RF_next_3
  81160%num [::92381;93039;92717;94190;93843;16887;16794]
  13800%num [::90464;88513].
Definition route_RF_next_2 := Route RF_next_2
  81163%num [::92380;93038;92716;94189;93842;16886;16793]
  13801%num [::90463;88512].
Definition route_RF_next_1 := Route RF_next_1
  81166%num [::92379;93037;92715;94188;93841;16885;16792]
  13802%num [::90462;88511].
Definition route_RF_next_0 := Route RF_next_0
  81205%num [::92378;93036;92714;94187;93840;16884]
  13803%num [::90461;88510].
Definition route_PC_now := Route PC_now
  8988%num [::92375;93033]
  11601%num [::90191].
Definition route_TLB_Anotherread_2_addr := Route TLB_Anotherread_2_addr
  10750%num [::91669]
  13827%num [::90168;88486].
Definition route_TLB_Anotherread_1_addr := Route TLB_Anotherread_1_addr
  10821%num [::91585]
  13830%num [::90165;88483].
Definition route_TLB_Anotherread_0_addr := Route TLB_Anotherread_0_addr
  10892%num [::91501]
  13833%num [::90162;88480].
Definition route_store_width := Route store_width
  10960%num [::91419]
  13836%num [::90159;88477].
Definition route_store_addr := Route store_addr
  10962%num [::91417]
  13837%num [::90158;88476].
Definition route_load_width := Route load_width
  11030%num [::91335]
  13839%num [::90156;88474].
Definition route_load_addr := Route load_addr
  11032%num [::91333]
  13840%num [::90155;88473].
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
