From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel LoRootInstances LoExpressionFacts.
From NutUpdated Require Import UpdatedStatic CheckerSnapshot.

From NutProof Require Import ParameterizedRFTransitionCone X0ConnectionEquations.
From NutUpdated Require Import CheckerRows.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import CheckerRows.CheckerRows.
From NutUpdated Require Import TLBAddressReference.
Import PageSource.
Module AddressPlan.
Definition id := VarOrder.T.
Definition ref := @Eref VarOrder.T.
Definition lit w := @Econst VarOrder.T (Fuint w) (zeros w).
Definition branch (x:option id) := if x is Some v then ref v else lit 1.
Definition mark := @Snode VarOrder.T.
Definition concat := @Eprim_binop VarOrder.T Bcat.

Inductive op :=
| Page (ppn idx pair wide tmp base va : id) (hi lo top bot:nat)
| Copy (x:id)
| Select (gate:id) (yes no:option id)
| Silence.

Definition code (v:id) o :=
 match o with
 | Page p i a b t src va hi lo top bot =>
   [::mark t (@Eprim_unop VarOrder.T (Uextr hi lo) (ref src));
      mark p (ref t);
      mark i (@Eprim_unop VarOrder.T (Uextr top bot) (ref va));
      mark a (concat (ref p) (ref i));
      mark b (concat (lit 8) (ref a));
      mark v (concat (ref b) (lit 3))]
 | Copy x => [::mark v (ref x)]
 | Select c x y => [::mark v (@Emux VarOrder.T (ref c) (branch x) (branch y))]
 | Silence => [::mark v (lit 64)]
 end.
Definition covered (seen:seq id) (x:option id) := if x is Some v then v \in seen else true.
Definition ready (seen:seq id) o :=
 match o with
 | Page _ _ _ _ _ _ _ hi lo top bot => (hi - lo + 1 == 44) && (top - bot + 1 == 9)
 | Copy x => x \in seen
 | Select c x y => covered seen x && covered seen y && (if x is None then (if y is None then false else true) else true)
 | Silence => true
 end.
Definition plan := seq (id * op).
Fixpoint valid (xs:plan) :=
 match xs with
 | [::] => true
 | (v,o)::rest => ready (map fst rest) o && valid rest
 end.
Fixpoint statements (xs:plan) :=
 match xs with
 | [::] => [::]
 | (v,o)::rest => code v o ++ statements rest
 end.
Definition source := option (bits * bits).
Definition select_word (env:id -> source) (x:option id) := if x is Some v then env v else None.
Definition read (s:Store.t) (env:id -> source) o : source :=
 match o with
 | Page p i _ _ _ _ _ _ _ _ _ => Some (Store.acc p s, Store.acc i s)
 | Copy x => env x
 | Select c x y => if is_zero (Store.acc c s) then select_word env y else select_word env x
 | Silence => None
 end.
Fixpoint resolve (s:Store.t) (xs:plan) : id -> source :=
 match xs with
 | [::] => fun _ => None
 | (v,o)::rest => let env := resolve s rest in fun w => if w == v then read s env o else env w
 end.
End AddressPlan.
Import AddressPlan.

(* Queue 2, Sv39 level 0. Each plan has 19 PTE address constructors. *)
Definition plan2 : plan := [::
 (19032%num, Select 11610%num (Some 19199%num) (Some 19198%num));
 (19199%num, Select 52573%num (Some 52591%num) (Some 52590%num));
 (52591%num, Select 52667%num (Some 52677%num) (Some 52590%num));
 (52677%num, Select 52689%num (Some 52695%num) (Some 52590%num));
 (52695%num, Select 52833%num (Some 52757%num) (Some 52590%num));
 (52590%num, Select 52876%num (Some 52960%num) (Some 52959%num));
 (52960%num, Select 53078%num (Some 53087%num) (Some 52959%num));
 (53087%num, Select 53099%num (Some 53105%num) (Some 52959%num));
 (53105%num, Select 53243%num (Some 53167%num) (Some 52959%num));
 (52959%num, Select 53286%num (Some 53304%num) (Some 53303%num));
 (53304%num, Select 53344%num (Some 53354%num) (Some 53303%num));
 (53354%num, Select 53366%num (Some 53372%num) (Some 53303%num));
 (53372%num, Select 53510%num (Some 53434%num) (Some 53303%num));
 (53303%num, Select 53552%num (Some 53636%num) (Some 53635%num));
 (53636%num, Select 53751%num (Some 53760%num) (Some 53635%num));
 (53760%num, Select 53772%num (Some 53778%num) (Some 53635%num));
 (53778%num, Select 53916%num (Some 53840%num) (Some 53635%num));
 (53635%num, Select 56287%num (Some 56305%num) (Some 56304%num));
 (56305%num, Select 56381%num (Some 56391%num) (Some 56304%num));
 (56391%num, Select 56403%num (Some 56409%num) (Some 56304%num));
 (56409%num, Select 56547%num (Some 56471%num) (Some 56304%num));
 (56304%num, Select 56615%num (Some 56699%num) (Some 56698%num));
 (56699%num, Select 56835%num (Some 56844%num) (Some 56698%num));
 (56844%num, Select 56856%num (Some 56862%num) (Some 56698%num));
 (56862%num, Select 57000%num (Some 56924%num) (Some 56698%num));
 (56698%num, Select 57044%num (Some 57062%num) (Some 57061%num));
 (57062%num, Select 57101%num (Some 57111%num) (Some 57061%num));
 (57111%num, Select 57123%num (Some 57129%num) (Some 57061%num));
 (57129%num, Select 57267%num (Some 57191%num) (Some 57061%num));
 (57061%num, Select 57309%num (Some 57393%num) (Some 57392%num));
 (57393%num, Select 57507%num (Some 57516%num) (Some 57392%num));
 (57516%num, Select 57528%num (Some 57534%num) (Some 57392%num));
 (57534%num, Select 57672%num (Some 57596%num) (Some 57392%num));
 (57392%num, Select 58815%num (Some 58833%num) (Some 58832%num));
 (58833%num, Select 58871%num (Some 58881%num) (Some 58832%num));
 (58881%num, Select 58893%num (Some 58899%num) (Some 58832%num));
 (58899%num, Select 59037%num (Some 58961%num) (Some 58832%num));
 (58832%num, Select 59078%num (Some 59162%num) (Some 59161%num));
 (59162%num, Select 59273%num (Some 59282%num) (Some 59161%num));
 (59282%num, Select 59294%num (Some 59300%num) (Some 59161%num));
 (59300%num, Select 59438%num (Some 59362%num) (Some 59161%num));
 (59161%num, Select 59479%num (Some 59563%num) (Some 59562%num));
 (59563%num, Select 59673%num (Some 59682%num) (Some 59562%num));
 (59682%num, Select 59694%num (Some 59700%num) (Some 59562%num));
 (59700%num, Select 59838%num (Some 59762%num) (Some 59562%num));
 (59562%num, Select 62106%num (Some 62124%num) (Some 62123%num));
 (62124%num, Select 62162%num (Some 62172%num) (Some 62123%num));
 (62172%num, Select 62184%num (Some 62190%num) (Some 62123%num));
 (62190%num, Select 62328%num (Some 62252%num) (Some 62123%num));
 (62123%num, Select 62369%num (Some 62387%num) (Some 62386%num));
 (62387%num, Select 62425%num (Some 62435%num) (Some 62386%num));
 (62435%num, Select 62447%num (Some 62453%num) (Some 62386%num));
 (62453%num, Select 62591%num (Some 62515%num) (Some 62386%num));
 (62386%num, Select 62631%num (Some 62646%num) (Some 62645%num));
 (62646%num, Select 62684%num (Some 62694%num) (Some 62645%num));
 (62694%num, Select 62706%num (Some 62712%num) (Some 62645%num));
 (62712%num, Select 62850%num (Some 62774%num) (Some 62645%num));
 (62645%num, Select 62891%num (Some 62975%num) (Some 62974%num));
 (62975%num, Select 63085%num (Some 63094%num) (Some 62974%num));
 (63094%num, Select 63106%num (Some 63112%num) (Some 62974%num));
 (63112%num, Select 63250%num (Some 63174%num) (Some 62974%num));
 (62974%num, Select 63291%num (Some 63375%num) (Some 63374%num));
 (63375%num, Select 63485%num (Some 63494%num) (Some 63374%num));
 (63494%num, Select 63506%num (Some 63512%num) (Some 63374%num));
 (63512%num, Select 63650%num (Some 63574%num) (Some 63374%num));
 (63374%num, Select 63691%num (Some 63775%num) (Some 63774%num));
 (63775%num, Select 63888%num (Some 63897%num) (Some 63774%num));
 (63897%num, Select 63909%num (Some 63915%num) (Some 63774%num));
 (63915%num, Select 64053%num (Some 63977%num) (Some 63774%num));
 (63774%num, Select 64094%num (Some 64178%num) (Some 64177%num));
 (64178%num, Select 64291%num (Some 64300%num) (Some 64177%num));
 (64300%num, Select 64312%num (Some 64318%num) (Some 64177%num));
 (64318%num, Select 64456%num (Some 64380%num) (Some 64177%num));
 (64177%num, Select 64497%num (Some 64572%num) (Some 19198%num));
 (64572%num, Select 64678%num (Some 64687%num) (Some 19198%num));
 (64687%num, Select 64699%num (Some 64705%num) (Some 19198%num));
 (64705%num, Select 64843%num (Some 64767%num) (Some 19198%num));
 (19198%num, Silence);
 (64767%num, Copy 64844%num);
 (64844%num, Select 64847%num (Some 64846%num) None);
 (64846%num, Select 64850%num None (Some 64849%num));
 (64849%num, Select 64852%num None (Some 64851%num));
 (64851%num, Page 64856%num 64855%num 64854%num 64853%num 72453%num 72451%num 64675%num 53 10 20 12);
 (64380%num, Copy 64457%num);
 (64457%num, Select 64460%num (Some 64459%num) None);
 (64459%num, Select 64463%num None (Some 64462%num));
 (64462%num, Select 64465%num None (Some 64464%num));
 (64464%num, Page 64469%num 64468%num 64467%num 64466%num 72649%num 72647%num 64288%num 53 10 20 12);
 (63977%num, Copy 64054%num);
 (64054%num, Select 64057%num (Some 64056%num) None);
 (64056%num, Select 64060%num None (Some 64059%num));
 (64059%num, Select 64062%num None (Some 64061%num));
 (64061%num, Page 64066%num 64065%num 64064%num 64063%num 72845%num 72843%num 63885%num 53 10 20 12);
 (63574%num, Copy 63651%num);
 (63651%num, Select 63654%num (Some 63653%num) None);
 (63653%num, Select 63657%num None (Some 63656%num));
 (63656%num, Select 63659%num None (Some 63658%num));
 (63658%num, Page 63663%num 63662%num 63661%num 63660%num 73041%num 73039%num 63482%num 53 10 20 12);
 (63174%num, Copy 63251%num);
 (63251%num, Select 63254%num (Some 63253%num) None);
 (63253%num, Select 63257%num None (Some 63256%num));
 (63256%num, Select 63259%num None (Some 63258%num));
 (63258%num, Page 63263%num 63262%num 63261%num 63260%num 73237%num 73235%num 63082%num 53 10 20 12);
 (62774%num, Copy 62851%num);
 (62851%num, Select 62854%num (Some 62853%num) None);
 (62853%num, Select 62857%num None (Some 62856%num));
 (62856%num, Select 62859%num None (Some 62858%num));
 (62858%num, Page 62863%num 62862%num 62861%num 62860%num 70783%num 70781%num 62687%num 53 10 20 12);
 (62515%num, Copy 62592%num);
 (62592%num, Select 62595%num (Some 62594%num) None);
 (62594%num, Select 62598%num None (Some 62597%num));
 (62597%num, Select 62600%num None (Some 62599%num));
 (62599%num, Page 62604%num 62603%num 62602%num 62601%num 70982%num 70980%num 62428%num 53 10 20 12);
 (62252%num, Copy 62329%num);
 (62329%num, Select 62332%num (Some 62331%num) None);
 (62331%num, Select 62335%num None (Some 62334%num));
 (62334%num, Select 62337%num None (Some 62336%num));
 (62336%num, Page 62341%num 62340%num 62339%num 62338%num 71178%num 71176%num 62165%num 53 10 20 12);
 (59762%num, Copy 59839%num);
 (59839%num, Select 59842%num (Some 59841%num) None);
 (59841%num, Select 59845%num None (Some 59844%num));
 (59844%num, Select 59847%num None (Some 59846%num));
 (59846%num, Page 59851%num 59850%num 59849%num 59848%num 73433%num 73431%num 59670%num 53 10 20 12);
 (59362%num, Copy 59439%num);
 (59439%num, Select 59442%num (Some 59441%num) None);
 (59441%num, Select 59445%num None (Some 59444%num));
 (59444%num, Select 59447%num None (Some 59446%num));
 (59446%num, Page 59451%num 59450%num 59449%num 59448%num 73629%num 73627%num 59270%num 53 10 20 12);
 (58961%num, Copy 59038%num);
 (59038%num, Select 59041%num (Some 59040%num) None);
 (59040%num, Select 59044%num None (Some 59043%num));
 (59043%num, Select 59046%num None (Some 59045%num));
 (59045%num, Page 59050%num 59049%num 59048%num 59047%num 71374%num 71372%num 58874%num 53 10 20 12);
 (57596%num, Copy 57673%num);
 (57673%num, Select 57676%num (Some 57675%num) None);
 (57675%num, Select 57679%num None (Some 57678%num));
 (57678%num, Select 57681%num None (Some 57680%num));
 (57680%num, Page 57685%num 57684%num 57683%num 57682%num 74106%num 74104%num 57504%num 53 10 20 12);
 (57191%num, Copy 57268%num);
 (57268%num, Select 57271%num (Some 57270%num) None);
 (57270%num, Select 57274%num None (Some 57273%num));
 (57273%num, Select 57276%num None (Some 57275%num));
 (57275%num, Page 57280%num 57279%num 57278%num 57277%num 71570%num 71568%num 57104%num 53 10 20 12);
 (56924%num, Copy 57001%num);
 (57001%num, Select 57004%num (Some 57003%num) None);
 (57003%num, Select 57007%num None (Some 57006%num));
 (57006%num, Select 57009%num None (Some 57008%num));
 (57008%num, Page 57013%num 57012%num 57011%num 57010%num 74301%num 74299%num 56832%num 53 10 20 12);
 (56471%num, Copy 56548%num);
 (56548%num, Select 56551%num (Some 56550%num) None);
 (56550%num, Select 56554%num None (Some 56553%num));
 (56553%num, Select 56556%num None (Some 56555%num));
 (56555%num, Page 56560%num 56559%num 56558%num 56557%num 71765%num 71763%num 56384%num 53 10 20 12);
 (53840%num, Copy 53917%num);
 (53917%num, Select 53920%num (Some 53919%num) None);
 (53919%num, Select 53923%num None (Some 53922%num));
 (53922%num, Select 53925%num None (Some 53924%num));
 (53924%num, Page 53929%num 53928%num 53927%num 53926%num 74529%num 74527%num 53748%num 53 10 20 12);
 (53434%num, Copy 53511%num);
 (53511%num, Select 53514%num (Some 53513%num) None);
 (53513%num, Select 53517%num None (Some 53516%num));
 (53516%num, Select 53519%num None (Some 53518%num));
 (53518%num, Page 53523%num 53522%num 53521%num 53520%num 71993%num 71991%num 53347%num 53 10 20 12);
 (53167%num, Copy 53244%num);
 (53244%num, Select 53247%num (Some 53246%num) None);
 (53246%num, Select 53250%num None (Some 53249%num));
 (53249%num, Select 53252%num None (Some 53251%num));
 (53251%num, Page 53256%num 53255%num 53254%num 53253%num 74724%num 74722%num 53075%num 53 10 20 12);
 (52757%num, Copy 52834%num);
 (52834%num, Select 52837%num (Some 52836%num) None);
 (52836%num, Select 52840%num None (Some 52839%num));
 (52839%num, Select 52842%num None (Some 52841%num));
 (52841%num, Page 52846%num 52845%num 52844%num 52843%num 72188%num 72186%num 52670%num 53 10 20 12)].
Definition pos2 := [::85578;52082;52013;51995;51788;51659;51516;51498;51291;51196;51160;51142;50935;50808;50666;50648;50441;48093;48024;48006;47799;47636;47468;47450;47243;47145;47109;47091;46884;46757;46613;46595;46388;45219;45184;45166;44959;44833;44693;44675;44468;44342;44203;44185;43978;41726;41691;41673;41466;41373;41338;41320;41113;41016;40981;40963;40756;40630;40491;40473;40266;40140;40001;39983;39776;39650;39508;39490;39283;39157;39015;38997;38790;38661;38518;38500;38288;38287;38286;38279;38271;38270;30232;30233;38266;38267;38268;38269;38789;38783;38778;38777;30007;30008;38773;38774;38775;38776;39282;39276;39271;39270;29782;29783;39266;39267;39268;39269;39775;39769;39764;39763;29557;29558;39759;39760;39761;39762;40265;40259;40254;40253;29332;29333;40249;40250;40251;40252;40755;40749;40744;40743;32133;32134;40739;40740;40741;40742;41112;41106;41101;41100;31908;31909;41096;41097;41098;41099;41465;41459;41454;41453;31683;31684;41449;41450;41451;41452;43977;43971;43966;43965;29107;29108;43961;43962;43963;43964;44467;44461;44456;44455;28882;28883;44451;44452;44453;44454;44958;44952;44947;44946;31458;31459;44942;44943;44944;44945;46387;46381;46376;46375;28219;28220;46371;46372;46373;46374;46883;46877;46872;46871;31233;31234;46867;46868;46869;46870;47242;47236;47231;47230;27995;27996;47226;47227;47228;47229;47798;47792;47787;47786;31009;31010;47782;47783;47784;47785;50440;50434;50429;50428;27737;27738;50424;50425;50426;50427;50934;50928;50923;50922;30751;30752;50918;50919;50920;50921;51290;51284;51279;51278;27513;27514;51274;51275;51276;51277;51787;51781;51776;51775;30527;30528;51771;51772;51773;51774].

(* Queue 1, Sv39 level 1. Each plan has 19 PTE address constructors. *)
Definition plan1 : plan := [::
 (19035%num, Select 11610%num (Some 19205%num) (Some 19204%num));
 (19205%num, Select 52573%num (Some 52597%num) (Some 52596%num));
 (52597%num, Select 52667%num (Some 52680%num) (Some 52596%num));
 (52680%num, Select 52689%num (Some 52698%num) (Some 52596%num));
 (52698%num, Select 52837%num (Some 52756%num) (Some 52596%num));
 (52596%num, Select 52876%num (Some 52966%num) (Some 52965%num));
 (52966%num, Select 53078%num (Some 53090%num) (Some 52965%num));
 (53090%num, Select 53099%num (Some 53108%num) (Some 52965%num));
 (53108%num, Select 53247%num (Some 53166%num) (Some 52965%num));
 (52965%num, Select 53286%num (Some 53310%num) (Some 53309%num));
 (53310%num, Select 53344%num (Some 53357%num) (Some 53309%num));
 (53357%num, Select 53366%num (Some 53375%num) (Some 53309%num));
 (53375%num, Select 53514%num (Some 53433%num) (Some 53309%num));
 (53309%num, Select 53552%num (Some 53642%num) (Some 53641%num));
 (53642%num, Select 53751%num (Some 53763%num) (Some 53641%num));
 (53763%num, Select 53772%num (Some 53781%num) (Some 53641%num));
 (53781%num, Select 53920%num (Some 53839%num) (Some 53641%num));
 (53641%num, Select 56287%num (Some 56311%num) (Some 56310%num));
 (56311%num, Select 56381%num (Some 56394%num) (Some 56310%num));
 (56394%num, Select 56403%num (Some 56412%num) (Some 56310%num));
 (56412%num, Select 56551%num (Some 56470%num) (Some 56310%num));
 (56310%num, Select 56615%num (Some 56705%num) (Some 56704%num));
 (56705%num, Select 56835%num (Some 56847%num) (Some 56704%num));
 (56847%num, Select 56856%num (Some 56865%num) (Some 56704%num));
 (56865%num, Select 57004%num (Some 56923%num) (Some 56704%num));
 (56704%num, Select 57044%num (Some 57068%num) (Some 57067%num));
 (57068%num, Select 57101%num (Some 57114%num) (Some 57067%num));
 (57114%num, Select 57123%num (Some 57132%num) (Some 57067%num));
 (57132%num, Select 57271%num (Some 57190%num) (Some 57067%num));
 (57067%num, Select 57309%num (Some 57399%num) (Some 57398%num));
 (57399%num, Select 57507%num (Some 57519%num) (Some 57398%num));
 (57519%num, Select 57528%num (Some 57537%num) (Some 57398%num));
 (57537%num, Select 57676%num (Some 57595%num) (Some 57398%num));
 (57398%num, Select 58815%num (Some 58839%num) (Some 58838%num));
 (58839%num, Select 58871%num (Some 58884%num) (Some 58838%num));
 (58884%num, Select 58893%num (Some 58902%num) (Some 58838%num));
 (58902%num, Select 59041%num (Some 58960%num) (Some 58838%num));
 (58838%num, Select 59078%num (Some 59168%num) (Some 59167%num));
 (59168%num, Select 59273%num (Some 59285%num) (Some 59167%num));
 (59285%num, Select 59294%num (Some 59303%num) (Some 59167%num));
 (59303%num, Select 59442%num (Some 59361%num) (Some 59167%num));
 (59167%num, Select 59479%num (Some 59569%num) (Some 59568%num));
 (59569%num, Select 59673%num (Some 59685%num) (Some 59568%num));
 (59685%num, Select 59694%num (Some 59703%num) (Some 59568%num));
 (59703%num, Select 59842%num (Some 59761%num) (Some 59568%num));
 (59568%num, Select 62106%num (Some 62130%num) (Some 62129%num));
 (62130%num, Select 62162%num (Some 62175%num) (Some 62129%num));
 (62175%num, Select 62184%num (Some 62193%num) (Some 62129%num));
 (62193%num, Select 62332%num (Some 62251%num) (Some 62129%num));
 (62129%num, Select 62369%num (Some 62393%num) (Some 62392%num));
 (62393%num, Select 62425%num (Some 62438%num) (Some 62392%num));
 (62438%num, Select 62447%num (Some 62456%num) (Some 62392%num));
 (62456%num, Select 62595%num (Some 62514%num) (Some 62392%num));
 (62392%num, Select 62631%num (Some 62652%num) (Some 62651%num));
 (62652%num, Select 62684%num (Some 62697%num) (Some 62651%num));
 (62697%num, Select 62706%num (Some 62715%num) (Some 62651%num));
 (62715%num, Select 62854%num (Some 62773%num) (Some 62651%num));
 (62651%num, Select 62891%num (Some 62981%num) (Some 62980%num));
 (62981%num, Select 63085%num (Some 63097%num) (Some 62980%num));
 (63097%num, Select 63106%num (Some 63115%num) (Some 62980%num));
 (63115%num, Select 63254%num (Some 63173%num) (Some 62980%num));
 (62980%num, Select 63291%num (Some 63381%num) (Some 63380%num));
 (63381%num, Select 63485%num (Some 63497%num) (Some 63380%num));
 (63497%num, Select 63506%num (Some 63515%num) (Some 63380%num));
 (63515%num, Select 63654%num (Some 63573%num) (Some 63380%num));
 (63380%num, Select 63691%num (Some 63781%num) (Some 63780%num));
 (63781%num, Select 63888%num (Some 63900%num) (Some 63780%num));
 (63900%num, Select 63909%num (Some 63918%num) (Some 63780%num));
 (63918%num, Select 64057%num (Some 63976%num) (Some 63780%num));
 (63780%num, Select 64094%num (Some 64184%num) (Some 64183%num));
 (64184%num, Select 64291%num (Some 64303%num) (Some 64183%num));
 (64303%num, Select 64312%num (Some 64321%num) (Some 64183%num));
 (64321%num, Select 64460%num (Some 64379%num) (Some 64183%num));
 (64183%num, Select 64497%num (Some 64575%num) (Some 19204%num));
 (64575%num, Select 64678%num (Some 64690%num) (Some 19204%num));
 (64690%num, Select 64699%num (Some 64708%num) (Some 19204%num));
 (64708%num, Select 64847%num (Some 64766%num) (Some 19204%num));
 (19204%num, Silence);
 (64766%num, Copy 64848%num);
 (64848%num, Select 64859%num (Some 64858%num) None);
 (64858%num, Select 64862%num None (Some 64861%num));
 (64861%num, Select 64864%num None (Some 64863%num));
 (64863%num, Page 64868%num 64867%num 64866%num 64865%num 72466%num 72464%num 64675%num 53 10 29 21);
 (64379%num, Copy 64461%num);
 (64461%num, Select 64472%num (Some 64471%num) None);
 (64471%num, Select 64475%num None (Some 64474%num));
 (64474%num, Select 64477%num None (Some 64476%num));
 (64476%num, Page 64481%num 64480%num 64479%num 64478%num 72662%num 72660%num 64288%num 53 10 29 21);
 (63976%num, Copy 64058%num);
 (64058%num, Select 64069%num (Some 64068%num) None);
 (64068%num, Select 64072%num None (Some 64071%num));
 (64071%num, Select 64074%num None (Some 64073%num));
 (64073%num, Page 64078%num 64077%num 64076%num 64075%num 72858%num 72856%num 63885%num 53 10 29 21);
 (63573%num, Copy 63655%num);
 (63655%num, Select 63666%num (Some 63665%num) None);
 (63665%num, Select 63669%num None (Some 63668%num));
 (63668%num, Select 63671%num None (Some 63670%num));
 (63670%num, Page 63675%num 63674%num 63673%num 63672%num 73054%num 73052%num 63482%num 53 10 29 21);
 (63173%num, Copy 63255%num);
 (63255%num, Select 63266%num (Some 63265%num) None);
 (63265%num, Select 63269%num None (Some 63268%num));
 (63268%num, Select 63271%num None (Some 63270%num));
 (63270%num, Page 63275%num 63274%num 63273%num 63272%num 73250%num 73248%num 63082%num 53 10 29 21);
 (62773%num, Copy 62855%num);
 (62855%num, Select 62866%num (Some 62865%num) None);
 (62865%num, Select 62869%num None (Some 62868%num));
 (62868%num, Select 62871%num None (Some 62870%num));
 (62870%num, Page 62875%num 62874%num 62873%num 62872%num 70796%num 70794%num 62687%num 53 10 29 21);
 (62514%num, Copy 62596%num);
 (62596%num, Select 62607%num (Some 62606%num) None);
 (62606%num, Select 62610%num None (Some 62609%num));
 (62609%num, Select 62612%num None (Some 62611%num));
 (62611%num, Page 62616%num 62615%num 62614%num 62613%num 70995%num 70993%num 62428%num 53 10 29 21);
 (62251%num, Copy 62333%num);
 (62333%num, Select 62344%num (Some 62343%num) None);
 (62343%num, Select 62347%num None (Some 62346%num));
 (62346%num, Select 62349%num None (Some 62348%num));
 (62348%num, Page 62353%num 62352%num 62351%num 62350%num 71191%num 71189%num 62165%num 53 10 29 21);
 (59761%num, Copy 59843%num);
 (59843%num, Select 59854%num (Some 59853%num) None);
 (59853%num, Select 59857%num None (Some 59856%num));
 (59856%num, Select 59859%num None (Some 59858%num));
 (59858%num, Page 59863%num 59862%num 59861%num 59860%num 73446%num 73444%num 59670%num 53 10 29 21);
 (59361%num, Copy 59443%num);
 (59443%num, Select 59454%num (Some 59453%num) None);
 (59453%num, Select 59457%num None (Some 59456%num));
 (59456%num, Select 59459%num None (Some 59458%num));
 (59458%num, Page 59463%num 59462%num 59461%num 59460%num 73642%num 73640%num 59270%num 53 10 29 21);
 (58960%num, Copy 59042%num);
 (59042%num, Select 59053%num (Some 59052%num) None);
 (59052%num, Select 59056%num None (Some 59055%num));
 (59055%num, Select 59058%num None (Some 59057%num));
 (59057%num, Page 59062%num 59061%num 59060%num 59059%num 71387%num 71385%num 58874%num 53 10 29 21);
 (57595%num, Copy 57677%num);
 (57677%num, Select 57688%num (Some 57687%num) None);
 (57687%num, Select 57691%num None (Some 57690%num));
 (57690%num, Select 57693%num None (Some 57692%num));
 (57692%num, Page 57697%num 57696%num 57695%num 57694%num 74119%num 74117%num 57504%num 53 10 29 21);
 (57190%num, Copy 57272%num);
 (57272%num, Select 57283%num (Some 57282%num) None);
 (57282%num, Select 57286%num None (Some 57285%num));
 (57285%num, Select 57288%num None (Some 57287%num));
 (57287%num, Page 57292%num 57291%num 57290%num 57289%num 71583%num 71581%num 57104%num 53 10 29 21);
 (56923%num, Copy 57005%num);
 (57005%num, Select 57016%num (Some 57015%num) None);
 (57015%num, Select 57019%num None (Some 57018%num));
 (57018%num, Select 57021%num None (Some 57020%num));
 (57020%num, Page 57025%num 57024%num 57023%num 57022%num 74314%num 74312%num 56832%num 53 10 29 21);
 (56470%num, Copy 56552%num);
 (56552%num, Select 56563%num (Some 56562%num) None);
 (56562%num, Select 56566%num None (Some 56565%num));
 (56565%num, Select 56568%num None (Some 56567%num));
 (56567%num, Page 56572%num 56571%num 56570%num 56569%num 71778%num 71776%num 56384%num 53 10 29 21);
 (53839%num, Copy 53921%num);
 (53921%num, Select 53932%num (Some 53931%num) None);
 (53931%num, Select 53935%num None (Some 53934%num));
 (53934%num, Select 53937%num None (Some 53936%num));
 (53936%num, Page 53941%num 53940%num 53939%num 53938%num 74542%num 74540%num 53748%num 53 10 29 21);
 (53433%num, Copy 53515%num);
 (53515%num, Select 53526%num (Some 53525%num) None);
 (53525%num, Select 53529%num None (Some 53528%num));
 (53528%num, Select 53531%num None (Some 53530%num));
 (53530%num, Page 53535%num 53534%num 53533%num 53532%num 72006%num 72004%num 53347%num 53 10 29 21);
 (53166%num, Copy 53248%num);
 (53248%num, Select 53259%num (Some 53258%num) None);
 (53258%num, Select 53262%num None (Some 53261%num));
 (53261%num, Select 53264%num None (Some 53263%num));
 (53263%num, Page 53268%num 53267%num 53266%num 53265%num 74737%num 74735%num 53075%num 53 10 29 21);
 (52756%num, Copy 52838%num);
 (52838%num, Select 52849%num (Some 52848%num) None);
 (52848%num, Select 52852%num None (Some 52851%num));
 (52851%num, Select 52854%num None (Some 52853%num));
 (52853%num, Page 52858%num 52857%num 52856%num 52855%num 72201%num 72199%num 52670%num 53 10 29 21)].
Definition pos1 := [::85575;52079;52010;51992;51779;51656;51513;51495;51282;51193;51157;51139;50926;50805;50663;50645;50432;48090;48021;48003;47790;47633;47465;47447;47234;47142;47106;47088;46875;46754;46610;46592;46379;45216;45181;45163;44950;44830;44690;44672;44459;44339;44200;44182;43969;41723;41688;41670;41457;41370;41335;41317;41104;41013;40978;40960;40747;40627;40488;40470;40257;40137;39998;39980;39767;39647;39505;39487;39274;39154;39012;38994;38781;38658;38515;38497;38276;38275;38274;38261;38253;38252;30219;30220;38248;38249;38250;38251;38780;38768;38763;38762;29994;29995;38758;38759;38760;38761;39273;39261;39256;39255;29769;29770;39251;39252;39253;39254;39766;39754;39749;39748;29544;29545;39744;39745;39746;39747;40256;40244;40239;40238;29319;29320;40234;40235;40236;40237;40746;40734;40729;40728;32120;32121;40724;40725;40726;40727;41103;41091;41086;41085;31895;31896;41081;41082;41083;41084;41456;41444;41439;41438;31670;31671;41434;41435;41436;41437;43968;43956;43951;43950;29094;29095;43946;43947;43948;43949;44458;44446;44441;44440;28869;28870;44436;44437;44438;44439;44949;44937;44932;44931;31445;31446;44927;44928;44929;44930;46378;46366;46361;46360;28206;28207;46356;46357;46358;46359;46874;46862;46857;46856;31220;31221;46852;46853;46854;46855;47233;47221;47216;47215;27982;27983;47211;47212;47213;47214;47789;47777;47772;47771;30996;30997;47767;47768;47769;47770;50431;50419;50414;50413;27724;27725;50409;50410;50411;50412;50925;50913;50908;50907;30738;30739;50903;50904;50905;50906;51281;51269;51264;51263;27500;27501;51259;51260;51261;51262;51778;51766;51761;51760;30514;30515;51756;51757;51758;51759].

(* Queue 0, Sv39 level 2. Each plan has 19 PTE address constructors. *)
Definition plan0 : plan := [::
 (19038%num, Select 11610%num (Some 19211%num) (Some 19210%num));
 (19211%num, Select 52573%num (Some 52603%num) (Some 52602%num));
 (52603%num, Select 52667%num (Some 52683%num) (Some 52602%num));
 (52683%num, Select 52689%num (Some 52701%num) (Some 52602%num));
 (52701%num, Select 52849%num (Some 52754%num) (Some 52602%num));
 (52602%num, Select 52876%num (Some 52972%num) (Some 52971%num));
 (52972%num, Select 53078%num (Some 53093%num) (Some 52971%num));
 (53093%num, Select 53099%num (Some 53111%num) (Some 52971%num));
 (53111%num, Select 53259%num (Some 53164%num) (Some 52971%num));
 (52971%num, Select 53286%num (Some 53316%num) (Some 53315%num));
 (53316%num, Select 53344%num (Some 53360%num) (Some 53315%num));
 (53360%num, Select 53366%num (Some 53378%num) (Some 53315%num));
 (53378%num, Select 53526%num (Some 53431%num) (Some 53315%num));
 (53315%num, Select 53552%num (Some 53648%num) (Some 53647%num));
 (53648%num, Select 53751%num (Some 53766%num) (Some 53647%num));
 (53766%num, Select 53772%num (Some 53784%num) (Some 53647%num));
 (53784%num, Select 53932%num (Some 53837%num) (Some 53647%num));
 (53647%num, Select 56287%num (Some 56317%num) (Some 56316%num));
 (56317%num, Select 56381%num (Some 56397%num) (Some 56316%num));
 (56397%num, Select 56403%num (Some 56415%num) (Some 56316%num));
 (56415%num, Select 56563%num (Some 56468%num) (Some 56316%num));
 (56316%num, Select 56615%num (Some 56711%num) (Some 56710%num));
 (56711%num, Select 56835%num (Some 56850%num) (Some 56710%num));
 (56850%num, Select 56856%num (Some 56868%num) (Some 56710%num));
 (56868%num, Select 57016%num (Some 56921%num) (Some 56710%num));
 (56710%num, Select 57044%num (Some 57074%num) (Some 57073%num));
 (57074%num, Select 57101%num (Some 57117%num) (Some 57073%num));
 (57117%num, Select 57123%num (Some 57135%num) (Some 57073%num));
 (57135%num, Select 57283%num (Some 57188%num) (Some 57073%num));
 (57073%num, Select 57309%num (Some 57405%num) (Some 57404%num));
 (57405%num, Select 57507%num (Some 57522%num) (Some 57404%num));
 (57522%num, Select 57528%num (Some 57540%num) (Some 57404%num));
 (57540%num, Select 57688%num (Some 57593%num) (Some 57404%num));
 (57404%num, Select 58815%num (Some 58845%num) (Some 58844%num));
 (58845%num, Select 58871%num (Some 58887%num) (Some 58844%num));
 (58887%num, Select 58893%num (Some 58905%num) (Some 58844%num));
 (58905%num, Select 59053%num (Some 58958%num) (Some 58844%num));
 (58844%num, Select 59078%num (Some 59174%num) (Some 59173%num));
 (59174%num, Select 59273%num (Some 59288%num) (Some 59173%num));
 (59288%num, Select 59294%num (Some 59306%num) (Some 59173%num));
 (59306%num, Select 59454%num (Some 59359%num) (Some 59173%num));
 (59173%num, Select 59479%num (Some 59575%num) (Some 59574%num));
 (59575%num, Select 59673%num (Some 59688%num) (Some 59574%num));
 (59688%num, Select 59694%num (Some 59706%num) (Some 59574%num));
 (59706%num, Select 59854%num (Some 59759%num) (Some 59574%num));
 (59574%num, Select 62106%num (Some 62136%num) (Some 62135%num));
 (62136%num, Select 62162%num (Some 62178%num) (Some 62135%num));
 (62178%num, Select 62184%num (Some 62196%num) (Some 62135%num));
 (62196%num, Select 62344%num (Some 62249%num) (Some 62135%num));
 (62135%num, Select 62369%num (Some 62399%num) (Some 62398%num));
 (62399%num, Select 62425%num (Some 62441%num) (Some 62398%num));
 (62441%num, Select 62447%num (Some 62459%num) (Some 62398%num));
 (62459%num, Select 62607%num (Some 62512%num) (Some 62398%num));
 (62398%num, Select 62631%num (Some 62658%num) (Some 62657%num));
 (62658%num, Select 62684%num (Some 62700%num) (Some 62657%num));
 (62700%num, Select 62706%num (Some 62718%num) (Some 62657%num));
 (62718%num, Select 62866%num (Some 62771%num) (Some 62657%num));
 (62657%num, Select 62891%num (Some 62987%num) (Some 62986%num));
 (62987%num, Select 63085%num (Some 63100%num) (Some 62986%num));
 (63100%num, Select 63106%num (Some 63118%num) (Some 62986%num));
 (63118%num, Select 63266%num (Some 63171%num) (Some 62986%num));
 (62986%num, Select 63291%num (Some 63387%num) (Some 63386%num));
 (63387%num, Select 63485%num (Some 63500%num) (Some 63386%num));
 (63500%num, Select 63506%num (Some 63518%num) (Some 63386%num));
 (63518%num, Select 63666%num (Some 63571%num) (Some 63386%num));
 (63386%num, Select 63691%num (Some 63787%num) (Some 63786%num));
 (63787%num, Select 63888%num (Some 63903%num) (Some 63786%num));
 (63903%num, Select 63909%num (Some 63921%num) (Some 63786%num));
 (63921%num, Select 64069%num (Some 63974%num) (Some 63786%num));
 (63786%num, Select 64094%num (Some 64190%num) (Some 64189%num));
 (64190%num, Select 64291%num (Some 64306%num) (Some 64189%num));
 (64306%num, Select 64312%num (Some 64324%num) (Some 64189%num));
 (64324%num, Select 64472%num (Some 64377%num) (Some 64189%num));
 (64189%num, Select 64497%num (Some 64578%num) (Some 19210%num));
 (64578%num, Select 64678%num (Some 64693%num) (Some 19210%num));
 (64693%num, Select 64699%num (Some 64711%num) (Some 19210%num));
 (64711%num, Select 64859%num (Some 64764%num) (Some 19210%num));
 (19210%num, Silence);
 (64764%num, Copy 64860%num);
 (64860%num, Page 64873%num 64872%num 64871%num 64870%num 64874%num 64875%num 64675%num 43 0 38 30);
 (64377%num, Copy 64473%num);
 (64473%num, Page 64486%num 64485%num 64484%num 64483%num 64487%num 64488%num 64288%num 43 0 38 30);
 (63974%num, Copy 64070%num);
 (64070%num, Page 64083%num 64082%num 64081%num 64080%num 64084%num 64085%num 63885%num 43 0 38 30);
 (63571%num, Copy 63667%num);
 (63667%num, Page 63680%num 63679%num 63678%num 63677%num 63681%num 63682%num 63482%num 43 0 38 30);
 (63171%num, Copy 63267%num);
 (63267%num, Page 63280%num 63279%num 63278%num 63277%num 63281%num 63282%num 63082%num 43 0 38 30);
 (62771%num, Copy 62867%num);
 (62867%num, Page 62880%num 62879%num 62878%num 62877%num 62881%num 62882%num 62687%num 43 0 38 30);
 (62512%num, Copy 62608%num);
 (62608%num, Page 62621%num 62620%num 62619%num 62618%num 62622%num 62623%num 62428%num 43 0 38 30);
 (62249%num, Copy 62345%num);
 (62345%num, Page 62358%num 62357%num 62356%num 62355%num 62359%num 62360%num 62165%num 43 0 38 30);
 (59759%num, Copy 59855%num);
 (59855%num, Page 59868%num 59867%num 59866%num 59865%num 59869%num 59870%num 59670%num 43 0 38 30);
 (59359%num, Copy 59455%num);
 (59455%num, Page 59468%num 59467%num 59466%num 59465%num 59469%num 59470%num 59270%num 43 0 38 30);
 (58958%num, Copy 59054%num);
 (59054%num, Page 59067%num 59066%num 59065%num 59064%num 59068%num 59069%num 58874%num 43 0 38 30);
 (57593%num, Copy 57689%num);
 (57689%num, Page 57702%num 57701%num 57700%num 57699%num 57703%num 57704%num 57504%num 43 0 38 30);
 (57188%num, Copy 57284%num);
 (57284%num, Page 57297%num 57296%num 57295%num 57294%num 57298%num 57299%num 57104%num 43 0 38 30);
 (56921%num, Copy 57017%num);
 (57017%num, Page 57030%num 57029%num 57028%num 57027%num 57031%num 57032%num 56832%num 43 0 38 30);
 (56468%num, Copy 56564%num);
 (56564%num, Page 56577%num 56576%num 56575%num 56574%num 56578%num 56579%num 56384%num 43 0 38 30);
 (53837%num, Copy 53933%num);
 (53933%num, Page 53946%num 53945%num 53944%num 53943%num 53947%num 53948%num 53748%num 43 0 38 30);
 (53431%num, Copy 53527%num);
 (53527%num, Page 53540%num 53539%num 53538%num 53537%num 53541%num 53542%num 53347%num 43 0 38 30);
 (53164%num, Copy 53260%num);
 (53260%num, Page 53273%num 53272%num 53271%num 53270%num 53274%num 53275%num 53075%num 43 0 38 30);
 (52754%num, Copy 52850%num);
 (52850%num, Page 52863%num 52862%num 52861%num 52860%num 52864%num 52865%num 52670%num 43 0 38 30)].
Definition pos0 := [::85572;52076;52007;51989;51764;51653;51510;51492;51267;51190;51154;51136;50911;50802;50660;50642;50417;48087;48018;48000;47775;47630;47462;47444;47219;47139;47103;47085;46860;46751;46607;46589;46364;45213;45178;45160;44935;44827;44687;44669;44444;44336;44197;44179;43954;41720;41685;41667;41442;41367;41332;41314;41089;41010;40975;40957;40732;40624;40485;40467;40242;40134;39995;39977;39752;39644;39502;39484;39259;39151;39009;38991;38766;38655;38512;38494;38258;38257;38256;38236;38240;38239;38241;38242;38243;38765;38746;38750;38749;38751;38752;38753;39258;39239;39243;39242;39244;39245;39246;39751;39732;39736;39735;39737;39738;39739;40241;40222;40226;40225;40227;40228;40229;40731;40712;40716;40715;40717;40718;40719;41088;41069;41073;41072;41074;41075;41076;41441;41422;41426;41425;41427;41428;41429;43953;43934;43938;43937;43939;43940;43941;44443;44424;44428;44427;44429;44430;44431;44934;44915;44919;44918;44920;44921;44922;46363;46344;46348;46347;46349;46350;46351;46859;46840;46844;46843;46845;46846;46847;47218;47199;47203;47202;47204;47205;47206;47774;47755;47759;47758;47760;47761;47762;50416;50397;50401;50400;50402;50403;50404;50910;50891;50895;50894;50896;50897;50898;51266;51247;51251;51250;51252;51253;51254;51763;51744;51748;51747;51749;51750;51751].

Definition listed (xs:plan) := forall st, List.In st (AddressPlan.statements xs) -> List.In st lo_module_0_stmts.
Lemma listed_of xs pos :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) pos = AddressPlan.statements xs ->
 all (fun i => i < size lo_module_0_stmts) pos -> listed xs.
Proof.
 move=> Eq Bound st Member.
 apply (selected_nth_member (@Sskip VarOrder.T) _ pos).
 - move=> i In. exact (N.all_list_member _ _ _ _ Bound In).
 - by rewrite Eq.
Qed.
Lemma valid2 : valid plan2. Proof. vm_compute. reflexivity. Qed.
Lemma listed2 : listed plan2.
Proof. apply (listed_of plan2 pos2); vm_compute; reflexivity. Qed.
Lemma root2 : 19032%num \in map fst plan2.
Proof. vm_compute. reflexivity. Qed.
Lemma valid1 : valid plan1. Proof. vm_compute. reflexivity. Qed.
Lemma listed1 : listed plan1.
Proof. apply (listed_of plan1 pos1); vm_compute; reflexivity. Qed.
Lemma root1 : 19035%num \in map fst plan1.
Proof. vm_compute. reflexivity. Qed.
Lemma valid0 : valid plan0. Proof. vm_compute. reflexivity. Qed.
Lemma listed0 : listed plan0.
Proof. apply (listed_of plan0 pos0); vm_compute; reflexivity. Qed.
Lemma root0 : 19038%num \in map fst plan0.
Proof. vm_compute. reflexivity. Qed.
