From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone LoSelectedPath.
Definition reference_x2_hold_edges : seq selected_edge := [::
RefConnection (9910%num) (10236%num);
RefNode (10236%num) (14611%num);
MuxNode (14611%num) (@Eref VarOrder.T (9772%num)) (14780%num) (14779%num) true;
MuxNode (14780%num) (@Eref VarOrder.T (15276%num)) (15384%num) (15383%num) false;
MuxNode (15383%num) (@Eref VarOrder.T (16207%num)) (16315%num) (16314%num) false;
MuxNode (16314%num) (@Eref VarOrder.T (17133%num)) (17241%num) (17240%num) false;
MuxNode (17240%num) (@Eref VarOrder.T (18066%num)) (18174%num) (18173%num) false;
MuxNode (18173%num) (@Eref VarOrder.T (18992%num)) (19100%num) (19099%num) false;
MuxNode (19099%num) (@Eref VarOrder.T (19917%num)) (20003%num) (20002%num) false;
MuxNode (20002%num) (@Eref VarOrder.T (22386%num)) (22444%num) (22443%num) false;
MuxNode (22443%num) (@Eref VarOrder.T (22472%num)) (22530%num) (22529%num) false;
MuxNode (22529%num) (@Eref VarOrder.T (22568%num)) (22626%num) (22625%num) false;
MuxNode (22625%num) (@Eref VarOrder.T (22654%num)) (22712%num) (22711%num) false;
MuxNode (22711%num) (@Eref VarOrder.T (22754%num)) (22812%num) (22811%num) false;
MuxNode (22811%num) (@Eref VarOrder.T (22838%num)) (22896%num) (22895%num) false;
MuxNode (22895%num) (@Eref VarOrder.T (22919%num)) (22977%num) (22976%num) false;
MuxNode (22976%num) (@Eref VarOrder.T (23013%num)) (23071%num) (23070%num) false;
MuxNode (23070%num) (@Eref VarOrder.T (23094%num)) (23152%num) (23151%num) false;
MuxNode (23151%num) (@Eref VarOrder.T (23191%num)) (23249%num) (23248%num) false;
MuxNode (23248%num) (@Eref VarOrder.T (23269%num)) (23327%num) (23326%num) false;
MuxNode (23326%num) (@Eref VarOrder.T (23352%num)) (23410%num) (23409%num) false;
MuxNode (23409%num) (@Eref VarOrder.T (23433%num)) (23491%num) (23490%num) false;
MuxNode (23490%num) (@Eref VarOrder.T (23511%num)) (23569%num) (23568%num) false;
MuxNode (23568%num) (@Eref VarOrder.T (23665%num)) (23723%num) (23722%num) false;
MuxNode (23722%num) (@Eref VarOrder.T (23817%num)) (23875%num) (23874%num) false;
MuxNode (23874%num) (@Eref VarOrder.T (24204%num)) (24262%num) (24261%num) false;
MuxNode (24261%num) (@Eref VarOrder.T (24778%num)) (24836%num) (24835%num) false;
MuxNode (24835%num) (@Eref VarOrder.T (25100%num)) (25158%num) (25157%num) false;
MuxNode (25157%num) (@Eref VarOrder.T (25246%num)) (25304%num) (25303%num) false;
MuxNode (25303%num) (@Eref VarOrder.T (25391%num)) (25449%num) (25448%num) false;
MuxNode (25448%num) (@Eref VarOrder.T (25536%num)) (25594%num) (25593%num) false;
MuxNode (25593%num) (@Eref VarOrder.T (25679%num)) (25737%num) (25736%num) false;
MuxNode (25736%num) (@Eref VarOrder.T (25755%num)) (25813%num) (25812%num) false;
MuxNode (25812%num) (@Eref VarOrder.T (25830%num)) (25888%num) (25887%num) false;
MuxNode (25887%num) (@Eref VarOrder.T (25944%num)) (26002%num) (26001%num) false;
MuxNode (26001%num) (@Eref VarOrder.T (26061%num)) (26119%num) (26118%num) false;
MuxNode (26118%num) (@Eref VarOrder.T (26176%num)) (26234%num) (26233%num) false;
MuxNode (26233%num) (@Eref VarOrder.T (26257%num)) (26315%num) (26314%num) false;
MuxNode (26314%num) (@Eref VarOrder.T (26351%num)) (26350%num) (26349%num) false;
MuxNode (26349%num) (@Eref VarOrder.T (26383%num)) (26441%num) (26440%num) false;
MuxNode (26440%num) (@Eref VarOrder.T (26510%num)) (26568%num) (26567%num) false;
MuxNode (26567%num) (@Eref VarOrder.T (26604%num)) (26662%num) (26661%num) false;
MuxNode (26661%num) (@Eref VarOrder.T (27167%num)) (27225%num) (27224%num) false;
MuxNode (27224%num) (@Eref VarOrder.T (27790%num)) (27848%num) (27847%num) false;
MuxNode (27847%num) (@Eref VarOrder.T (28347%num)) (28405%num) (28404%num) false;
MuxNode (28404%num) (@Eref VarOrder.T (28704%num)) (28762%num) (28761%num) false;
MuxNode (28761%num) (@Eref VarOrder.T (29060%num)) (29118%num) (29117%num) false;
MuxNode (29117%num) (@Eref VarOrder.T (29145%num)) (29203%num) (29202%num) false;
MuxNode (29202%num) (@Eref VarOrder.T (29230%num)) (29288%num) (29287%num) false;
MuxNode (29287%num) (@Eref VarOrder.T (29314%num)) (29372%num) (29371%num) false;
MuxNode (29371%num) (@Eref VarOrder.T (29398%num)) (29456%num) (29455%num) false;
MuxNode (29455%num) (@Eref VarOrder.T (29483%num)) (29541%num) (29540%num) false;
MuxNode (29540%num) (@Eref VarOrder.T (29563%num)) (29621%num) (29620%num) false;
MuxNode (29620%num) (@Eref VarOrder.T (29641%num)) (29699%num) (29698%num) false;
MuxNode (29698%num) (@Eref VarOrder.T (29719%num)) (29777%num) (29776%num) false;
MuxNode (29776%num) (@Eref VarOrder.T (29801%num)) (29859%num) (29858%num) false;
MuxNode (29858%num) (@Eref VarOrder.T (29881%num)) (29939%num) (29938%num) false;
MuxNode (29938%num) (@Eref VarOrder.T (29962%num)) (30020%num) (30019%num) false;
MuxNode (30019%num) (@Eref VarOrder.T (30039%num)) (30097%num) (30096%num) false;
MuxNode (30096%num) (@Eref VarOrder.T (30114%num)) (30172%num) (30171%num) false;
MuxNode (30171%num) (@Eref VarOrder.T (30189%num)) (30247%num) (30246%num) false;
MuxNode (30246%num) (@Eref VarOrder.T (31021%num)) (31079%num) (31078%num) false;
MuxNode (31078%num) (@Eref VarOrder.T (31377%num)) (31435%num) (31434%num) false;
MuxNode (31434%num) (@Eref VarOrder.T (31682%num)) (31740%num) (31739%num) false;
MuxNode (31739%num) (@Eref VarOrder.T (32041%num)) (32099%num) (32098%num) false;
MuxNode (32098%num) (@Eref VarOrder.T (32400%num)) (32458%num) (32457%num) false;
MuxNode (32457%num) (@Eref VarOrder.T (32893%num)) (32955%num) (32954%num) false;
MuxNode (32954%num) (@Eref VarOrder.T (33018%num)) (33079%num) (33078%num) false;
MuxNode (33078%num) (@Eref VarOrder.T (33131%num)) (33189%num) (33188%num) false;
MuxNode (33188%num) (@Eref VarOrder.T (33211%num)) (33269%num) (33268%num) false;
MuxNode (33268%num) (@Eref VarOrder.T (33289%num)) (33347%num) (33346%num) false;
MuxNode (33346%num) (@Eref VarOrder.T (33367%num)) (33425%num) (33424%num) false;
MuxNode (33424%num) (@Eref VarOrder.T (33445%num)) (33503%num) (33502%num) false;
MuxNode (33502%num) (@Eref VarOrder.T (33522%num)) (33580%num) (33579%num) false;
MuxNode (33579%num) (@Eref VarOrder.T (33599%num)) (33657%num) (33656%num) false;
MuxNode (33656%num) (@Eref VarOrder.T (33676%num)) (33734%num) (33733%num) false;
MuxNode (33733%num) (@Eref VarOrder.T (33754%num)) (33812%num) (33811%num) false;
MuxNode (33811%num) (@Eref VarOrder.T (33834%num)) (33892%num) (33891%num) true;
MuxNode (33892%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: false; true]) (@Eref VarOrder.T (15936%num))) (33902%num) (33891%num) false;
MuxNode (33891%num) (@Eref VarOrder.T (33911%num)) (33969%num) (33968%num) false;
MuxNode (33968%num) (@Eref VarOrder.T (33982%num)) (34040%num) (34039%num) false;
MuxNode (34039%num) (@Eref VarOrder.T (34051%num)) (34109%num) (34108%num) false;
MuxNode (34108%num) (@Eref VarOrder.T (34128%num)) (34186%num) (34185%num) false;
MuxNode (34185%num) (@Eref VarOrder.T (34203%num)) (34261%num) (34260%num) false;
MuxNode (34260%num) (@Eref VarOrder.T (34278%num)) (34336%num) (34335%num) false;
MuxNode (34335%num) (@Eref VarOrder.T (34352%num)) (34410%num) (34409%num) false;
MuxNode (34409%num) (@Eref VarOrder.T (34426%num)) (34484%num) (34483%num) false;
MuxNode (34483%num) (@Eref VarOrder.T (34500%num)) (34558%num) (34557%num) false;
MuxNode (34557%num) (@Eref VarOrder.T (34575%num)) (34633%num) (34632%num) false;
MuxNode (34632%num) (@Eref VarOrder.T (34651%num)) (34680%num) (14779%num) false;
RefNode (14779%num) (9760%num);
RefConnection (9760%num) (9759%num)].
Definition reference_x2_hold_positions : seq nat := [::54029;51719;51624;51072;50153;49234;48307;47388;46469;43938;43856;43763;43680;43583;43502;43424;43333;43255;43161;43086;43006;42928;42853;42705;42557;42107;41393;41004;40862;40721;40580;40439;40366;40294;40184;40071;39960;39883;39821;39764;39640;39550;38926;38113;37411;36983;36556;36474;36392;36311;36230;36148;36071;35996;35921;35842;35765;35687;35613;35541;35469;34431;34004;33628;33198;32768;32199;32078;31966;31889;31814;31739;31664;31590;31516;31442;31367;31290;31255;31215;31146;31079;31005;30933;30861;30790;30719;30648;30576;30502;24397;54612].
Lemma reference_x2_hold_actual_ast : map edge_statement reference_x2_hold_edges = map (nth (@Sskip VarOrder.T) lo_module_0_stmts) reference_x2_hold_positions.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_x2_hold_connected : path_connected (9910%num) (9759%num) reference_x2_hold_edges.
Proof. vm_compute. repeat split; reflexivity. Qed.
Theorem reference_x2_hold_path_value choices phase path te store :
 List.Forall (edge_ready choices phase path te store) reference_x2_hold_edges ->
 Store.acc (9910%num) store = DAC.fit (Fuint 64) (Store.acc (9759%num) store).
Proof. move=> Ready. exact (selected_path_value choices phase path te store _ _ (9759%num) Ready reference_x2_hold_connected). Qed.
Print Assumptions reference_x2_hold_path_value.
Definition reference_x3_hold_edges : seq selected_edge := [::
RefConnection (9908%num) (10235%num);
RefNode (10235%num) (14610%num);
MuxNode (14610%num) (@Eref VarOrder.T (9772%num)) (14778%num) (14777%num) true;
MuxNode (14778%num) (@Eref VarOrder.T (15276%num)) (15382%num) (15381%num) false;
MuxNode (15381%num) (@Eref VarOrder.T (16207%num)) (16313%num) (16312%num) false;
MuxNode (16312%num) (@Eref VarOrder.T (17133%num)) (17239%num) (17238%num) false;
MuxNode (17238%num) (@Eref VarOrder.T (18066%num)) (18172%num) (18171%num) false;
MuxNode (18171%num) (@Eref VarOrder.T (18992%num)) (19098%num) (19097%num) false;
MuxNode (19097%num) (@Eref VarOrder.T (19917%num)) (20001%num) (20000%num) false;
MuxNode (20000%num) (@Eref VarOrder.T (22386%num)) (22442%num) (22441%num) false;
MuxNode (22441%num) (@Eref VarOrder.T (22472%num)) (22528%num) (22527%num) false;
MuxNode (22527%num) (@Eref VarOrder.T (22568%num)) (22624%num) (22623%num) false;
MuxNode (22623%num) (@Eref VarOrder.T (22654%num)) (22710%num) (22709%num) false;
MuxNode (22709%num) (@Eref VarOrder.T (22754%num)) (22810%num) (22809%num) false;
MuxNode (22809%num) (@Eref VarOrder.T (22838%num)) (22894%num) (22893%num) false;
MuxNode (22893%num) (@Eref VarOrder.T (22919%num)) (22975%num) (22974%num) false;
MuxNode (22974%num) (@Eref VarOrder.T (23013%num)) (23069%num) (23068%num) false;
MuxNode (23068%num) (@Eref VarOrder.T (23094%num)) (23150%num) (23149%num) false;
MuxNode (23149%num) (@Eref VarOrder.T (23191%num)) (23247%num) (23246%num) false;
MuxNode (23246%num) (@Eref VarOrder.T (23269%num)) (23325%num) (23324%num) false;
MuxNode (23324%num) (@Eref VarOrder.T (23352%num)) (23408%num) (23407%num) false;
MuxNode (23407%num) (@Eref VarOrder.T (23433%num)) (23489%num) (23488%num) false;
MuxNode (23488%num) (@Eref VarOrder.T (23511%num)) (23567%num) (23566%num) false;
MuxNode (23566%num) (@Eref VarOrder.T (23665%num)) (23721%num) (23720%num) false;
MuxNode (23720%num) (@Eref VarOrder.T (23817%num)) (23873%num) (23872%num) false;
MuxNode (23872%num) (@Eref VarOrder.T (24204%num)) (24260%num) (24259%num) false;
MuxNode (24259%num) (@Eref VarOrder.T (24778%num)) (24834%num) (24833%num) false;
MuxNode (24833%num) (@Eref VarOrder.T (25100%num)) (25156%num) (25155%num) false;
MuxNode (25155%num) (@Eref VarOrder.T (25246%num)) (25302%num) (25301%num) false;
MuxNode (25301%num) (@Eref VarOrder.T (25391%num)) (25447%num) (25446%num) false;
MuxNode (25446%num) (@Eref VarOrder.T (25536%num)) (25592%num) (25591%num) false;
MuxNode (25591%num) (@Eref VarOrder.T (25679%num)) (25735%num) (25734%num) false;
MuxNode (25734%num) (@Eref VarOrder.T (25755%num)) (25811%num) (25810%num) false;
MuxNode (25810%num) (@Eref VarOrder.T (25830%num)) (25886%num) (25885%num) false;
MuxNode (25885%num) (@Eref VarOrder.T (25944%num)) (26000%num) (25999%num) false;
MuxNode (25999%num) (@Eref VarOrder.T (26061%num)) (26117%num) (26116%num) false;
MuxNode (26116%num) (@Eref VarOrder.T (26176%num)) (26232%num) (26231%num) false;
MuxNode (26231%num) (@Eref VarOrder.T (26257%num)) (26313%num) (26312%num) false;
MuxNode (26312%num) (@Eref VarOrder.T (26383%num)) (26439%num) (26438%num) false;
MuxNode (26438%num) (@Eref VarOrder.T (26510%num)) (26566%num) (26565%num) false;
MuxNode (26565%num) (@Eref VarOrder.T (26604%num)) (26660%num) (26659%num) false;
MuxNode (26659%num) (@Eref VarOrder.T (27167%num)) (27223%num) (27222%num) false;
MuxNode (27222%num) (@Eref VarOrder.T (27790%num)) (27846%num) (27845%num) false;
MuxNode (27845%num) (@Eref VarOrder.T (28347%num)) (28403%num) (28402%num) false;
MuxNode (28402%num) (@Eref VarOrder.T (28704%num)) (28760%num) (28759%num) false;
MuxNode (28759%num) (@Eref VarOrder.T (29060%num)) (29116%num) (29115%num) false;
MuxNode (29115%num) (@Eref VarOrder.T (29145%num)) (29201%num) (29200%num) false;
MuxNode (29200%num) (@Eref VarOrder.T (29230%num)) (29286%num) (29285%num) false;
MuxNode (29285%num) (@Eref VarOrder.T (29314%num)) (29370%num) (29369%num) false;
MuxNode (29369%num) (@Eref VarOrder.T (29398%num)) (29454%num) (29453%num) false;
MuxNode (29453%num) (@Eref VarOrder.T (29483%num)) (29539%num) (29538%num) false;
MuxNode (29538%num) (@Eref VarOrder.T (29563%num)) (29619%num) (29618%num) false;
MuxNode (29618%num) (@Eref VarOrder.T (29641%num)) (29697%num) (29696%num) false;
MuxNode (29696%num) (@Eref VarOrder.T (29719%num)) (29775%num) (29774%num) false;
MuxNode (29774%num) (@Eref VarOrder.T (29801%num)) (29857%num) (29856%num) false;
MuxNode (29856%num) (@Eref VarOrder.T (29881%num)) (29937%num) (29936%num) false;
MuxNode (29936%num) (@Eref VarOrder.T (29962%num)) (30018%num) (30017%num) false;
MuxNode (30017%num) (@Eref VarOrder.T (30039%num)) (30095%num) (30094%num) false;
MuxNode (30094%num) (@Eref VarOrder.T (30114%num)) (30170%num) (30169%num) false;
MuxNode (30169%num) (@Eref VarOrder.T (30189%num)) (30245%num) (30244%num) false;
MuxNode (30244%num) (@Eref VarOrder.T (31021%num)) (31077%num) (31076%num) false;
MuxNode (31076%num) (@Eref VarOrder.T (31377%num)) (31433%num) (31432%num) false;
MuxNode (31432%num) (@Eref VarOrder.T (31682%num)) (31738%num) (31737%num) false;
MuxNode (31737%num) (@Eref VarOrder.T (32041%num)) (32097%num) (32096%num) false;
MuxNode (32096%num) (@Eref VarOrder.T (32400%num)) (32456%num) (32455%num) false;
MuxNode (32455%num) (@Eref VarOrder.T (32893%num)) (32953%num) (32952%num) false;
MuxNode (32952%num) (@Eref VarOrder.T (33018%num)) (33077%num) (33076%num) false;
MuxNode (33076%num) (@Eref VarOrder.T (33131%num)) (33187%num) (33186%num) false;
MuxNode (33186%num) (@Eref VarOrder.T (33211%num)) (33267%num) (33266%num) false;
MuxNode (33266%num) (@Eref VarOrder.T (33289%num)) (33345%num) (33344%num) false;
MuxNode (33344%num) (@Eref VarOrder.T (33367%num)) (33423%num) (33422%num) false;
MuxNode (33422%num) (@Eref VarOrder.T (33445%num)) (33501%num) (33500%num) false;
MuxNode (33500%num) (@Eref VarOrder.T (33522%num)) (33578%num) (33577%num) false;
MuxNode (33577%num) (@Eref VarOrder.T (33599%num)) (33655%num) (33654%num) false;
MuxNode (33654%num) (@Eref VarOrder.T (33676%num)) (33732%num) (33731%num) false;
MuxNode (33731%num) (@Eref VarOrder.T (33754%num)) (33810%num) (33809%num) false;
MuxNode (33809%num) (@Eref VarOrder.T (33834%num)) (33890%num) (33889%num) true;
MuxNode (33890%num) (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint 2) [:: true; true]) (@Eref VarOrder.T (15936%num))) (33902%num) (33889%num) false;
MuxNode (33889%num) (@Eref VarOrder.T (33911%num)) (33967%num) (33966%num) false;
MuxNode (33966%num) (@Eref VarOrder.T (33982%num)) (34038%num) (34037%num) false;
MuxNode (34037%num) (@Eref VarOrder.T (34051%num)) (34107%num) (34106%num) false;
MuxNode (34106%num) (@Eref VarOrder.T (34128%num)) (34184%num) (34183%num) false;
MuxNode (34183%num) (@Eref VarOrder.T (34203%num)) (34259%num) (34258%num) false;
MuxNode (34258%num) (@Eref VarOrder.T (34278%num)) (34334%num) (34333%num) false;
MuxNode (34333%num) (@Eref VarOrder.T (34352%num)) (34408%num) (34407%num) false;
MuxNode (34407%num) (@Eref VarOrder.T (34426%num)) (34482%num) (34481%num) false;
MuxNode (34481%num) (@Eref VarOrder.T (34500%num)) (34556%num) (34555%num) false;
MuxNode (34555%num) (@Eref VarOrder.T (34575%num)) (34631%num) (34630%num) false;
MuxNode (34630%num) (@Eref VarOrder.T (34651%num)) (34679%num) (14777%num) false;
RefNode (14777%num) (9758%num);
RefConnection (9758%num) (9757%num)].
Definition reference_x3_hold_positions : seq nat := [::54030;51720;51625;51073;50154;49235;48308;47389;46470;43939;43857;43764;43681;43584;43503;43425;43334;43256;43162;43087;43007;42929;42854;42706;42558;42108;41394;41005;40863;40722;40581;40440;40367;40295;40185;40072;39961;39884;39765;39641;39551;38927;38114;37412;36984;36557;36475;36393;36312;36231;36149;36072;35997;35922;35843;35766;35688;35614;35542;35470;34432;34005;33629;33199;32769;32200;32079;31967;31890;31815;31740;31665;31591;31517;31443;31368;31291;31256;31216;31147;31080;31006;30934;30862;30791;30720;30649;30577;30503;24396;54613].
Lemma reference_x3_hold_actual_ast : map edge_statement reference_x3_hold_edges = map (nth (@Sskip VarOrder.T) lo_module_0_stmts) reference_x3_hold_positions.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_x3_hold_connected : path_connected (9908%num) (9757%num) reference_x3_hold_edges.
Proof. vm_compute. repeat split; reflexivity. Qed.
Theorem reference_x3_hold_path_value choices phase path te store :
 List.Forall (edge_ready choices phase path te store) reference_x3_hold_edges ->
 Store.acc (9908%num) store = DAC.fit (Fuint 64) (Store.acc (9757%num) store).
Proof. move=> Ready. exact (selected_path_value choices phase path te store _ _ (9757%num) Ready reference_x3_hold_connected). Qed.
Print Assumptions reference_x3_hold_path_value.
