From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot UpdatedStatic FixedCSRWidths.
Module FixedCSRAliases.
Local Notation snapshot := CheckerSnapshot.CheckerSnapshot.snapshot.
Local Notation nodes := CheckerSnapshot.CheckerSnapshot.nodes.
Local Notation connect := CheckerSnapshot.CheckerSnapshot.connections.
Record path := Path {sink:VarOrder.T; wire:VarOrder.T; register:VarOrder.T; width:nat}.
Definition alias p := @Snode VarOrder.T (sink p) (@Eref VarOrder.T (wire p)).
Definition link p := @Sfcnct VarOrder.T (wire p) (@Eref VarOrder.T (register p)).
Definition chain p := [::alias p;link p].
Lemma pending_generic ss x y :
 List.In (@Sfcnct VarOrder.T x (@Eref VarOrder.T y)) ss ->
 x \notin C.reg_ids ss -> List.In (@Sfcnct VarOrder.T x (@Eref VarOrder.T y)) (C.pending ss).
Proof. move=> M W. unfold C.pending. apply List.filter_In. split;[exact M|exact W]. Qed.
Definition paths := [::
Path (21020%num) (11518%num) (11517%num) 64;
Path (21023%num) (11520%num) (11519%num) 64;
Path (21026%num) (11068%num) (11067%num) 64;
Path (21029%num) (11070%num) (11069%num) 64;
Path (21032%num) (11500%num) (11499%num) 64;
Path (21035%num) (11072%num) (11071%num) 64;
Path (21038%num) (11074%num) (11073%num) 64;
Path (21041%num) (11076%num) (11075%num) 64;
Path (21044%num) (11078%num) (11077%num) 64;
Path (21047%num) (11080%num) (11079%num) 64;
Path (21050%num) (11082%num) (11081%num) 64;
Path (21053%num) (11084%num) (11083%num) 64;
Path (19460%num) (11086%num) (11085%num) 64;
Path (21058%num) (11516%num) (11515%num) 64;
Path (21061%num) (11524%num) (11523%num) 64;
Path (21064%num) (11512%num) (11511%num) 64;
Path (21067%num) (11496%num) (11495%num) 64;
Path (21070%num) (11326%num) (11325%num) 64;
Path (21073%num) (11328%num) (11327%num) 64;
Path (21076%num) (11330%num) (11329%num) 64;
Path (21079%num) (11332%num) (11331%num) 64;
Path (21082%num) (11334%num) (11333%num) 64;
Path (21085%num) (11336%num) (11335%num) 64;
Path (21088%num) (11338%num) (11337%num) 64;
Path (21091%num) (11340%num) (11339%num) 64;
Path (21094%num) (11342%num) (11341%num) 64;
Path (21097%num) (11344%num) (11343%num) 64;
Path (21100%num) (11346%num) (11345%num) 64;
Path (21103%num) (11348%num) (11347%num) 64;
Path (21106%num) (11350%num) (11349%num) 64;
Path (21109%num) (11352%num) (11351%num) 64;
Path (21112%num) (11354%num) (11353%num) 64;
Path (21115%num) (11356%num) (11355%num) 64;
Path (21118%num) (11358%num) (11357%num) 64;
Path (21121%num) (11360%num) (11359%num) 64;
Path (21124%num) (11362%num) (11361%num) 64;
Path (21127%num) (11364%num) (11363%num) 64;
Path (21130%num) (11366%num) (11365%num) 64;
Path (21133%num) (11368%num) (11367%num) 64;
Path (21136%num) (11370%num) (11369%num) 64;
Path (21139%num) (11372%num) (11371%num) 64;
Path (21142%num) (11374%num) (11373%num) 64;
Path (21145%num) (11376%num) (11375%num) 64;
Path (21148%num) (11378%num) (11377%num) 64;
Path (21151%num) (11380%num) (11379%num) 64;
Path (21154%num) (11382%num) (11381%num) 64;
Path (21157%num) (11384%num) (11383%num) 64;
Path (21160%num) (11386%num) (11385%num) 64;
Path (21163%num) (11388%num) (11387%num) 64;
Path (21166%num) (11390%num) (11389%num) 64;
Path (21169%num) (11392%num) (11391%num) 64;
Path (21172%num) (11394%num) (11393%num) 64;
Path (21175%num) (11396%num) (11395%num) 64;
Path (21178%num) (11398%num) (11397%num) 64;
Path (21181%num) (11400%num) (11399%num) 64;
Path (21184%num) (11402%num) (11401%num) 64;
Path (21187%num) (11404%num) (11403%num) 64;
Path (21190%num) (11406%num) (11405%num) 64;
Path (21193%num) (11408%num) (11407%num) 64;
Path (21196%num) (11410%num) (11409%num) 64;
Path (21199%num) (11412%num) (11411%num) 64;
Path (21202%num) (11414%num) (11413%num) 64;
Path (21205%num) (11416%num) (11415%num) 64;
Path (21208%num) (11418%num) (11417%num) 64;
Path (21211%num) (11420%num) (11419%num) 64;
Path (21214%num) (11422%num) (11421%num) 64;
Path (21217%num) (11424%num) (11423%num) 64;
Path (21220%num) (11426%num) (11425%num) 64;
Path (21223%num) (11428%num) (11427%num) 64;
Path (21226%num) (11430%num) (11429%num) 64;
Path (21229%num) (11432%num) (11431%num) 64;
Path (21232%num) (11434%num) (11433%num) 64;
Path (21235%num) (11436%num) (11435%num) 64;
Path (21238%num) (11438%num) (11437%num) 64;
Path (21241%num) (11440%num) (11439%num) 64;
Path (21244%num) (11442%num) (11441%num) 64;
Path (21247%num) (11444%num) (11443%num) 64;
Path (21250%num) (11446%num) (11445%num) 64;
Path (21253%num) (11448%num) (11447%num) 64;
Path (21256%num) (11450%num) (11449%num) 64;
Path (21259%num) (11452%num) (11451%num) 64;
Path (21262%num) (11454%num) (11453%num) 64;
Path (21265%num) (11456%num) (11455%num) 64;
Path (21268%num) (11458%num) (11457%num) 64;
Path (21271%num) (11460%num) (11459%num) 64;
Path (21274%num) (11462%num) (11461%num) 64;
Path (21277%num) (11464%num) (11463%num) 64;
Path (21280%num) (11466%num) (11465%num) 64;
Path (21283%num) (11468%num) (11467%num) 64;
Path (21286%num) (11470%num) (11469%num) 64;
Path (21289%num) (11472%num) (11471%num) 64;
Path (21292%num) (11474%num) (11473%num) 64;
Path (21295%num) (11476%num) (11475%num) 64;
Path (21298%num) (11478%num) (11477%num) 64;
Path (21301%num) (11480%num) (11479%num) 64;
Path (21304%num) (11482%num) (11481%num) 64;
Path (21307%num) (11484%num) (11483%num) 64;
Path (21310%num) (11486%num) (11485%num) 64;
Path (21313%num) (11488%num) (11487%num) 64;
Path (21316%num) (11146%num) (11145%num) 64;
Path (21319%num) (11148%num) (11147%num) 64;
Path (21322%num) (11150%num) (11149%num) 64;
Path (21325%num) (11152%num) (11151%num) 64;
Path (21328%num) (11154%num) (11153%num) 64;
Path (21331%num) (11156%num) (11155%num) 64;
Path (21334%num) (11158%num) (11157%num) 64;
Path (21337%num) (11160%num) (11159%num) 64;
Path (21340%num) (11162%num) (11161%num) 64;
Path (21343%num) (11164%num) (11163%num) 64;
Path (21346%num) (11166%num) (11165%num) 64;
Path (21349%num) (11168%num) (11167%num) 64;
Path (21352%num) (11170%num) (11169%num) 64;
Path (21355%num) (11172%num) (11171%num) 64;
Path (21358%num) (11174%num) (11173%num) 64;
Path (21361%num) (11176%num) (11175%num) 64;
Path (21364%num) (11178%num) (11177%num) 64;
Path (21367%num) (11180%num) (11179%num) 64;
Path (21370%num) (11182%num) (11181%num) 64;
Path (21373%num) (11184%num) (11183%num) 64;
Path (21376%num) (11186%num) (11185%num) 64;
Path (21379%num) (11188%num) (11187%num) 64;
Path (21382%num) (11190%num) (11189%num) 64;
Path (21385%num) (11192%num) (11191%num) 64;
Path (21388%num) (11194%num) (11193%num) 64;
Path (21391%num) (11196%num) (11195%num) 64;
Path (21394%num) (11198%num) (11197%num) 64;
Path (21397%num) (11200%num) (11199%num) 64;
Path (21400%num) (11202%num) (11201%num) 64;
Path (21403%num) (11268%num) (11267%num) 64;
Path (21406%num) (11270%num) (11269%num) 64;
Path (21409%num) (11272%num) (11271%num) 64;
Path (21412%num) (11274%num) (11273%num) 64;
Path (21415%num) (11276%num) (11275%num) 64;
Path (21418%num) (11278%num) (11277%num) 64;
Path (21421%num) (11280%num) (11279%num) 64;
Path (21424%num) (11282%num) (11281%num) 64;
Path (21427%num) (11284%num) (11283%num) 64;
Path (21430%num) (11286%num) (11285%num) 64;
Path (21433%num) (11288%num) (11287%num) 64;
Path (21436%num) (11290%num) (11289%num) 64;
Path (21439%num) (11292%num) (11291%num) 64;
Path (21442%num) (11294%num) (11293%num) 64;
Path (21445%num) (11296%num) (11295%num) 64;
Path (21448%num) (11298%num) (11297%num) 64;
Path (21451%num) (11300%num) (11299%num) 64;
Path (21454%num) (11302%num) (11301%num) 64;
Path (21457%num) (11304%num) (11303%num) 64;
Path (21460%num) (11306%num) (11305%num) 64;
Path (21463%num) (11308%num) (11307%num) 64;
Path (21466%num) (11310%num) (11309%num) 64;
Path (21469%num) (11312%num) (11311%num) 64;
Path (21472%num) (11314%num) (11313%num) 64;
Path (21475%num) (11316%num) (11315%num) 64;
Path (21478%num) (11318%num) (11317%num) 64;
Path (21481%num) (11320%num) (11319%num) 64;
Path (21484%num) (11322%num) (11321%num) 64;
Path (21487%num) (11324%num) (11323%num) 64;
Path (21490%num) (11204%num) (11203%num) 64;
Path (21070%num) (11326%num) (11325%num) 64;
Path (21073%num) (11328%num) (11327%num) 64;
Path (21497%num) (11492%num) (11491%num) 64;
Path (21500%num) (11498%num) (11497%num) 64;
Path (21032%num) (11500%num) (11499%num) 64;
Path (21505%num) (11502%num) (11501%num) 64;
Path (20529%num) (11504%num) (11503%num) 64;
Path (21510%num) (11506%num) (11505%num) 64;
Path (19340%num) (11514%num) (11513%num) 64;
Path (21058%num) (11516%num) (11515%num) 64;
Path (20533%num) (11522%num) (11521%num) 64;
Path (21061%num) (11524%num) (11523%num) 64;
Path (21521%num) (11526%num) (11525%num) 64;
Path (21524%num) (11528%num) (11527%num) 64;
Path (21527%num) (11530%num) (11529%num) 64;
Path (21530%num) (11532%num) (11531%num) 64;
Path (21532%num) (11534%num) (11533%num) 32].
Definition indices := [::54797;91069;54409;91068;54800;91294;26150;91293;54803;91078;54805;91292;54807;91291;54425;91290;54810;91289;54812;91288;54814;91287;54816;91286;54818;91285;54820;91070;26245;91066;54823;91072;54825;91080;54827;91165;54829;91164;54831;91163;54833;91162;54835;91161;54837;91160;54839;91159;54841;91158;54843;91157;54845;91156;54847;91155;54849;91154;54851;91153;54853;91152;54855;91151;54857;91150;54859;91149;54861;91148;54863;91147;54865;91146;54867;91145;54869;91144;54871;91143;54873;91142;54875;91141;54877;91140;54879;91139;54881;91138;54883;91137;54885;91136;54887;91135;54889;91134;54891;91133;54893;91132;54895;91131;54897;91130;54899;91129;54901;91128;54903;91127;54905;91126;54907;91125;54909;91124;54911;91123;54913;91122;54915;91121;54917;91120;54919;91119;54921;91118;54923;91117;54925;91116;54927;91115;54929;91114;54931;91113;54933;91112;54935;91111;54937;91110;54939;91109;54941;91108;54943;91107;54945;91106;54947;91105;54949;91104;54951;91103;54953;91102;54955;91101;54957;91100;54959;91099;54961;91098;54963;91097;54965;91096;54967;91095;54969;91094;54971;91093;54973;91092;54975;91091;54977;91090;54979;91089;54981;91088;54983;91087;54985;91086;54987;91085;54989;91084;54991;91255;54993;91254;54995;91253;54997;91252;54999;91251;55001;91250;55003;91249;55005;91248;55007;91247;55009;91246;55011;91245;55013;91244;55015;91243;55017;91242;55019;91241;55021;91240;55023;91239;55025;91238;55027;91237;55029;91236;55031;91235;55033;91234;55035;91233;55037;91232;55039;91231;55041;91230;55043;91229;55045;91228;55047;91227;55049;91194;55051;91193;55053;91192;55055;91191;55057;91190;55059;91189;55061;91188;55063;91187;55065;91186;55067;91185;55069;91184;55071;91183;55073;91182;55075;91181;55077;91180;55079;91179;55081;91178;55083;91177;55085;91176;55087;91175;55089;91174;55091;91173;55093;91172;55095;91171;55097;91170;55099;91169;55101;91168;55103;91167;55105;91166;55107;91226;54827;91165;54829;91164;55111;91082;37899;91079;54803;91078;55115;91077;54443;91076;55118;91075;55120;91071;54820;91070;32489;91067;26245;91066;55125;91065;55127;91064;55129;91063;55131;91062;55133;91061].
Definition fits p := (sink p,width p) \in FixedCSRWidths.FixedCSRWidths.required.
Definition unregistered p := wire p \notin C.reg_ids lo_module_0_stmts.
Lemma locations : FixedCSRCommon.FixedCSRCommon.select indices = flatten (map chain paths).
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) indices.
Proof. vm_compute. reflexivity. Qed.
Lemma wires : all unregistered paths.
Proof. vm_compute. reflexivity. Qed.
Lemma types : all fits paths.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp indices FixedCSRWidths.FixedCSRWidths.required.
Lemma nested {A B:Type} (g:A->seq B) (xs:seq A) x y :
 List.In x xs -> List.In y (g x) -> List.In y (flatten (map g xs)).
Proof.
 elim:xs=>[|v vs IH] //=. move=> [<-|Tail] Mem; apply (@List.in_or_app B (g v) (flatten (map g vs)) y);
 [by left|right;exact (IH Tail Mem)].
Qed.
Lemma member p st : List.In p paths -> List.In st (chain p) -> List.In st lo_module_0_stmts.
Proof.
 move=> M H. have Slot:=nested chain paths p st M H.
 rewrite -locations in Slot. apply (FixedCSRCommon.FixedCSRCommon.selected_nth_member (@Sskip VarOrder.T) _ indices).
 - move=> i X. exact (N.all_list_member _ _ _ _ bounds X).
 - exact Slot.
Qed.
Lemma pending p : List.In p paths -> List.In (link p) nut_pending.
Proof.
 move=> M. exact (pending_generic lo_module_0_stmts (wire p) (register p)
  (member p (link p) M ltac:(right;by left)) (N.all_list_member _ _ _ _ wires M)).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Theorem current p : List.In p paths ->
 Store.acc (sink p) s=low (width p) (Store.acc (register p) s).
Proof.
 move=> M.
 have T:=FixedCSRWidths.FixedCSRWidths.widths snap (sink p) (width p) (N.all_list_member _ _ _ _ types M).
 have A:=nodes snap _ _ (member p (alias p) M ltac:(by left)).
 have [U V]:=node_legacy _ _ _ _ _ _ _ A Logic.eq_refl.
 change (TE.vtyp (sink p) te=TE.vtyp (wire p) te) in U.
 have Wt:TE.vtyp (wire p) te=Fuint (width p) by rewrite -U.
 have [v [Eq G]]:=connect snap _ _ (pending p M).
 change (Some (Store.acc (register p) s)=Some v) in Eq. injection Eq as Eq. subst v.
 change (Store.acc (sink p) s=C.fit (TE.vtyp (wire p) te) (Store.acc (wire p) s)) in V.
 by rewrite V G Wt fit_idempotent fit_uint_low.
Qed.
End Runtime.
Print Assumptions current.
End FixedCSRAliases.
