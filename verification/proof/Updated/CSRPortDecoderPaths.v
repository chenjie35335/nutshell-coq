From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoInputKeys LoEvalInputs LoExpressionFacts
  LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts
  TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutProof Require Import MscratchWriteOwnerZero.
From NutUpdated Require Import UpdatedStatic ResetExecution TLBExecution TLBStartup CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters PCPortCursor EventPortHistory EventPortCommitRegisters EventPortCommit CSRPortData CSRPortWindow CSRIdPredicates.
From NutUpdated Require Import EventPortSignals EventPortDelay.
From NutUpdated Require Import CSRTypePath CSRPortDecode CSRPortALU.
From NutUpdated Require Import CSRPortQueueRead CSRPortQueuePush.
Module CSRPortDecoderPaths.
Import CheckerRows.CheckerRows.
Module T := CSRTypePath.CSRTypePath.
Definition leaves : seq VarOrder.T := [::
].
Definition ss : seq C.stmt := [::
 lo_module_0_stmt_10826; lo_module_0_stmt_10827; lo_module_0_stmt_10828; lo_module_0_stmt_10829; lo_module_0_stmt_10830; lo_module_0_stmt_10831; lo_module_0_stmt_10832;
 lo_module_0_stmt_10833; lo_module_0_stmt_10834; lo_module_0_stmt_10835; lo_module_0_stmt_10836; lo_module_0_stmt_10837; lo_module_0_stmt_10838; lo_module_0_stmt_10839;
 lo_module_0_stmt_10840; lo_module_0_stmt_10841; lo_module_0_stmt_10842; lo_module_0_stmt_10843; lo_module_0_stmt_10844; lo_module_0_stmt_10845; lo_module_0_stmt_10846;
 lo_module_0_stmt_10847; lo_module_0_stmt_10848; lo_module_0_stmt_10849; lo_module_0_stmt_10850; lo_module_0_stmt_10851; lo_module_0_stmt_10852; lo_module_0_stmt_10853;
 lo_module_0_stmt_10854; lo_module_0_stmt_10855; lo_module_0_stmt_10856; lo_module_0_stmt_10857; lo_module_0_stmt_10858; lo_module_0_stmt_10859; lo_module_0_stmt_10860;
 lo_module_0_stmt_10861; lo_module_0_stmt_10862; lo_module_0_stmt_10863; lo_module_0_stmt_10864; lo_module_0_stmt_10865; lo_module_0_stmt_10866; lo_module_0_stmt_10867;
 lo_module_0_stmt_10868; lo_module_0_stmt_10869; lo_module_0_stmt_10870; lo_module_0_stmt_10871; lo_module_0_stmt_10872; lo_module_0_stmt_10873; lo_module_0_stmt_10874;
 lo_module_0_stmt_10875; lo_module_0_stmt_10876; lo_module_0_stmt_10877; lo_module_0_stmt_10878; lo_module_0_stmt_10879; lo_module_0_stmt_10880; lo_module_0_stmt_10881;
 lo_module_0_stmt_10882; lo_module_0_stmt_10883; lo_module_0_stmt_10884; lo_module_0_stmt_10885; lo_module_0_stmt_10886; lo_module_0_stmt_10887; lo_module_0_stmt_10888;
 lo_module_0_stmt_10889; lo_module_0_stmt_10890; lo_module_0_stmt_10891; lo_module_0_stmt_10892; lo_module_0_stmt_10893; lo_module_0_stmt_10894; lo_module_0_stmt_10895;
 lo_module_0_stmt_10896; lo_module_0_stmt_10897; lo_module_0_stmt_10898; lo_module_0_stmt_10899; lo_module_0_stmt_10900; lo_module_0_stmt_10901; lo_module_0_stmt_10902;
 lo_module_0_stmt_10903; lo_module_0_stmt_10904; lo_module_0_stmt_10905; lo_module_0_stmt_10906; lo_module_0_stmt_10907; lo_module_0_stmt_10908; lo_module_0_stmt_10909;
 lo_module_0_stmt_10910; lo_module_0_stmt_10911; lo_module_0_stmt_10912; lo_module_0_stmt_10913; lo_module_0_stmt_10914; lo_module_0_stmt_10915; lo_module_0_stmt_10916;
 lo_module_0_stmt_10917; lo_module_0_stmt_10918; lo_module_0_stmt_10919; lo_module_0_stmt_10920; lo_module_0_stmt_10921; lo_module_0_stmt_10922; lo_module_0_stmt_10923;
 lo_module_0_stmt_10924; lo_module_0_stmt_10925; lo_module_0_stmt_10926; lo_module_0_stmt_10927; lo_module_0_stmt_10928; lo_module_0_stmt_10929; lo_module_0_stmt_10930;
 lo_module_0_stmt_10931; lo_module_0_stmt_10932; lo_module_0_stmt_10933; lo_module_0_stmt_10934; lo_module_0_stmt_10935; lo_module_0_stmt_10936; lo_module_0_stmt_10937;
 lo_module_0_stmt_10938; lo_module_0_stmt_10939; lo_module_0_stmt_10940; lo_module_0_stmt_10941; lo_module_0_stmt_10942; lo_module_0_stmt_10943; lo_module_0_stmt_10944;
 lo_module_0_stmt_10945; lo_module_0_stmt_10946; lo_module_0_stmt_10947; lo_module_0_stmt_10948; lo_module_0_stmt_10949; lo_module_0_stmt_10961; lo_module_0_stmt_11620;
 lo_module_0_stmt_11625; lo_module_0_stmt_11629; lo_module_0_stmt_11630; lo_module_0_stmt_12373; lo_module_0_stmt_12374; lo_module_0_stmt_12375; lo_module_0_stmt_12376;
 lo_module_0_stmt_12377; lo_module_0_stmt_12378; lo_module_0_stmt_12379; lo_module_0_stmt_12380; lo_module_0_stmt_12381; lo_module_0_stmt_12382; lo_module_0_stmt_12383;
 lo_module_0_stmt_12384; lo_module_0_stmt_12385; lo_module_0_stmt_12386; lo_module_0_stmt_12387; lo_module_0_stmt_12388; lo_module_0_stmt_12389; lo_module_0_stmt_12390;
 lo_module_0_stmt_12391; lo_module_0_stmt_12392; lo_module_0_stmt_12393; lo_module_0_stmt_12394; lo_module_0_stmt_12395; lo_module_0_stmt_12396; lo_module_0_stmt_12397;
 lo_module_0_stmt_12398; lo_module_0_stmt_12399; lo_module_0_stmt_12400; lo_module_0_stmt_12401; lo_module_0_stmt_12402; lo_module_0_stmt_12403; lo_module_0_stmt_12404;
 lo_module_0_stmt_12405; lo_module_0_stmt_12406; lo_module_0_stmt_12407; lo_module_0_stmt_12408; lo_module_0_stmt_12409; lo_module_0_stmt_12410; lo_module_0_stmt_12411;
 lo_module_0_stmt_12412; lo_module_0_stmt_12413; lo_module_0_stmt_12414; lo_module_0_stmt_12415; lo_module_0_stmt_12416; lo_module_0_stmt_12417; lo_module_0_stmt_12418;
 lo_module_0_stmt_12419; lo_module_0_stmt_12420; lo_module_0_stmt_12421; lo_module_0_stmt_12422; lo_module_0_stmt_12423; lo_module_0_stmt_12424; lo_module_0_stmt_12425;
 lo_module_0_stmt_12426; lo_module_0_stmt_12427; lo_module_0_stmt_12428; lo_module_0_stmt_12429; lo_module_0_stmt_12430; lo_module_0_stmt_12431; lo_module_0_stmt_12432;
 lo_module_0_stmt_12433; lo_module_0_stmt_12434; lo_module_0_stmt_12435; lo_module_0_stmt_12436; lo_module_0_stmt_12437; lo_module_0_stmt_12438; lo_module_0_stmt_12439;
 lo_module_0_stmt_12440; lo_module_0_stmt_12441; lo_module_0_stmt_12442; lo_module_0_stmt_12443; lo_module_0_stmt_12444; lo_module_0_stmt_12445; lo_module_0_stmt_12446;
 lo_module_0_stmt_12447; lo_module_0_stmt_12448; lo_module_0_stmt_12449; lo_module_0_stmt_12450; lo_module_0_stmt_12451; lo_module_0_stmt_12452; lo_module_0_stmt_12453;
 lo_module_0_stmt_12454; lo_module_0_stmt_12455; lo_module_0_stmt_12456; lo_module_0_stmt_12457; lo_module_0_stmt_12458; lo_module_0_stmt_12459; lo_module_0_stmt_12460;
 lo_module_0_stmt_12461; lo_module_0_stmt_12462; lo_module_0_stmt_12463; lo_module_0_stmt_12464; lo_module_0_stmt_12465; lo_module_0_stmt_12466; lo_module_0_stmt_12467;
 lo_module_0_stmt_12468; lo_module_0_stmt_12469; lo_module_0_stmt_12470; lo_module_0_stmt_12471; lo_module_0_stmt_12472; lo_module_0_stmt_12473; lo_module_0_stmt_12474;
 lo_module_0_stmt_12475; lo_module_0_stmt_12476; lo_module_0_stmt_12477; lo_module_0_stmt_12478; lo_module_0_stmt_12479; lo_module_0_stmt_12480; lo_module_0_stmt_12481;
 lo_module_0_stmt_12482; lo_module_0_stmt_12483; lo_module_0_stmt_12484; lo_module_0_stmt_12485; lo_module_0_stmt_12486; lo_module_0_stmt_12487; lo_module_0_stmt_12488;
 lo_module_0_stmt_12489; lo_module_0_stmt_12490; lo_module_0_stmt_12491; lo_module_0_stmt_12492; lo_module_0_stmt_12493; lo_module_0_stmt_12494; lo_module_0_stmt_12495;
 lo_module_0_stmt_12496; lo_module_0_stmt_12508; lo_module_0_stmt_13167; lo_module_0_stmt_13172; lo_module_0_stmt_13176; lo_module_0_stmt_13177; lo_module_0_stmt_10578;
 lo_module_0_stmt_10579; lo_module_0_stmt_10580; lo_module_0_stmt_10581; lo_module_0_stmt_10582; lo_module_0_stmt_10583; lo_module_0_stmt_10584; lo_module_0_stmt_10585;
 lo_module_0_stmt_10586; lo_module_0_stmt_10587; lo_module_0_stmt_10588; lo_module_0_stmt_10589; lo_module_0_stmt_10590; lo_module_0_stmt_10591; lo_module_0_stmt_10592;
 lo_module_0_stmt_10593; lo_module_0_stmt_10594; lo_module_0_stmt_10595; lo_module_0_stmt_10596; lo_module_0_stmt_10597; lo_module_0_stmt_10598; lo_module_0_stmt_10599;
 lo_module_0_stmt_10600; lo_module_0_stmt_10601; lo_module_0_stmt_10602; lo_module_0_stmt_10603; lo_module_0_stmt_10604; lo_module_0_stmt_10605; lo_module_0_stmt_10606;
 lo_module_0_stmt_10607; lo_module_0_stmt_10608; lo_module_0_stmt_10609; lo_module_0_stmt_10610; lo_module_0_stmt_10611; lo_module_0_stmt_10612; lo_module_0_stmt_10613;
 lo_module_0_stmt_10614; lo_module_0_stmt_10615; lo_module_0_stmt_10616; lo_module_0_stmt_10617; lo_module_0_stmt_10618; lo_module_0_stmt_10619; lo_module_0_stmt_10620;
 lo_module_0_stmt_10621; lo_module_0_stmt_10622; lo_module_0_stmt_10623; lo_module_0_stmt_10624; lo_module_0_stmt_10625; lo_module_0_stmt_10626; lo_module_0_stmt_10627;
 lo_module_0_stmt_10628; lo_module_0_stmt_10629; lo_module_0_stmt_10630; lo_module_0_stmt_10631; lo_module_0_stmt_10632; lo_module_0_stmt_10633; lo_module_0_stmt_10634;
 lo_module_0_stmt_10635; lo_module_0_stmt_10636; lo_module_0_stmt_10637; lo_module_0_stmt_10638; lo_module_0_stmt_10639; lo_module_0_stmt_10640; lo_module_0_stmt_10641;
 lo_module_0_stmt_10642; lo_module_0_stmt_10643; lo_module_0_stmt_10644; lo_module_0_stmt_10645; lo_module_0_stmt_10646; lo_module_0_stmt_10647; lo_module_0_stmt_10648;
 lo_module_0_stmt_10649; lo_module_0_stmt_10650; lo_module_0_stmt_10651; lo_module_0_stmt_10652; lo_module_0_stmt_10653; lo_module_0_stmt_10654; lo_module_0_stmt_10655;
 lo_module_0_stmt_10656; lo_module_0_stmt_10657; lo_module_0_stmt_10658; lo_module_0_stmt_10659; lo_module_0_stmt_10660; lo_module_0_stmt_10661; lo_module_0_stmt_10662;
 lo_module_0_stmt_10663; lo_module_0_stmt_10664; lo_module_0_stmt_10665; lo_module_0_stmt_10666; lo_module_0_stmt_10667; lo_module_0_stmt_10668; lo_module_0_stmt_10669;
 lo_module_0_stmt_10670; lo_module_0_stmt_10671; lo_module_0_stmt_10672; lo_module_0_stmt_10673; lo_module_0_stmt_10674; lo_module_0_stmt_10675; lo_module_0_stmt_10676;
 lo_module_0_stmt_10677; lo_module_0_stmt_10678; lo_module_0_stmt_10679; lo_module_0_stmt_10680; lo_module_0_stmt_10681; lo_module_0_stmt_10682; lo_module_0_stmt_10683;
 lo_module_0_stmt_10684; lo_module_0_stmt_10685; lo_module_0_stmt_10686; lo_module_0_stmt_10687; lo_module_0_stmt_10688; lo_module_0_stmt_10689; lo_module_0_stmt_10690;
 lo_module_0_stmt_10691; lo_module_0_stmt_10692; lo_module_0_stmt_10693; lo_module_0_stmt_10694; lo_module_0_stmt_10695; lo_module_0_stmt_10696; lo_module_0_stmt_10697;
 lo_module_0_stmt_10698; lo_module_0_stmt_10699; lo_module_0_stmt_10700; lo_module_0_stmt_10701; lo_module_0_stmt_12125; lo_module_0_stmt_12126; lo_module_0_stmt_12127;
 lo_module_0_stmt_12128; lo_module_0_stmt_12129; lo_module_0_stmt_12130; lo_module_0_stmt_12131; lo_module_0_stmt_12132; lo_module_0_stmt_12133; lo_module_0_stmt_12134;
 lo_module_0_stmt_12135; lo_module_0_stmt_12136; lo_module_0_stmt_12137; lo_module_0_stmt_12138; lo_module_0_stmt_12139; lo_module_0_stmt_12140; lo_module_0_stmt_12141;
 lo_module_0_stmt_12142; lo_module_0_stmt_12143; lo_module_0_stmt_12144; lo_module_0_stmt_12145; lo_module_0_stmt_12146; lo_module_0_stmt_12147; lo_module_0_stmt_12148;
 lo_module_0_stmt_12149; lo_module_0_stmt_12150; lo_module_0_stmt_12151; lo_module_0_stmt_12152; lo_module_0_stmt_12153; lo_module_0_stmt_12154; lo_module_0_stmt_12155;
 lo_module_0_stmt_12156; lo_module_0_stmt_12157; lo_module_0_stmt_12158; lo_module_0_stmt_12159; lo_module_0_stmt_12160; lo_module_0_stmt_12161; lo_module_0_stmt_12162;
 lo_module_0_stmt_12163; lo_module_0_stmt_12164; lo_module_0_stmt_12165; lo_module_0_stmt_12166; lo_module_0_stmt_12167; lo_module_0_stmt_12168; lo_module_0_stmt_12169;
 lo_module_0_stmt_12170; lo_module_0_stmt_12171; lo_module_0_stmt_12172; lo_module_0_stmt_12173; lo_module_0_stmt_12174; lo_module_0_stmt_12175; lo_module_0_stmt_12176;
 lo_module_0_stmt_12177; lo_module_0_stmt_12178; lo_module_0_stmt_12179; lo_module_0_stmt_12180; lo_module_0_stmt_12181; lo_module_0_stmt_12182; lo_module_0_stmt_12183;
 lo_module_0_stmt_12184; lo_module_0_stmt_12185; lo_module_0_stmt_12186; lo_module_0_stmt_12187; lo_module_0_stmt_12188; lo_module_0_stmt_12189; lo_module_0_stmt_12190;
 lo_module_0_stmt_12191; lo_module_0_stmt_12192; lo_module_0_stmt_12193; lo_module_0_stmt_12194; lo_module_0_stmt_12195; lo_module_0_stmt_12196; lo_module_0_stmt_12197;
 lo_module_0_stmt_12198; lo_module_0_stmt_12199; lo_module_0_stmt_12200; lo_module_0_stmt_12201; lo_module_0_stmt_12202; lo_module_0_stmt_12203; lo_module_0_stmt_12204;
 lo_module_0_stmt_12205; lo_module_0_stmt_12206; lo_module_0_stmt_12207; lo_module_0_stmt_12208; lo_module_0_stmt_12209; lo_module_0_stmt_12210; lo_module_0_stmt_12211;
 lo_module_0_stmt_12212; lo_module_0_stmt_12213; lo_module_0_stmt_12214; lo_module_0_stmt_12215; lo_module_0_stmt_12216; lo_module_0_stmt_12217; lo_module_0_stmt_12218;
 lo_module_0_stmt_12219; lo_module_0_stmt_12220; lo_module_0_stmt_12221; lo_module_0_stmt_12222; lo_module_0_stmt_12223; lo_module_0_stmt_12224; lo_module_0_stmt_12225;
 lo_module_0_stmt_12226; lo_module_0_stmt_12227; lo_module_0_stmt_12228; lo_module_0_stmt_12229; lo_module_0_stmt_12230; lo_module_0_stmt_12231; lo_module_0_stmt_12232;
 lo_module_0_stmt_12233; lo_module_0_stmt_12234; lo_module_0_stmt_12235; lo_module_0_stmt_12236; lo_module_0_stmt_12237; lo_module_0_stmt_12238; lo_module_0_stmt_12239;
 lo_module_0_stmt_12240; lo_module_0_stmt_12241; lo_module_0_stmt_12242; lo_module_0_stmt_12243; lo_module_0_stmt_12244; lo_module_0_stmt_12245; lo_module_0_stmt_12246;
 lo_module_0_stmt_12247; lo_module_0_stmt_12248; lo_module_0_stmt_10702; lo_module_0_stmt_10703; lo_module_0_stmt_10704; lo_module_0_stmt_10705; lo_module_0_stmt_10706;
 lo_module_0_stmt_10707; lo_module_0_stmt_10708; lo_module_0_stmt_10709; lo_module_0_stmt_10710; lo_module_0_stmt_10711; lo_module_0_stmt_10712; lo_module_0_stmt_10713;
 lo_module_0_stmt_10714; lo_module_0_stmt_10715; lo_module_0_stmt_10716; lo_module_0_stmt_10717; lo_module_0_stmt_10718; lo_module_0_stmt_10719; lo_module_0_stmt_10720;
 lo_module_0_stmt_10721; lo_module_0_stmt_10722; lo_module_0_stmt_10723; lo_module_0_stmt_10724; lo_module_0_stmt_10725; lo_module_0_stmt_10726; lo_module_0_stmt_10727;
 lo_module_0_stmt_10728; lo_module_0_stmt_10729; lo_module_0_stmt_10730; lo_module_0_stmt_10731; lo_module_0_stmt_10732; lo_module_0_stmt_10733; lo_module_0_stmt_10734;
 lo_module_0_stmt_10735; lo_module_0_stmt_10736; lo_module_0_stmt_10737; lo_module_0_stmt_10738; lo_module_0_stmt_10739; lo_module_0_stmt_10740; lo_module_0_stmt_10741;
 lo_module_0_stmt_10742; lo_module_0_stmt_10743; lo_module_0_stmt_10744; lo_module_0_stmt_10745; lo_module_0_stmt_10746; lo_module_0_stmt_10747; lo_module_0_stmt_10748;
 lo_module_0_stmt_10749; lo_module_0_stmt_10750; lo_module_0_stmt_10751; lo_module_0_stmt_10752; lo_module_0_stmt_10753; lo_module_0_stmt_10754; lo_module_0_stmt_10755;
 lo_module_0_stmt_10756; lo_module_0_stmt_10757; lo_module_0_stmt_10758; lo_module_0_stmt_10759; lo_module_0_stmt_10760; lo_module_0_stmt_10761; lo_module_0_stmt_10762;
 lo_module_0_stmt_10763; lo_module_0_stmt_10764; lo_module_0_stmt_10765; lo_module_0_stmt_10766; lo_module_0_stmt_10767; lo_module_0_stmt_10768; lo_module_0_stmt_10769;
 lo_module_0_stmt_10770; lo_module_0_stmt_10771; lo_module_0_stmt_10772; lo_module_0_stmt_10773; lo_module_0_stmt_10774; lo_module_0_stmt_10775; lo_module_0_stmt_10776;
 lo_module_0_stmt_10777; lo_module_0_stmt_10778; lo_module_0_stmt_10779; lo_module_0_stmt_10780; lo_module_0_stmt_10781; lo_module_0_stmt_10782; lo_module_0_stmt_10783;
 lo_module_0_stmt_10784; lo_module_0_stmt_10785; lo_module_0_stmt_10786; lo_module_0_stmt_10787; lo_module_0_stmt_10788; lo_module_0_stmt_10789; lo_module_0_stmt_10790;
 lo_module_0_stmt_10791; lo_module_0_stmt_10792; lo_module_0_stmt_10793; lo_module_0_stmt_10794; lo_module_0_stmt_10795; lo_module_0_stmt_10796; lo_module_0_stmt_10797;
 lo_module_0_stmt_10798; lo_module_0_stmt_10799; lo_module_0_stmt_10800; lo_module_0_stmt_10801; lo_module_0_stmt_10802; lo_module_0_stmt_10803; lo_module_0_stmt_10804;
 lo_module_0_stmt_10805; lo_module_0_stmt_10806; lo_module_0_stmt_10807; lo_module_0_stmt_10808; lo_module_0_stmt_10809; lo_module_0_stmt_10810; lo_module_0_stmt_10811;
 lo_module_0_stmt_10812; lo_module_0_stmt_10813; lo_module_0_stmt_10814; lo_module_0_stmt_10815; lo_module_0_stmt_10816; lo_module_0_stmt_10817; lo_module_0_stmt_10818;
 lo_module_0_stmt_10819; lo_module_0_stmt_10820; lo_module_0_stmt_10821; lo_module_0_stmt_10822; lo_module_0_stmt_10823; lo_module_0_stmt_10824; lo_module_0_stmt_10825;
 lo_module_0_stmt_12249; lo_module_0_stmt_12250; lo_module_0_stmt_12251; lo_module_0_stmt_12252; lo_module_0_stmt_12253; lo_module_0_stmt_12254; lo_module_0_stmt_12255;
 lo_module_0_stmt_12256; lo_module_0_stmt_12257; lo_module_0_stmt_12258; lo_module_0_stmt_12259; lo_module_0_stmt_12260; lo_module_0_stmt_12261; lo_module_0_stmt_12262;
 lo_module_0_stmt_12263; lo_module_0_stmt_12264; lo_module_0_stmt_12265; lo_module_0_stmt_12266; lo_module_0_stmt_12267; lo_module_0_stmt_12268; lo_module_0_stmt_12269;
 lo_module_0_stmt_12270; lo_module_0_stmt_12271; lo_module_0_stmt_12272; lo_module_0_stmt_12273; lo_module_0_stmt_12274; lo_module_0_stmt_12275; lo_module_0_stmt_12276;
 lo_module_0_stmt_12277; lo_module_0_stmt_12278; lo_module_0_stmt_12279; lo_module_0_stmt_12280; lo_module_0_stmt_12281; lo_module_0_stmt_12282; lo_module_0_stmt_12283;
 lo_module_0_stmt_12284; lo_module_0_stmt_12285; lo_module_0_stmt_12286; lo_module_0_stmt_12287; lo_module_0_stmt_12288; lo_module_0_stmt_12289; lo_module_0_stmt_12290;
 lo_module_0_stmt_12291; lo_module_0_stmt_12292; lo_module_0_stmt_12293; lo_module_0_stmt_12294; lo_module_0_stmt_12295; lo_module_0_stmt_12296; lo_module_0_stmt_12297;
 lo_module_0_stmt_12298; lo_module_0_stmt_12299; lo_module_0_stmt_12300; lo_module_0_stmt_12301; lo_module_0_stmt_12302; lo_module_0_stmt_12303; lo_module_0_stmt_12304;
 lo_module_0_stmt_12305; lo_module_0_stmt_12306; lo_module_0_stmt_12307; lo_module_0_stmt_12308; lo_module_0_stmt_12309; lo_module_0_stmt_12310; lo_module_0_stmt_12311;
 lo_module_0_stmt_12312; lo_module_0_stmt_12313; lo_module_0_stmt_12314; lo_module_0_stmt_12315; lo_module_0_stmt_12316; lo_module_0_stmt_12317; lo_module_0_stmt_12318;
 lo_module_0_stmt_12319; lo_module_0_stmt_12320; lo_module_0_stmt_12321; lo_module_0_stmt_12322; lo_module_0_stmt_12323; lo_module_0_stmt_12324; lo_module_0_stmt_12325;
 lo_module_0_stmt_12326; lo_module_0_stmt_12327; lo_module_0_stmt_12328; lo_module_0_stmt_12329; lo_module_0_stmt_12330; lo_module_0_stmt_12331; lo_module_0_stmt_12332;
 lo_module_0_stmt_12333; lo_module_0_stmt_12334; lo_module_0_stmt_12335; lo_module_0_stmt_12336; lo_module_0_stmt_12337; lo_module_0_stmt_12338; lo_module_0_stmt_12339;
 lo_module_0_stmt_12340; lo_module_0_stmt_12341; lo_module_0_stmt_12342; lo_module_0_stmt_12343; lo_module_0_stmt_12344; lo_module_0_stmt_12345; lo_module_0_stmt_12346;
 lo_module_0_stmt_12347; lo_module_0_stmt_12348; lo_module_0_stmt_12349; lo_module_0_stmt_12350; lo_module_0_stmt_12351; lo_module_0_stmt_12352; lo_module_0_stmt_12353;
 lo_module_0_stmt_12354; lo_module_0_stmt_12355; lo_module_0_stmt_12356; lo_module_0_stmt_12357; lo_module_0_stmt_12358; lo_module_0_stmt_12359; lo_module_0_stmt_12360;
 lo_module_0_stmt_12361; lo_module_0_stmt_12362; lo_module_0_stmt_12363; lo_module_0_stmt_12364; lo_module_0_stmt_12365; lo_module_0_stmt_12366; lo_module_0_stmt_12367;
 lo_module_0_stmt_12368; lo_module_0_stmt_12369; lo_module_0_stmt_12370; lo_module_0_stmt_12371; lo_module_0_stmt_12372].
Definition positions : seq nat := [::
 10826; 10827; 10828; 10829; 10830; 10831; 10832;
 10833; 10834; 10835; 10836; 10837; 10838; 10839;
 10840; 10841; 10842; 10843; 10844; 10845; 10846;
 10847; 10848; 10849; 10850; 10851; 10852; 10853;
 10854; 10855; 10856; 10857; 10858; 10859; 10860;
 10861; 10862; 10863; 10864; 10865; 10866; 10867;
 10868; 10869; 10870; 10871; 10872; 10873; 10874;
 10875; 10876; 10877; 10878; 10879; 10880; 10881;
 10882; 10883; 10884; 10885; 10886; 10887; 10888;
 10889; 10890; 10891; 10892; 10893; 10894; 10895;
 10896; 10897; 10898; 10899; 10900; 10901; 10902;
 10903; 10904; 10905; 10906; 10907; 10908; 10909;
 10910; 10911; 10912; 10913; 10914; 10915; 10916;
 10917; 10918; 10919; 10920; 10921; 10922; 10923;
 10924; 10925; 10926; 10927; 10928; 10929; 10930;
 10931; 10932; 10933; 10934; 10935; 10936; 10937;
 10938; 10939; 10940; 10941; 10942; 10943; 10944;
 10945; 10946; 10947; 10948; 10949; 10961; 11620;
 11625; 11629; 11630; 12373; 12374; 12375; 12376;
 12377; 12378; 12379; 12380; 12381; 12382; 12383;
 12384; 12385; 12386; 12387; 12388; 12389; 12390;
 12391; 12392; 12393; 12394; 12395; 12396; 12397;
 12398; 12399; 12400; 12401; 12402; 12403; 12404;
 12405; 12406; 12407; 12408; 12409; 12410; 12411;
 12412; 12413; 12414; 12415; 12416; 12417; 12418;
 12419; 12420; 12421; 12422; 12423; 12424; 12425;
 12426; 12427; 12428; 12429; 12430; 12431; 12432;
 12433; 12434; 12435; 12436; 12437; 12438; 12439;
 12440; 12441; 12442; 12443; 12444; 12445; 12446;
 12447; 12448; 12449; 12450; 12451; 12452; 12453;
 12454; 12455; 12456; 12457; 12458; 12459; 12460;
 12461; 12462; 12463; 12464; 12465; 12466; 12467;
 12468; 12469; 12470; 12471; 12472; 12473; 12474;
 12475; 12476; 12477; 12478; 12479; 12480; 12481;
 12482; 12483; 12484; 12485; 12486; 12487; 12488;
 12489; 12490; 12491; 12492; 12493; 12494; 12495;
 12496; 12508; 13167; 13172; 13176; 13177; 10578;
 10579; 10580; 10581; 10582; 10583; 10584; 10585;
 10586; 10587; 10588; 10589; 10590; 10591; 10592;
 10593; 10594; 10595; 10596; 10597; 10598; 10599;
 10600; 10601; 10602; 10603; 10604; 10605; 10606;
 10607; 10608; 10609; 10610; 10611; 10612; 10613;
 10614; 10615; 10616; 10617; 10618; 10619; 10620;
 10621; 10622; 10623; 10624; 10625; 10626; 10627;
 10628; 10629; 10630; 10631; 10632; 10633; 10634;
 10635; 10636; 10637; 10638; 10639; 10640; 10641;
 10642; 10643; 10644; 10645; 10646; 10647; 10648;
 10649; 10650; 10651; 10652; 10653; 10654; 10655;
 10656; 10657; 10658; 10659; 10660; 10661; 10662;
 10663; 10664; 10665; 10666; 10667; 10668; 10669;
 10670; 10671; 10672; 10673; 10674; 10675; 10676;
 10677; 10678; 10679; 10680; 10681; 10682; 10683;
 10684; 10685; 10686; 10687; 10688; 10689; 10690;
 10691; 10692; 10693; 10694; 10695; 10696; 10697;
 10698; 10699; 10700; 10701; 12125; 12126; 12127;
 12128; 12129; 12130; 12131; 12132; 12133; 12134;
 12135; 12136; 12137; 12138; 12139; 12140; 12141;
 12142; 12143; 12144; 12145; 12146; 12147; 12148;
 12149; 12150; 12151; 12152; 12153; 12154; 12155;
 12156; 12157; 12158; 12159; 12160; 12161; 12162;
 12163; 12164; 12165; 12166; 12167; 12168; 12169;
 12170; 12171; 12172; 12173; 12174; 12175; 12176;
 12177; 12178; 12179; 12180; 12181; 12182; 12183;
 12184; 12185; 12186; 12187; 12188; 12189; 12190;
 12191; 12192; 12193; 12194; 12195; 12196; 12197;
 12198; 12199; 12200; 12201; 12202; 12203; 12204;
 12205; 12206; 12207; 12208; 12209; 12210; 12211;
 12212; 12213; 12214; 12215; 12216; 12217; 12218;
 12219; 12220; 12221; 12222; 12223; 12224; 12225;
 12226; 12227; 12228; 12229; 12230; 12231; 12232;
 12233; 12234; 12235; 12236; 12237; 12238; 12239;
 12240; 12241; 12242; 12243; 12244; 12245; 12246;
 12247; 12248; 10702; 10703; 10704; 10705; 10706;
 10707; 10708; 10709; 10710; 10711; 10712; 10713;
 10714; 10715; 10716; 10717; 10718; 10719; 10720;
 10721; 10722; 10723; 10724; 10725; 10726; 10727;
 10728; 10729; 10730; 10731; 10732; 10733; 10734;
 10735; 10736; 10737; 10738; 10739; 10740; 10741;
 10742; 10743; 10744; 10745; 10746; 10747; 10748;
 10749; 10750; 10751; 10752; 10753; 10754; 10755;
 10756; 10757; 10758; 10759; 10760; 10761; 10762;
 10763; 10764; 10765; 10766; 10767; 10768; 10769;
 10770; 10771; 10772; 10773; 10774; 10775; 10776;
 10777; 10778; 10779; 10780; 10781; 10782; 10783;
 10784; 10785; 10786; 10787; 10788; 10789; 10790;
 10791; 10792; 10793; 10794; 10795; 10796; 10797;
 10798; 10799; 10800; 10801; 10802; 10803; 10804;
 10805; 10806; 10807; 10808; 10809; 10810; 10811;
 10812; 10813; 10814; 10815; 10816; 10817; 10818;
 10819; 10820; 10821; 10822; 10823; 10824; 10825;
 12249; 12250; 12251; 12252; 12253; 12254; 12255;
 12256; 12257; 12258; 12259; 12260; 12261; 12262;
 12263; 12264; 12265; 12266; 12267; 12268; 12269;
 12270; 12271; 12272; 12273; 12274; 12275; 12276;
 12277; 12278; 12279; 12280; 12281; 12282; 12283;
 12284; 12285; 12286; 12287; 12288; 12289; 12290;
 12291; 12292; 12293; 12294; 12295; 12296; 12297;
 12298; 12299; 12300; 12301; 12302; 12303; 12304;
 12305; 12306; 12307; 12308; 12309; 12310; 12311;
 12312; 12313; 12314; 12315; 12316; 12317; 12318;
 12319; 12320; 12321; 12322; 12323; 12324; 12325;
 12326; 12327; 12328; 12329; 12330; 12331; 12332;
 12333; 12334; 12335; 12336; 12337; 12338; 12339;
 12340; 12341; 12342; 12343; 12344; 12345; 12346;
 12347; 12348; 12349; 12350; 12351; 12352; 12353;
 12354; 12355; 12356; 12357; 12358; 12359; 12360;
 12361; 12362; 12363; 12364; 12365; 12366; 12367;
 12368; 12369; 12370; 12371; 12372].
Definition required : seq (VarOrder.T * nat) := [::
 ((85440%num),7); ((84055%num),7); ((86102%num),7); ((84717%num),7); ((86108%num),4); ((84723%num),4); ((86105%num),3);
 ((84720%num),3)].
Lemma locations : select positions = ss.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma no_nodes : all (fun v=>S.lookup v S.table == None) leaves.
Proof. vm_compute. reflexivity. Qed.
Lemma ready : T.ready leaves ss = true.
Proof. vm_compute. reflexivity. Qed.
Lemma verified : let te := T.infer S.base ss in
 all (fun kv => TE.vtyp kv.1 te == Fuint kv.2) required = true.
Proof. vm_compute. reflexivity. Qed.
Lemma available : let ids := T.outputs leaves ss in
 all (fun kv => kv.1 \in ids) required = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp T.infer T.outputs ss leaves positions required.
Lemma member st : List.In st ss -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Lemma widths {choices phase states state te} (snap:S.snapshot choices phase states state te) i w :
 (i,w) \in required -> TE.vtyp i te = Fuint w.
Proof.
 move=> H. have M : List.In (i,w) required.
 { move: H. generalize required. elim=> [|p ps IH] //=. rewrite inE.
   move/orP=> [/eqP ->|H]; [by left|right; exact (IH H)]. }
 have Nodes v e : List.In (@Snode VarOrder.T v e) ss -> TE.vtyp v te = L.type_of_fexpr e te.
 { move=> Incl. exact (proj1 (S.nodes snap _ _ (member _ Incl))). }
 have Base : T.agrees leaves te S.base.
 { move=> v H0. exact (S.frame snap v (eqP (N.all_list_member _ _ _ _ no_nodes H0))). }
 have Ag := T.infer_sound te ss leaves S.base Nodes ready Base.
 have Av := N.all_list_member _ _ _ _ available M.
 have Verified := N.all_list_member _ _ _ _ verified M.
 rewrite (Ag i (T.available _ _ Av)). exact (eqP Verified).
Qed.
Print Assumptions widths.

Import CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Definition word (p:bool) := if p then 83840%num else 83795%num.
Definition unit (p:bool) := if p then 85359%num else 83973%num.
Definition function (p:bool) := if p then 85358%num else 83972%num.
Definition entry (p:bool) z := if p then inputA z else inputB z.
Lemma word_route (p:bool) : chain S.table S.base CheckerWiring.regs (bits_of Instruction) (entry p Instruction) (word p)
 (if p then [::15704;13324;11715] else [::15760;13380;13262]).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma unit_route (p:bool) : chain S.table S.base CheckerWiring.regs (bits_of FunctionalUnit) (entry p FunctionalUnit) (unit p)
 (if p then [::15745;13365;11756] else [::15801;13421;13303]).
Proof. destruct p;vm_compute;reflexivity. Qed.
Lemma function_route (p:bool) : chain S.table S.base CheckerWiring.regs (bits_of Op) (entry p Op) (function p)
 (if p then [::15746;13366;11757] else [::15802;13422;13304]).
Proof. destruct p;vm_compute;reflexivity. Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma word_value p : decoded Instruction p s = fitted Instruction (Store.acc (word p) s).
Proof.
 unfold decoded,fitted. have H:=path_value snap _ _ _ _ (word_route p).
 unfold entry in H. by rewrite H fitted_twice.
Qed.
Lemma unit_value p : decoded FunctionalUnit p s = fitted FunctionalUnit (Store.acc (unit p) s).
Proof.
 unfold decoded,fitted. have H:=path_value snap _ _ _ _ (unit_route p).
 unfold entry in H. by rewrite H fitted_twice.
Qed.
Lemma function_value p : decoded Op p s = fitted Op (Store.acc (function p) s).
Proof.
 unfold decoded,fitted. have H:=path_value snap _ _ _ _ (function_route p).
 unfold entry in H. by rewrite H fitted_twice.
Qed.
End Runtime.
Print Assumptions function_value.
End CSRPortDecoderPaths.
