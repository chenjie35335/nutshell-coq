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
Module CSRPortFrontendTypes.
Import CheckerRows.CheckerRows.
Module T := CSRTypePath.CSRTypePath.
Definition leaves : seq VarOrder.T := [::
 (82663%num); (81429%num); (1343%num)].
Definition ss : seq C.stmt := [::
 lo_module_0_stmt_14945; lo_module_0_stmt_15656; lo_module_0_stmt_15657; lo_module_0_stmt_14948; lo_module_0_stmt_14950; lo_module_0_stmt_14952; lo_module_0_stmt_14954;
 lo_module_0_stmt_14956; lo_module_0_stmt_14958; lo_module_0_stmt_14960; lo_module_0_stmt_14962; lo_module_0_stmt_14964; lo_module_0_stmt_14966; lo_module_0_stmt_14968;
 lo_module_0_stmt_14970; lo_module_0_stmt_14972; lo_module_0_stmt_14974; lo_module_0_stmt_14976; lo_module_0_stmt_14978; lo_module_0_stmt_14980; lo_module_0_stmt_14982;
 lo_module_0_stmt_14984; lo_module_0_stmt_14986; lo_module_0_stmt_14988; lo_module_0_stmt_14990; lo_module_0_stmt_14992; lo_module_0_stmt_14994; lo_module_0_stmt_14996;
 lo_module_0_stmt_14998; lo_module_0_stmt_15000; lo_module_0_stmt_15002; lo_module_0_stmt_15004; lo_module_0_stmt_15006; lo_module_0_stmt_15008; lo_module_0_stmt_15010;
 lo_module_0_stmt_15012; lo_module_0_stmt_15014; lo_module_0_stmt_15016; lo_module_0_stmt_15018; lo_module_0_stmt_15020; lo_module_0_stmt_15022; lo_module_0_stmt_15024;
 lo_module_0_stmt_15026; lo_module_0_stmt_15028; lo_module_0_stmt_15030; lo_module_0_stmt_15032; lo_module_0_stmt_15034; lo_module_0_stmt_15036; lo_module_0_stmt_15038;
 lo_module_0_stmt_15040; lo_module_0_stmt_15042; lo_module_0_stmt_15044; lo_module_0_stmt_15046; lo_module_0_stmt_15048; lo_module_0_stmt_15050; lo_module_0_stmt_15052;
 lo_module_0_stmt_15054; lo_module_0_stmt_15056; lo_module_0_stmt_15058; lo_module_0_stmt_15060; lo_module_0_stmt_15062; lo_module_0_stmt_15064; lo_module_0_stmt_15066;
 lo_module_0_stmt_15068; lo_module_0_stmt_15070; lo_module_0_stmt_15072; lo_module_0_stmt_15074; lo_module_0_stmt_15076; lo_module_0_stmt_15078; lo_module_0_stmt_15080;
 lo_module_0_stmt_15082; lo_module_0_stmt_15084; lo_module_0_stmt_15086; lo_module_0_stmt_15088; lo_module_0_stmt_15090; lo_module_0_stmt_15092; lo_module_0_stmt_15094;
 lo_module_0_stmt_15096; lo_module_0_stmt_15098; lo_module_0_stmt_15100; lo_module_0_stmt_15102; lo_module_0_stmt_15104; lo_module_0_stmt_15106; lo_module_0_stmt_15108;
 lo_module_0_stmt_15110; lo_module_0_stmt_15112; lo_module_0_stmt_15114; lo_module_0_stmt_15116; lo_module_0_stmt_15118; lo_module_0_stmt_15120; lo_module_0_stmt_15122;
 lo_module_0_stmt_15124; lo_module_0_stmt_15126; lo_module_0_stmt_15128; lo_module_0_stmt_15130; lo_module_0_stmt_15132; lo_module_0_stmt_15134; lo_module_0_stmt_15136;
 lo_module_0_stmt_15138; lo_module_0_stmt_15140; lo_module_0_stmt_15142; lo_module_0_stmt_15144; lo_module_0_stmt_15146; lo_module_0_stmt_15148; lo_module_0_stmt_15150;
 lo_module_0_stmt_15152; lo_module_0_stmt_15154; lo_module_0_stmt_15156; lo_module_0_stmt_15158; lo_module_0_stmt_15160; lo_module_0_stmt_15162; lo_module_0_stmt_15164;
 lo_module_0_stmt_15166; lo_module_0_stmt_15168; lo_module_0_stmt_15170; lo_module_0_stmt_15172; lo_module_0_stmt_15174; lo_module_0_stmt_15176; lo_module_0_stmt_15178;
 lo_module_0_stmt_15180; lo_module_0_stmt_15182; lo_module_0_stmt_15184; lo_module_0_stmt_15186; lo_module_0_stmt_15188; lo_module_0_stmt_15190; lo_module_0_stmt_15192;
 lo_module_0_stmt_15194; lo_module_0_stmt_15196; lo_module_0_stmt_15198; lo_module_0_stmt_15200; lo_module_0_stmt_15202; lo_module_0_stmt_15204; lo_module_0_stmt_15206;
 lo_module_0_stmt_15208; lo_module_0_stmt_15210; lo_module_0_stmt_15212; lo_module_0_stmt_15214; lo_module_0_stmt_15216; lo_module_0_stmt_15218; lo_module_0_stmt_15220;
 lo_module_0_stmt_15222; lo_module_0_stmt_15224; lo_module_0_stmt_15226; lo_module_0_stmt_15228; lo_module_0_stmt_15230; lo_module_0_stmt_15232; lo_module_0_stmt_15234;
 lo_module_0_stmt_15236; lo_module_0_stmt_15238; lo_module_0_stmt_15240; lo_module_0_stmt_15242; lo_module_0_stmt_15244; lo_module_0_stmt_15246; lo_module_0_stmt_15248;
 lo_module_0_stmt_15250; lo_module_0_stmt_15252; lo_module_0_stmt_15254; lo_module_0_stmt_15256; lo_module_0_stmt_15258; lo_module_0_stmt_15260; lo_module_0_stmt_15262;
 lo_module_0_stmt_15264; lo_module_0_stmt_15266; lo_module_0_stmt_15268; lo_module_0_stmt_15270; lo_module_0_stmt_15272; lo_module_0_stmt_15274; lo_module_0_stmt_15276;
 lo_module_0_stmt_15278; lo_module_0_stmt_15280; lo_module_0_stmt_15282; lo_module_0_stmt_15284; lo_module_0_stmt_15286; lo_module_0_stmt_15288; lo_module_0_stmt_15290;
 lo_module_0_stmt_15292; lo_module_0_stmt_15294; lo_module_0_stmt_15296; lo_module_0_stmt_15297; lo_module_0_stmt_15298; lo_module_0_stmt_15299; lo_module_0_stmt_15300;
 lo_module_0_stmt_15303; lo_module_0_stmt_15301; lo_module_0_stmt_15302; lo_module_0_stmt_15304; lo_module_0_stmt_15305; lo_module_0_stmt_15306; lo_module_0_stmt_15307;
 lo_module_0_stmt_15308; lo_module_0_stmt_15311; lo_module_0_stmt_15309; lo_module_0_stmt_15310; lo_module_0_stmt_15312; lo_module_0_stmt_15313; lo_module_0_stmt_15314;
 lo_module_0_stmt_15315; lo_module_0_stmt_15316; lo_module_0_stmt_15317; lo_module_0_stmt_15318; lo_module_0_stmt_15419; lo_module_0_stmt_15319; lo_module_0_stmt_15320;
 lo_module_0_stmt_15420; lo_module_0_stmt_15321; lo_module_0_stmt_15322; lo_module_0_stmt_15421; lo_module_0_stmt_15323; lo_module_0_stmt_15324; lo_module_0_stmt_15422;
 lo_module_0_stmt_15325; lo_module_0_stmt_15326; lo_module_0_stmt_15423; lo_module_0_stmt_15327; lo_module_0_stmt_15328; lo_module_0_stmt_15424; lo_module_0_stmt_15329;
 lo_module_0_stmt_15330; lo_module_0_stmt_15425; lo_module_0_stmt_15331; lo_module_0_stmt_15332; lo_module_0_stmt_15426; lo_module_0_stmt_15333; lo_module_0_stmt_15334;
 lo_module_0_stmt_15427; lo_module_0_stmt_15335; lo_module_0_stmt_15336; lo_module_0_stmt_15428; lo_module_0_stmt_15337; lo_module_0_stmt_15338; lo_module_0_stmt_15429;
 lo_module_0_stmt_15339; lo_module_0_stmt_15340; lo_module_0_stmt_15430; lo_module_0_stmt_15341; lo_module_0_stmt_15342; lo_module_0_stmt_15431; lo_module_0_stmt_15343;
 lo_module_0_stmt_15344; lo_module_0_stmt_15432; lo_module_0_stmt_15345; lo_module_0_stmt_15346; lo_module_0_stmt_15433; lo_module_0_stmt_15347; lo_module_0_stmt_15348;
 lo_module_0_stmt_15434; lo_module_0_stmt_15349; lo_module_0_stmt_15350; lo_module_0_stmt_15435; lo_module_0_stmt_15351; lo_module_0_stmt_15352; lo_module_0_stmt_15436;
 lo_module_0_stmt_15353; lo_module_0_stmt_15354; lo_module_0_stmt_15437; lo_module_0_stmt_15355; lo_module_0_stmt_15356; lo_module_0_stmt_15438; lo_module_0_stmt_15357;
 lo_module_0_stmt_15358; lo_module_0_stmt_15439; lo_module_0_stmt_15359; lo_module_0_stmt_15360; lo_module_0_stmt_15440; lo_module_0_stmt_15361; lo_module_0_stmt_15362;
 lo_module_0_stmt_15441; lo_module_0_stmt_15363; lo_module_0_stmt_15364; lo_module_0_stmt_15442; lo_module_0_stmt_15365; lo_module_0_stmt_15366; lo_module_0_stmt_15443;
 lo_module_0_stmt_15367; lo_module_0_stmt_15368; lo_module_0_stmt_15444; lo_module_0_stmt_15369; lo_module_0_stmt_15370; lo_module_0_stmt_15445; lo_module_0_stmt_15371;
 lo_module_0_stmt_15372; lo_module_0_stmt_15446; lo_module_0_stmt_15373; lo_module_0_stmt_15374; lo_module_0_stmt_15447; lo_module_0_stmt_15375; lo_module_0_stmt_15376;
 lo_module_0_stmt_15448; lo_module_0_stmt_15377; lo_module_0_stmt_15378; lo_module_0_stmt_15449; lo_module_0_stmt_15379; lo_module_0_stmt_15380; lo_module_0_stmt_15450;
 lo_module_0_stmt_15381; lo_module_0_stmt_15382; lo_module_0_stmt_15451; lo_module_0_stmt_15383; lo_module_0_stmt_15384; lo_module_0_stmt_15452; lo_module_0_stmt_15385;
 lo_module_0_stmt_15386; lo_module_0_stmt_15453; lo_module_0_stmt_15387; lo_module_0_stmt_15388; lo_module_0_stmt_15454; lo_module_0_stmt_15389; lo_module_0_stmt_15390;
 lo_module_0_stmt_15455; lo_module_0_stmt_15391; lo_module_0_stmt_15392; lo_module_0_stmt_15456; lo_module_0_stmt_15393; lo_module_0_stmt_15394; lo_module_0_stmt_15457;
 lo_module_0_stmt_15395; lo_module_0_stmt_15396; lo_module_0_stmt_15458; lo_module_0_stmt_15397; lo_module_0_stmt_15398; lo_module_0_stmt_15459; lo_module_0_stmt_15399;
 lo_module_0_stmt_15400; lo_module_0_stmt_15460; lo_module_0_stmt_15401; lo_module_0_stmt_15402; lo_module_0_stmt_15461; lo_module_0_stmt_15403; lo_module_0_stmt_15404;
 lo_module_0_stmt_15462; lo_module_0_stmt_15405; lo_module_0_stmt_15406; lo_module_0_stmt_15463; lo_module_0_stmt_15407; lo_module_0_stmt_15408; lo_module_0_stmt_15464;
 lo_module_0_stmt_15409; lo_module_0_stmt_15410; lo_module_0_stmt_15465; lo_module_0_stmt_15411; lo_module_0_stmt_15412; lo_module_0_stmt_15466; lo_module_0_stmt_15413;
 lo_module_0_stmt_15414; lo_module_0_stmt_15467; lo_module_0_stmt_15415; lo_module_0_stmt_15416; lo_module_0_stmt_15468; lo_module_0_stmt_15417; lo_module_0_stmt_15418;
 lo_module_0_stmt_15469; lo_module_0_stmt_15470; lo_module_0_stmt_15471; lo_module_0_stmt_15472; lo_module_0_stmt_15473; lo_module_0_stmt_15474; lo_module_0_stmt_15475;
 lo_module_0_stmt_15476; lo_module_0_stmt_15477; lo_module_0_stmt_15478; lo_module_0_stmt_15479; lo_module_0_stmt_15480; lo_module_0_stmt_15503; lo_module_0_stmt_15481;
 lo_module_0_stmt_15482; lo_module_0_stmt_15504; lo_module_0_stmt_15483; lo_module_0_stmt_15484; lo_module_0_stmt_15505; lo_module_0_stmt_15485; lo_module_0_stmt_15486;
 lo_module_0_stmt_15506; lo_module_0_stmt_15487; lo_module_0_stmt_15488; lo_module_0_stmt_15507; lo_module_0_stmt_15489; lo_module_0_stmt_15490; lo_module_0_stmt_15508;
 lo_module_0_stmt_15491; lo_module_0_stmt_15492; lo_module_0_stmt_15509; lo_module_0_stmt_15493; lo_module_0_stmt_15494; lo_module_0_stmt_15510; lo_module_0_stmt_15495;
 lo_module_0_stmt_15496; lo_module_0_stmt_15511; lo_module_0_stmt_15497; lo_module_0_stmt_15498; lo_module_0_stmt_15512; lo_module_0_stmt_15499; lo_module_0_stmt_15500;
 lo_module_0_stmt_15513; lo_module_0_stmt_15501; lo_module_0_stmt_15502; lo_module_0_stmt_15514; lo_module_0_stmt_15515; lo_module_0_stmt_15516; lo_module_0_stmt_15517;
 lo_module_0_stmt_15518; lo_module_0_stmt_15519; lo_module_0_stmt_15520; lo_module_0_stmt_15521; lo_module_0_stmt_15522; lo_module_0_stmt_15624; lo_module_0_stmt_15523;
 lo_module_0_stmt_15524; lo_module_0_stmt_15625; lo_module_0_stmt_15525; lo_module_0_stmt_15526; lo_module_0_stmt_15626; lo_module_0_stmt_15527; lo_module_0_stmt_15528;
 lo_module_0_stmt_15627; lo_module_0_stmt_15529; lo_module_0_stmt_15530; lo_module_0_stmt_15531; lo_module_0_stmt_15628; lo_module_0_stmt_15532; lo_module_0_stmt_15533;
 lo_module_0_stmt_15534; lo_module_0_stmt_15535; lo_module_0_stmt_15536; lo_module_0_stmt_15629; lo_module_0_stmt_15537; lo_module_0_stmt_15538; lo_module_0_stmt_15539;
 lo_module_0_stmt_15540; lo_module_0_stmt_15541; lo_module_0_stmt_15630; lo_module_0_stmt_15542; lo_module_0_stmt_15543; lo_module_0_stmt_15631; lo_module_0_stmt_15544;
 lo_module_0_stmt_15545; lo_module_0_stmt_15632; lo_module_0_stmt_15546; lo_module_0_stmt_15547; lo_module_0_stmt_15633; lo_module_0_stmt_15548; lo_module_0_stmt_15549;
 lo_module_0_stmt_15550; lo_module_0_stmt_15551; lo_module_0_stmt_15552; lo_module_0_stmt_15553; lo_module_0_stmt_15554; lo_module_0_stmt_15555; lo_module_0_stmt_15556;
 lo_module_0_stmt_15557; lo_module_0_stmt_15634; lo_module_0_stmt_15558; lo_module_0_stmt_15559; lo_module_0_stmt_15560; lo_module_0_stmt_15561; lo_module_0_stmt_15562;
 lo_module_0_stmt_15635; lo_module_0_stmt_15563; lo_module_0_stmt_15564; lo_module_0_stmt_15565; lo_module_0_stmt_15566; lo_module_0_stmt_15567; lo_module_0_stmt_15568;
 lo_module_0_stmt_15569; lo_module_0_stmt_15636; lo_module_0_stmt_15570; lo_module_0_stmt_15571; lo_module_0_stmt_15572; lo_module_0_stmt_15573; lo_module_0_stmt_15574;
 lo_module_0_stmt_15637; lo_module_0_stmt_15575; lo_module_0_stmt_15576; lo_module_0_stmt_15577; lo_module_0_stmt_15638; lo_module_0_stmt_15578; lo_module_0_stmt_15579;
 lo_module_0_stmt_15580; lo_module_0_stmt_15639; lo_module_0_stmt_15581; lo_module_0_stmt_15582; lo_module_0_stmt_15583; lo_module_0_stmt_15640; lo_module_0_stmt_15584;
 lo_module_0_stmt_15585; lo_module_0_stmt_15641; lo_module_0_stmt_15586; lo_module_0_stmt_15587; lo_module_0_stmt_15588; lo_module_0_stmt_15589; lo_module_0_stmt_15590;
 lo_module_0_stmt_15642; lo_module_0_stmt_15591; lo_module_0_stmt_15592; lo_module_0_stmt_15593; lo_module_0_stmt_15594; lo_module_0_stmt_15595; lo_module_0_stmt_15643;
 lo_module_0_stmt_15596; lo_module_0_stmt_15597; lo_module_0_stmt_15644; lo_module_0_stmt_15598; lo_module_0_stmt_15599; lo_module_0_stmt_15645; lo_module_0_stmt_15600;
 lo_module_0_stmt_15601; lo_module_0_stmt_15646; lo_module_0_stmt_15602; lo_module_0_stmt_15603; lo_module_0_stmt_15647; lo_module_0_stmt_15604; lo_module_0_stmt_15605;
 lo_module_0_stmt_15606; lo_module_0_stmt_15607; lo_module_0_stmt_15608; lo_module_0_stmt_15648; lo_module_0_stmt_15609; lo_module_0_stmt_15610; lo_module_0_stmt_15649;
 lo_module_0_stmt_15611; lo_module_0_stmt_15612; lo_module_0_stmt_15650; lo_module_0_stmt_15613; lo_module_0_stmt_15614; lo_module_0_stmt_15651; lo_module_0_stmt_15615;
 lo_module_0_stmt_15616; lo_module_0_stmt_15617; lo_module_0_stmt_15618; lo_module_0_stmt_15619; lo_module_0_stmt_15652; lo_module_0_stmt_15620; lo_module_0_stmt_15621;
 lo_module_0_stmt_15653; lo_module_0_stmt_15622; lo_module_0_stmt_15623; lo_module_0_stmt_15654; lo_module_0_stmt_15655].
Definition positions : seq nat := [::
 14945; 15656; 15657; 14948; 14950; 14952; 14954;
 14956; 14958; 14960; 14962; 14964; 14966; 14968;
 14970; 14972; 14974; 14976; 14978; 14980; 14982;
 14984; 14986; 14988; 14990; 14992; 14994; 14996;
 14998; 15000; 15002; 15004; 15006; 15008; 15010;
 15012; 15014; 15016; 15018; 15020; 15022; 15024;
 15026; 15028; 15030; 15032; 15034; 15036; 15038;
 15040; 15042; 15044; 15046; 15048; 15050; 15052;
 15054; 15056; 15058; 15060; 15062; 15064; 15066;
 15068; 15070; 15072; 15074; 15076; 15078; 15080;
 15082; 15084; 15086; 15088; 15090; 15092; 15094;
 15096; 15098; 15100; 15102; 15104; 15106; 15108;
 15110; 15112; 15114; 15116; 15118; 15120; 15122;
 15124; 15126; 15128; 15130; 15132; 15134; 15136;
 15138; 15140; 15142; 15144; 15146; 15148; 15150;
 15152; 15154; 15156; 15158; 15160; 15162; 15164;
 15166; 15168; 15170; 15172; 15174; 15176; 15178;
 15180; 15182; 15184; 15186; 15188; 15190; 15192;
 15194; 15196; 15198; 15200; 15202; 15204; 15206;
 15208; 15210; 15212; 15214; 15216; 15218; 15220;
 15222; 15224; 15226; 15228; 15230; 15232; 15234;
 15236; 15238; 15240; 15242; 15244; 15246; 15248;
 15250; 15252; 15254; 15256; 15258; 15260; 15262;
 15264; 15266; 15268; 15270; 15272; 15274; 15276;
 15278; 15280; 15282; 15284; 15286; 15288; 15290;
 15292; 15294; 15296; 15297; 15298; 15299; 15300;
 15303; 15301; 15302; 15304; 15305; 15306; 15307;
 15308; 15311; 15309; 15310; 15312; 15313; 15314;
 15315; 15316; 15317; 15318; 15419; 15319; 15320;
 15420; 15321; 15322; 15421; 15323; 15324; 15422;
 15325; 15326; 15423; 15327; 15328; 15424; 15329;
 15330; 15425; 15331; 15332; 15426; 15333; 15334;
 15427; 15335; 15336; 15428; 15337; 15338; 15429;
 15339; 15340; 15430; 15341; 15342; 15431; 15343;
 15344; 15432; 15345; 15346; 15433; 15347; 15348;
 15434; 15349; 15350; 15435; 15351; 15352; 15436;
 15353; 15354; 15437; 15355; 15356; 15438; 15357;
 15358; 15439; 15359; 15360; 15440; 15361; 15362;
 15441; 15363; 15364; 15442; 15365; 15366; 15443;
 15367; 15368; 15444; 15369; 15370; 15445; 15371;
 15372; 15446; 15373; 15374; 15447; 15375; 15376;
 15448; 15377; 15378; 15449; 15379; 15380; 15450;
 15381; 15382; 15451; 15383; 15384; 15452; 15385;
 15386; 15453; 15387; 15388; 15454; 15389; 15390;
 15455; 15391; 15392; 15456; 15393; 15394; 15457;
 15395; 15396; 15458; 15397; 15398; 15459; 15399;
 15400; 15460; 15401; 15402; 15461; 15403; 15404;
 15462; 15405; 15406; 15463; 15407; 15408; 15464;
 15409; 15410; 15465; 15411; 15412; 15466; 15413;
 15414; 15467; 15415; 15416; 15468; 15417; 15418;
 15469; 15470; 15471; 15472; 15473; 15474; 15475;
 15476; 15477; 15478; 15479; 15480; 15503; 15481;
 15482; 15504; 15483; 15484; 15505; 15485; 15486;
 15506; 15487; 15488; 15507; 15489; 15490; 15508;
 15491; 15492; 15509; 15493; 15494; 15510; 15495;
 15496; 15511; 15497; 15498; 15512; 15499; 15500;
 15513; 15501; 15502; 15514; 15515; 15516; 15517;
 15518; 15519; 15520; 15521; 15522; 15624; 15523;
 15524; 15625; 15525; 15526; 15626; 15527; 15528;
 15627; 15529; 15530; 15531; 15628; 15532; 15533;
 15534; 15535; 15536; 15629; 15537; 15538; 15539;
 15540; 15541; 15630; 15542; 15543; 15631; 15544;
 15545; 15632; 15546; 15547; 15633; 15548; 15549;
 15550; 15551; 15552; 15553; 15554; 15555; 15556;
 15557; 15634; 15558; 15559; 15560; 15561; 15562;
 15635; 15563; 15564; 15565; 15566; 15567; 15568;
 15569; 15636; 15570; 15571; 15572; 15573; 15574;
 15637; 15575; 15576; 15577; 15638; 15578; 15579;
 15580; 15639; 15581; 15582; 15583; 15640; 15584;
 15585; 15641; 15586; 15587; 15588; 15589; 15590;
 15642; 15591; 15592; 15593; 15594; 15595; 15643;
 15596; 15597; 15644; 15598; 15599; 15645; 15600;
 15601; 15646; 15602; 15603; 15647; 15604; 15605;
 15606; 15607; 15608; 15648; 15609; 15610; 15649;
 15611; 15612; 15650; 15613; 15614; 15651; 15615;
 15616; 15617; 15618; 15619; 15652; 15620; 15621;
 15653; 15622; 15623; 15654; 15655].
Definition required : seq (VarOrder.T * nat) := [::
 ((82663%num),64); ((82018%num),32); ((81429%num),1); ((81428%num),1); ((81427%num),1); ((1343%num),1); ((82309%num),1);
 ((82308%num),1); ((82307%num),1); ((82306%num),1); ((82302%num),1); ((82301%num),1); ((82300%num),1); ((82299%num),1);
 ((82298%num),1); ((82297%num),1); ((82296%num),1); ((82295%num),1); ((82242%num),1); ((82241%num),1); ((82240%num),1);
 ((82239%num),1); ((82238%num),1); ((82237%num),1); ((82236%num),1); ((82235%num),1); ((82234%num),1); ((82233%num),1);
 ((82232%num),1); ((82231%num),1); ((82230%num),1); ((82229%num),1); ((82228%num),1); ((82227%num),1); ((82226%num),1);
 ((82225%num),1); ((82224%num),1); ((82223%num),1); ((82222%num),1); ((82221%num),1); ((82220%num),1); ((82219%num),1);
 ((82218%num),1); ((82217%num),1); ((82216%num),1); ((82215%num),1); ((82214%num),1); ((82213%num),1); ((82212%num),1);
 ((82211%num),1); ((82210%num),1); ((82209%num),1); ((82208%num),1); ((82207%num),1); ((82206%num),1); ((82205%num),1);
 ((82204%num),1); ((82203%num),1); ((82202%num),1); ((82201%num),1); ((82200%num),1); ((82199%num),1); ((82198%num),1);
 ((82197%num),1); ((82196%num),1); ((82195%num),1); ((82194%num),1); ((82193%num),1); ((82192%num),1); ((82191%num),1);
 ((82190%num),1); ((82189%num),1); ((82188%num),1); ((82187%num),1); ((82186%num),1); ((82185%num),1); ((82184%num),1);
 ((82183%num),1); ((82182%num),1); ((82181%num),1); ((82180%num),1); ((82179%num),1); ((82178%num),1); ((82177%num),1);
 ((82176%num),1); ((82175%num),1); ((82174%num),1); ((82173%num),1); ((82172%num),1); ((82171%num),1); ((82170%num),1);
 ((82169%num),1); ((82168%num),1); ((82167%num),1); ((82166%num),1); ((82165%num),1); ((82164%num),1); ((82163%num),1);
 ((82162%num),1); ((82161%num),1); ((82160%num),1); ((82159%num),1); ((82158%num),1); ((82157%num),1); ((82156%num),1);
 ((82155%num),1); ((82154%num),1); ((82153%num),1); ((82152%num),1); ((82151%num),1); ((82150%num),1); ((82149%num),1);
 ((82148%num),1); ((82147%num),1); ((82146%num),1); ((82145%num),1); ((82144%num),1); ((82143%num),1); ((82142%num),1);
 ((82141%num),1); ((82140%num),1); ((82139%num),1); ((82136%num),1); ((82135%num),1); ((82134%num),1); ((82133%num),1);
 ((82119%num),1); ((82118%num),1); ((82117%num),1); ((82116%num),1); ((82115%num),1); ((82114%num),1); ((82113%num),1);
 ((82112%num),1); ((82111%num),1); ((82110%num),1); ((82109%num),1); ((82108%num),1); ((82107%num),1); ((82106%num),1);
 ((82105%num),1); ((82104%num),1); ((82103%num),1); ((82102%num),1); ((82101%num),1); ((82100%num),1); ((82099%num),1);
 ((82098%num),1); ((82097%num),1); ((82096%num),1); ((82095%num),1); ((82094%num),1); ((82091%num),1); ((82090%num),1);
 ((82016%num),1); ((82015%num),1); ((82014%num),1); ((82013%num),1); ((82012%num),1); ((82011%num),1); ((82010%num),1);
 ((82009%num),1); ((82084%num),1); ((82008%num),1); ((82007%num),1); ((82081%num),1); ((82080%num),1); ((82006%num),1);
 ((82005%num),1); ((82077%num),1); ((82076%num),1); ((82004%num),1); ((82003%num),1); ((82002%num),1); ((82001%num),1);
 ((82000%num),1); ((81999%num),1); ((81998%num),1); ((81997%num),1); ((82065%num),1); ((82064%num),1); ((81996%num),1);
 ((81995%num),1); ((82061%num),1); ((82060%num),1); ((81994%num),1); ((81993%num),1); ((82055%num),1); ((82054%num),1);
 ((81992%num),1); ((81991%num),1); ((82051%num),1); ((82050%num),1); ((81990%num),1); ((81989%num),1); ((82048%num),1);
 ((81988%num),1); ((81987%num),1); ((82046%num),1); ((81986%num),1); ((81985%num),1); ((82044%num),1); ((81984%num),1);
 ((81983%num),1); ((81982%num),1); ((81981%num),1); ((82040%num),1); ((82039%num),1); ((81980%num),1); ((81979%num),1);
 ((82036%num),1); ((82035%num),1); ((81978%num),1); ((81977%num),1); ((81976%num),1); ((81975%num),1); ((81974%num),1);
 ((81973%num),1); ((81972%num),1); ((81971%num),1); ((81970%num),1); ((81969%num),1); ((82028%num),1); ((82027%num),1);
 ((81968%num),1); ((81967%num),1); ((81966%num),1); ((81965%num),1); ((81964%num),1); ((81963%num),1); ((81962%num),1);
 ((81961%num),1); ((82021%num),1); ((82020%num),1); ((81960%num),1); ((81959%num),1); ((81958%num),1); ((81957%num),1);
 ((81956%num),1); ((81955%num),1); ((81954%num),1); ((81953%num),1)].
Lemma locations : CheckerWiring.select positions = ss.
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

Lemma at_position index : index < size ss -> List.In (nth (@Sskip VarOrder.T) ss index) lo_module_0_stmts.
Proof.
 move=> B. apply member. move: B. generalize ss. elim:index=> [|n IH] [|z zs] //=.
 - by left.
 - move=> H. right. exact (IH zs H).
Qed.
Lemma at_width {choices phase states state te} (snap:S.snapshot choices phase states state te) index :
 index < size required ->
 let pair := nth (0%num,0) required index in TE.vtyp pair.1 te = Fuint pair.2.
Proof.
 move=> B. apply (widths snap). exact (mem_nth (0%num,0) B).
Qed.
End CSRPortFrontendTypes.
