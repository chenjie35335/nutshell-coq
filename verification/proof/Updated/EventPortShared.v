From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import UpdatedNutCoreModel LoExpressionFacts ParameterizedRFTransitionCone.
From NutUpdated Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutUpdated Require Import EventPortMuxLogic EventPortMuxCertificate.
Module EventPortShared.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 EventPortMuxLogic.EventPortMuxLogic EventPortMuxCertificate.EventPortMuxCertificate.
(* Nodes are ordered by actual netlist position. Every gate is checked
   against its own AST statement before doing Boolean reasoning. *)
Definition gates:seq gate:=[::
  ((75853%num,0%num),(0%num,0%num));
  ((75852%num,0%num),(75853%num,75853%num));
  ((75851%num,0%num),(0%num,0%num));
  ((75850%num,0%num),(75851%num,75851%num));
  ((72326%num,0%num),(0%num,0%num));
  ((72359%num,64695%num),(72326%num,1%num));
  ((72358%num,64678%num),(72359%num,72326%num));
  ((72355%num,64497%num),(72358%num,72326%num));
  ((72357%num,64308%num),(72355%num,1%num));
  ((72356%num,64291%num),(72357%num,72355%num));
  ((72352%num,64094%num),(72356%num,72355%num));
  ((72354%num,63905%num),(72352%num,1%num));
  ((72353%num,63888%num),(72354%num,72352%num));
  ((72349%num,63691%num),(72353%num,72352%num));
  ((72351%num,63502%num),(72349%num,1%num));
  ((72350%num,63485%num),(72351%num,72349%num));
  ((72346%num,63291%num),(72350%num,72349%num));
  ((72348%num,63102%num),(72346%num,1%num));
  ((72347%num,63085%num),(72348%num,72346%num));
  ((72343%num,62891%num),(72347%num,72346%num));
  ((72345%num,59690%num),(72343%num,1%num));
  ((72344%num,59673%num),(72345%num,72343%num));
  ((72340%num,59479%num),(72344%num,72343%num));
  ((72342%num,59290%num),(72340%num,1%num));
  ((72341%num,59273%num),(72342%num,72340%num));
  ((72337%num,59078%num),(72341%num,72340%num));
  ((72339%num,57524%num),(72337%num,1%num));
  ((72338%num,57507%num),(72339%num,72337%num));
  ((72334%num,57309%num),(72338%num,72337%num));
  ((72336%num,56852%num),(72334%num,1%num));
  ((72335%num,56835%num),(72336%num,72334%num));
  ((72331%num,56615%num),(72335%num,72334%num));
  ((72333%num,53768%num),(72331%num,1%num));
  ((72332%num,53751%num),(72333%num,72331%num));
  ((72328%num,53552%num),(72332%num,72331%num));
  ((72330%num,53095%num),(72328%num,1%num));
  ((72329%num,53078%num),(72330%num,72328%num));
  ((72327%num,52876%num),(72329%num,72328%num));
  ((72325%num,11610%num),(72327%num,72326%num));
  ((72324%num,0%num),(72325%num,72325%num));
  ((70665%num,0%num),(0%num,0%num));
  ((70689%num,62702%num),(70665%num,1%num));
  ((70688%num,62684%num),(70689%num,70665%num));
  ((70685%num,62631%num),(70688%num,70665%num));
  ((70687%num,62443%num),(70685%num,1%num));
  ((70686%num,62425%num),(70687%num,70685%num));
  ((70682%num,62369%num),(70686%num,70685%num));
  ((70684%num,62180%num),(70682%num,1%num));
  ((70683%num,62162%num),(70684%num,70682%num));
  ((70679%num,62106%num),(70683%num,70682%num));
  ((70681%num,58889%num),(70679%num,1%num));
  ((70680%num,58871%num),(70681%num,70679%num));
  ((70676%num,58815%num),(70680%num,70679%num));
  ((70678%num,57119%num),(70676%num,1%num));
  ((70677%num,57101%num),(70678%num,70676%num));
  ((70673%num,57044%num),(70677%num,70676%num));
  ((70675%num,56399%num),(70673%num,1%num));
  ((70674%num,56381%num),(70675%num,70673%num));
  ((70670%num,56287%num),(70674%num,70673%num));
  ((70672%num,53362%num),(70670%num,1%num));
  ((70671%num,53344%num),(70672%num,70670%num));
  ((70667%num,53286%num),(70671%num,70670%num));
  ((70669%num,52685%num),(70667%num,1%num));
  ((70668%num,52667%num),(70669%num,70667%num));
  ((70666%num,52573%num),(70668%num,70667%num));
  ((70664%num,11610%num),(70666%num,70665%num));
  ((70663%num,0%num),(70664%num,70664%num));
  ((70639%num,0%num),(0%num,0%num));
  ((70661%num,64879%num),(1%num,70639%num));
  ((70659%num,64497%num),(70661%num,70639%num));
  ((70660%num,64492%num),(1%num,70659%num));
  ((70657%num,64094%num),(70660%num,70659%num));
  ((70658%num,64089%num),(1%num,70657%num));
  ((70655%num,63691%num),(70658%num,70657%num));
  ((70656%num,63686%num),(1%num,70655%num));
  ((70653%num,63291%num),(70656%num,70655%num));
  ((70654%num,63286%num),(1%num,70653%num));
  ((70651%num,62891%num),(70654%num,70653%num));
  ((70652%num,59874%num),(1%num,70651%num));
  ((70649%num,59479%num),(70652%num,70651%num));
  ((70650%num,59474%num),(1%num,70649%num));
  ((70647%num,59078%num),(70650%num,70649%num));
  ((70648%num,57708%num),(1%num,70647%num));
  ((70645%num,57309%num),(70648%num,70647%num));
  ((70646%num,57036%num),(1%num,70645%num));
  ((70643%num,56615%num),(70646%num,70645%num));
  ((70644%num,53952%num),(1%num,70643%num));
  ((70641%num,53552%num),(70644%num,70643%num));
  ((70642%num,53279%num),(1%num,70641%num));
  ((70640%num,52876%num),(70642%num,70641%num));
  ((70638%num,11610%num),(70640%num,70639%num));
  ((70637%num,0%num),(70638%num,70638%num));
  ((70619%num,0%num),(0%num,0%num));
  ((70635%num,62886%num),(1%num,70619%num));
  ((70633%num,62631%num),(70635%num,70619%num));
  ((70634%num,62627%num),(1%num,70633%num));
  ((70631%num,62369%num),(70634%num,70633%num));
  ((70632%num,62364%num),(1%num,70631%num));
  ((70629%num,62106%num),(70632%num,70631%num));
  ((70630%num,59073%num),(1%num,70629%num));
  ((70627%num,58815%num),(70630%num,70629%num));
  ((70628%num,57303%num),(1%num,70627%num));
  ((70625%num,57044%num),(70628%num,70627%num));
  ((70626%num,56583%num),(1%num,70625%num));
  ((70623%num,56287%num),(70626%num,70625%num));
  ((70624%num,53546%num),(1%num,70623%num));
  ((70621%num,53286%num),(70624%num,70623%num));
  ((70622%num,52869%num),(1%num,70621%num));
  ((70620%num,52573%num),(70622%num,70621%num));
  ((70618%num,11610%num),(70620%num,70619%num));
  ((70617%num,0%num),(70618%num,70618%num));
  ((70611%num,0%num),(0%num,0%num));
  ((70615%num,59896%num),(1%num,70611%num));
  ((70614%num,59895%num),(70611%num,70615%num));
  ((70613%num,59893%num),(70611%num,70614%num));
  ((70612%num,59887%num),(70613%num,70611%num));
  ((70610%num,11610%num),(70612%num,70611%num));
  ((70609%num,0%num),(70610%num,70610%num));
  ((70604%num,0%num),(0%num,0%num));
  ((70607%num,59895%num),(1%num,70604%num));
  ((70606%num,59893%num),(70604%num,70607%num));
  ((70605%num,59887%num),(70606%num,70604%num));
  ((70603%num,11610%num),(70605%num,70604%num));
  ((70602%num,0%num),(70603%num,70603%num));
  ((70598%num,0%num),(0%num,0%num));
  ((70600%num,59893%num),(1%num,70598%num));
  ((70599%num,59887%num),(70600%num,70598%num));
  ((70597%num,11610%num),(70599%num,70598%num));
  ((70596%num,0%num),(70597%num,70597%num));
  ((70260%num,0%num),(0%num,0%num));
  ((70282%num,65265%num),(70260%num,1%num));
  ((70280%num,65191%num),(70282%num,70260%num));
  ((70281%num,65116%num),(70280%num,1%num));
  ((70277%num,65038%num),(70281%num,70280%num));
  ((70279%num,65032%num),(70277%num,1%num));
  ((70278%num,65028%num),(70279%num,70277%num));
  ((70274%num,65014%num),(70278%num,70277%num));
  ((70276%num,65008%num),(70274%num,1%num));
  ((70275%num,65004%num),(70276%num,70274%num));
  ((70271%num,64988%num),(70275%num,70274%num));
  ((70273%num,64982%num),(70271%num,1%num));
  ((70272%num,64978%num),(70273%num,70271%num));
  ((70268%num,64962%num),(70272%num,70271%num));
  ((70270%num,64956%num),(70268%num,1%num));
  ((70269%num,64952%num),(70270%num,70268%num));
  ((70265%num,64936%num),(70269%num,70268%num));
  ((70267%num,64930%num),(70265%num,1%num));
  ((70266%num,64926%num),(70267%num,70265%num));
  ((70262%num,64910%num),(70266%num,70265%num));
  ((70264%num,64904%num),(70262%num,1%num));
  ((70263%num,64900%num),(70264%num,70262%num));
  ((70261%num,64884%num),(70263%num,70262%num));
  ((70259%num,11610%num),(70261%num,70260%num));
  ((70258%num,0%num),(70259%num,70259%num));
  ((65839%num,0%num),(0%num,0%num));
  ((65872%num,45354%num),(1%num,65839%num));
  ((65870%num,45344%num),(65872%num,65839%num));
  ((65871%num,45128%num),(65870%num,1%num));
  ((65866%num,45115%num),(65871%num,65870%num));
  ((65868%num,50277%num),(1%num,65866%num));
  ((65869%num,30706%num),(65868%num,1%num));
  ((65867%num,30666%num),(65869%num,65868%num));
  ((65861%num,30588%num),(65867%num,65866%num));
  ((65863%num,50272%num),(1%num,65861%num));
  ((65865%num,28545%num),(65863%num,1%num));
  ((65864%num,28538%num),(65865%num,65863%num));
  ((65862%num,28500%num),(65864%num,65863%num));
  ((65856%num,28418%num),(65862%num,65861%num));
  ((65858%num,50266%num),(1%num,65856%num));
  ((65860%num,26375%num),(65858%num,1%num));
  ((65859%num,26368%num),(65860%num,65858%num));
  ((65857%num,26329%num),(65859%num,65858%num));
  ((65852%num,26247%num),(65857%num,65856%num));
  ((65854%num,50260%num),(1%num,65852%num));
  ((65855%num,24168%num),(65854%num,1%num));
  ((65853%num,24129%num),(65855%num,65854%num));
  ((65847%num,24051%num),(65853%num,65852%num));
  ((65849%num,50255%num),(1%num,65847%num));
  ((65851%num,22008%num),(65849%num,1%num));
  ((65850%num,22003%num),(65851%num,65849%num));
  ((65848%num,21965%num),(65850%num,65849%num));
  ((65842%num,21887%num),(65848%num,65847%num));
  ((65844%num,50249%num),(1%num,65842%num));
  ((65846%num,19676%num),(65844%num,1%num));
  ((65845%num,19670%num),(65846%num,65844%num));
  ((65843%num,19631%num),(65845%num,65844%num));
  ((65841%num,19553%num),(65843%num,65842%num));
  ((65840%num,50243%num),(1%num,65841%num));
  ((65838%num,11610%num),(65840%num,65839%num));
  ((65837%num,0%num),(65838%num,65838%num));
  ((65835%num,0%num),(0%num,0%num));
  ((65834%num,0%num),(65835%num,65835%num));
  ((65830%num,0%num),(0%num,0%num));
  ((65832%num,65739%num),(65830%num,1%num));
  ((65831%num,65728%num),(65832%num,65830%num));
  ((65829%num,11610%num),(65831%num,65830%num));
  ((65828%num,0%num),(65829%num,65829%num));
  ((65824%num,0%num),(0%num,0%num));
  ((65826%num,59878%num),(1%num,65824%num));
  ((65825%num,53958%num),(1%num,65826%num));
  ((65823%num,11610%num),(65825%num,65824%num));
  ((65822%num,0%num),(65823%num,65823%num));
  ((65727%num,65739%num),(0%num,1%num));
  ((65189%num,65728%num),(65727%num,0%num));
  ((65190%num,65265%num),(65189%num,1%num));
  ((65036%num,65191%num),(65190%num,65189%num));
  ((65037%num,65116%num),(65036%num,1%num));
  ((65012%num,65038%num),(65037%num,65036%num));
  ((65027%num,65032%num),(65012%num,1%num));
  ((65013%num,65028%num),(65027%num,65012%num));
  ((64986%num,65014%num),(65013%num,65012%num));
  ((65003%num,65008%num),(64986%num,1%num));
  ((64987%num,65004%num),(65003%num,64986%num));
  ((64960%num,64988%num),(64987%num,64986%num));
  ((64977%num,64982%num),(64960%num,1%num));
  ((64961%num,64978%num),(64977%num,64960%num));
  ((64934%num,64962%num),(64961%num,64960%num));
  ((64951%num,64956%num),(64934%num,1%num));
  ((64935%num,64952%num),(64951%num,64934%num));
  ((64908%num,64936%num),(64935%num,64934%num));
  ((64925%num,64930%num),(64908%num,1%num));
  ((64909%num,64926%num),(64925%num,64908%num));
  ((64882%num,64910%num),(64909%num,64908%num));
  ((64899%num,64904%num),(64882%num,1%num));
  ((64883%num,64900%num),(64899%num,64882%num));
  ((64580%num,64884%num),(64883%num,64882%num));
  ((64676%num,64879%num),(1%num,64580%num));
  ((64677%num,64695%num),(64676%num,1%num));
  ((64581%num,64678%num),(64677%num,64676%num));
  ((64193%num,64497%num),(64581%num,64580%num));
  ((64289%num,64492%num),(1%num,64193%num));
  ((64290%num,64308%num),(64289%num,1%num));
  ((64194%num,64291%num),(64290%num,64289%num));
  ((63790%num,64094%num),(64194%num,64193%num));
  ((63886%num,64089%num),(1%num,63790%num));
  ((63887%num,63905%num),(63886%num,1%num));
  ((63791%num,63888%num),(63887%num,63886%num));
  ((63390%num,63691%num),(63791%num,63790%num));
  ((63483%num,63686%num),(1%num,63390%num));
  ((63484%num,63502%num),(63483%num,1%num));
  ((63391%num,63485%num),(63484%num,63483%num));
  ((62990%num,63291%num),(63391%num,63390%num));
  ((63083%num,63286%num),(1%num,62990%num));
  ((63084%num,63102%num),(63083%num,1%num));
  ((62991%num,63085%num),(63084%num,63083%num));
  ((62661%num,62891%num),(62991%num,62990%num));
  ((62682%num,62886%num),(1%num,62661%num));
  ((62683%num,62702%num),(62682%num,1%num));
  ((62662%num,62684%num),(62683%num,62682%num));
  ((62402%num,62631%num),(62662%num,62661%num));
  ((62423%num,62627%num),(1%num,62402%num));
  ((62424%num,62443%num),(62423%num,1%num));
  ((62403%num,62425%num),(62424%num,62423%num));
  ((62139%num,62369%num),(62403%num,62402%num));
  ((62160%num,62364%num),(1%num,62139%num));
  ((62161%num,62180%num),(62160%num,1%num));
  ((62140%num,62162%num),(62161%num,62160%num));
  ((59885%num,62106%num),(62140%num,62139%num));
  ((59894%num,59896%num),(1%num,59885%num));
  ((59892%num,59895%num),(1%num,59894%num));
  ((59886%num,59893%num),(1%num,59892%num));
  ((59877%num,59887%num),(59886%num,59885%num));
  ((59578%num,59878%num),(1%num,59877%num));
  ((59671%num,59874%num),(1%num,59578%num));
  ((59672%num,59690%num),(59671%num,1%num));
  ((59579%num,59673%num),(59672%num,59671%num));
  ((59177%num,59479%num),(59579%num,59578%num));
  ((59271%num,59474%num),(1%num,59177%num));
  ((59272%num,59290%num),(59271%num,1%num));
  ((59178%num,59273%num),(59272%num,59271%num));
  ((58848%num,59078%num),(59178%num,59177%num));
  ((58869%num,59073%num),(1%num,58848%num));
  ((58870%num,58889%num),(58869%num,1%num));
  ((58849%num,58871%num),(58870%num,58869%num));
  ((57408%num,58815%num),(58849%num,58848%num));
  ((57505%num,57708%num),(1%num,57408%num));
  ((57506%num,57524%num),(57505%num,1%num));
  ((57409%num,57507%num),(57506%num,57505%num));
  ((57077%num,57309%num),(57409%num,57408%num));
  ((57099%num,57303%num),(1%num,57077%num));
  ((57100%num,57119%num),(57099%num,1%num));
  ((57078%num,57101%num),(57100%num,57099%num));
  ((56714%num,57044%num),(57078%num,57077%num));
  ((56833%num,57036%num),(1%num,56714%num));
  ((56834%num,56852%num),(56833%num,1%num));
  ((56715%num,56835%num),(56834%num,56833%num));
  ((56320%num,56615%num),(56715%num,56714%num));
  ((56379%num,56583%num),(1%num,56320%num));
  ((56380%num,56399%num),(56379%num,1%num));
  ((56321%num,56381%num),(56380%num,56379%num));
  ((53957%num,56287%num),(56321%num,56320%num));
  ((53651%num,53958%num),(1%num,53957%num));
  ((53749%num,53952%num),(1%num,53651%num));
  ((53750%num,53768%num),(53749%num,1%num));
  ((53652%num,53751%num),(53750%num,53749%num));
  ((53319%num,53552%num),(53652%num,53651%num));
  ((53342%num,53546%num),(1%num,53319%num));
  ((53343%num,53362%num),(53342%num,1%num));
  ((53320%num,53344%num),(53343%num,53342%num));
  ((52975%num,53286%num),(53320%num,53319%num));
  ((53076%num,53279%num),(1%num,52975%num));
  ((53077%num,53095%num),(53076%num,1%num));
  ((52976%num,53078%num),(53077%num,53076%num));
  ((52606%num,52876%num),(52976%num,52975%num));
  ((52665%num,52869%num),(1%num,52606%num));
  ((52666%num,52685%num),(52665%num,1%num));
  ((52607%num,52667%num),(52666%num,52665%num));
  ((50280%num,52573%num),(52607%num,52606%num));
  ((50281%num,45354%num),(1%num,50280%num));
  ((50278%num,45344%num),(50281%num,50280%num));
  ((50279%num,45128%num),(50278%num,1%num));
  ((50273%num,45115%num),(50279%num,50278%num));
  ((50275%num,50277%num),(1%num,50273%num));
  ((50276%num,30706%num),(50275%num,1%num));
  ((50274%num,30666%num),(50276%num,50275%num));
  ((50267%num,30588%num),(50274%num,50273%num));
  ((50269%num,50272%num),(1%num,50267%num));
  ((50271%num,28545%num),(50269%num,1%num));
  ((50270%num,28538%num),(50271%num,50269%num));
  ((50268%num,28500%num),(50270%num,50269%num));
  ((50261%num,28418%num),(50268%num,50267%num));
  ((50263%num,50266%num),(1%num,50261%num));
  ((50265%num,26375%num),(50263%num,1%num));
  ((50264%num,26368%num),(50265%num,50263%num));
  ((50262%num,26329%num),(50264%num,50263%num));
  ((50256%num,26247%num),(50262%num,50261%num));
  ((50258%num,50260%num),(1%num,50256%num));
  ((50259%num,24168%num),(50258%num,1%num));
  ((50257%num,24129%num),(50259%num,50258%num));
  ((50250%num,24051%num),(50257%num,50256%num));
  ((50252%num,50255%num),(1%num,50250%num));
  ((50254%num,22008%num),(50252%num,1%num));
  ((50253%num,22003%num),(50254%num,50252%num));
  ((50251%num,21965%num),(50253%num,50252%num));
  ((50244%num,21887%num),(50251%num,50250%num));
  ((50246%num,50249%num),(1%num,50244%num));
  ((50248%num,19676%num),(50246%num,1%num));
  ((50247%num,19670%num),(50248%num,50246%num));
  ((50245%num,19631%num),(50247%num,50246%num));
  ((50242%num,19553%num),(50245%num,50244%num));
  ((50241%num,50243%num),(1%num,50242%num));
  ((50240%num,11610%num),(50241%num,0%num));
  ((19315%num,0%num),(50240%num,50240%num))].
Definition positions:seq nat:=[::26138;26139;26141;26142;30327;30328;30329;30330;30331;30332;30333;30334;30335;30336;30337;30338;30339;30340;30341;30342;30343;30344;30345;30346;30347;30348;30349;30350;30351;30352;30353;30354;30355;30356;30357;30358;30359;30360;30361;30362;32228;32229;32230;32231;32232;32233;32234;32235;32236;32237;32238;32239;32240;32241;32242;32243;32244;32245;32246;32247;32248;32249;32250;32251;32252;32253;32254;32267;32268;32269;32270;32271;32272;32273;32274;32275;32276;32277;32278;32279;32280;32281;32282;32283;32284;32285;32286;32287;32288;32289;32290;32291;32301;32302;32303;32304;32305;32306;32307;32308;32309;32310;32311;32312;32313;32314;32315;32316;32317;32318;32319;32322;32325;32326;32327;32328;32329;32330;32332;32333;32334;32335;32336;32337;32339;32340;32341;32342;32343;32651;32652;32653;32654;32655;32656;32657;32658;32659;32660;32661;32662;32663;32664;32665;32666;32667;32668;32669;32670;32671;32672;32673;32674;32675;37089;37090;37091;37092;37093;37094;37095;37096;37097;37098;37099;37100;37101;37102;37103;37104;37105;37106;37107;37108;37109;37110;37111;37112;37113;37114;37115;37116;37117;37118;37119;37120;37121;37122;37123;37124;37126;37127;37129;37130;37131;37132;37133;37135;37136;37137;37138;37139;37274;37285;37883;37922;38031;38075;38081;38085;38097;38103;38107;38117;38123;38127;38137;38143;38147;38157;38163;38167;38177;38183;38187;38197;38200;38510;38526;38653;38710;39007;39023;39149;39203;39500;39516;39642;39696;39993;40009;40132;40186;40483;40499;40622;40676;40973;40989;41008;41033;41330;41346;41365;41386;41683;41699;41718;43885;43886;43887;43890;43895;43898;44195;44211;44334;44388;44685;44701;44825;44879;45176;45192;45211;46308;46605;46621;46749;46804;47101;47117;47137;47163;47460;47476;47628;47719;48016;48032;48085;50355;50361;50658;50674;50800;50855;51152;51168;51188;51211;51508;51524;51651;51708;52005;52021;52074;54356;54357;54358;54359;54360;54361;54362;54363;54364;54365;54366;54367;54368;54369;54370;54371;54372;54373;54374;54375;54376;54377;54378;54379;54380;54381;54382;54383;54384;54385;54386;54387;54388;54389;54390].
Definition root:row:=(19315%num,[::65822%num;65828%num;65834%num;65837%num;70258%num;70596%num;70602%num;70609%num;70617%num;70637%num;70663%num;72324%num;75850%num;75852%num]).
(* Each row relates the exception decision to an OR of priority flags.
   Split on one common selector, referencing only previously checked rows. *)
Definition steps:seq (id*row):=[::
  (65739%num,(65727%num,[::0%num;65832%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (65728%num,(65189%num,[::0%num;65831%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (65265%num,(65190%num,[::0%num;65831%num;0%num;0%num;70282%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (65191%num,(65036%num,[::0%num;65831%num;0%num;0%num;70280%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (65116%num,(65037%num,[::0%num;65831%num;0%num;0%num;70281%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (65038%num,(65012%num,[::0%num;65831%num;0%num;0%num;70277%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (65032%num,(65027%num,[::0%num;65831%num;0%num;0%num;70279%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (65028%num,(65013%num,[::0%num;65831%num;0%num;0%num;70278%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (65014%num,(64986%num,[::0%num;65831%num;0%num;0%num;70274%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (65008%num,(65003%num,[::0%num;65831%num;0%num;0%num;70276%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (65004%num,(64987%num,[::0%num;65831%num;0%num;0%num;70275%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (64988%num,(64960%num,[::0%num;65831%num;0%num;0%num;70271%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (64982%num,(64977%num,[::0%num;65831%num;0%num;0%num;70273%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (64978%num,(64961%num,[::0%num;65831%num;0%num;0%num;70272%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (64962%num,(64934%num,[::0%num;65831%num;0%num;0%num;70268%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (64956%num,(64951%num,[::0%num;65831%num;0%num;0%num;70270%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (64952%num,(64935%num,[::0%num;65831%num;0%num;0%num;70269%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (64936%num,(64908%num,[::0%num;65831%num;0%num;0%num;70265%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (64930%num,(64925%num,[::0%num;65831%num;0%num;0%num;70267%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (64926%num,(64909%num,[::0%num;65831%num;0%num;0%num;70266%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (64910%num,(64882%num,[::0%num;65831%num;0%num;0%num;70262%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (64904%num,(64899%num,[::0%num;65831%num;0%num;0%num;70264%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (64900%num,(64883%num,[::0%num;65831%num;0%num;0%num;70263%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (64884%num,(64580%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num;0%num]));
  (64879%num,(64676%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70661%num;0%num;0%num;0%num;0%num]));
  (64695%num,(64677%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70661%num;0%num;72359%num;0%num;0%num]));
  (64678%num,(64581%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70661%num;0%num;72358%num;0%num;0%num]));
  (64497%num,(64193%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70659%num;0%num;72355%num;0%num;0%num]));
  (64492%num,(64289%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70660%num;0%num;72355%num;0%num;0%num]));
  (64308%num,(64290%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70660%num;0%num;72357%num;0%num;0%num]));
  (64291%num,(64194%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70660%num;0%num;72356%num;0%num;0%num]));
  (64094%num,(63790%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70657%num;0%num;72352%num;0%num;0%num]));
  (64089%num,(63886%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70658%num;0%num;72352%num;0%num;0%num]));
  (63905%num,(63887%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70658%num;0%num;72354%num;0%num;0%num]));
  (63888%num,(63791%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70658%num;0%num;72353%num;0%num;0%num]));
  (63691%num,(63390%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70655%num;0%num;72349%num;0%num;0%num]));
  (63686%num,(63483%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70656%num;0%num;72349%num;0%num;0%num]));
  (63502%num,(63484%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70656%num;0%num;72351%num;0%num;0%num]));
  (63485%num,(63391%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70656%num;0%num;72350%num;0%num;0%num]));
  (63291%num,(62990%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70653%num;0%num;72346%num;0%num;0%num]));
  (63286%num,(63083%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70654%num;0%num;72346%num;0%num;0%num]));
  (63102%num,(63084%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70654%num;0%num;72348%num;0%num;0%num]));
  (63085%num,(62991%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70654%num;0%num;72347%num;0%num;0%num]));
  (62891%num,(62661%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;0%num;70651%num;0%num;72343%num;0%num;0%num]));
  (62886%num,(62682%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;70635%num;70651%num;0%num;72343%num;0%num;0%num]));
  (62702%num,(62683%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;70635%num;70651%num;70689%num;72343%num;0%num;0%num]));
  (62684%num,(62662%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;70635%num;70651%num;70688%num;72343%num;0%num;0%num]));
  (62631%num,(62402%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;70633%num;70651%num;70685%num;72343%num;0%num;0%num]));
  (62627%num,(62423%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;70634%num;70651%num;70685%num;72343%num;0%num;0%num]));
  (62443%num,(62424%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;70634%num;70651%num;70687%num;72343%num;0%num;0%num]));
  (62425%num,(62403%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;70634%num;70651%num;70686%num;72343%num;0%num;0%num]));
  (62369%num,(62139%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;70631%num;70651%num;70682%num;72343%num;0%num;0%num]));
  (62364%num,(62160%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;70632%num;70651%num;70682%num;72343%num;0%num;0%num]));
  (62180%num,(62161%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;70632%num;70651%num;70684%num;72343%num;0%num;0%num]));
  (62162%num,(62140%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;70632%num;70651%num;70683%num;72343%num;0%num;0%num]));
  (62106%num,(59885%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;0%num;70629%num;70651%num;70679%num;72343%num;0%num;0%num]));
  (59896%num,(59894%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;0%num;70615%num;70629%num;70651%num;70679%num;72343%num;0%num;0%num]));
  (59895%num,(59892%num,[::0%num;65831%num;0%num;0%num;70261%num;0%num;70607%num;70614%num;70629%num;70651%num;70679%num;72343%num;0%num;0%num]));
  (59893%num,(59886%num,[::0%num;65831%num;0%num;0%num;70261%num;70600%num;70606%num;70613%num;70629%num;70651%num;70679%num;72343%num;0%num;0%num]));
  (59887%num,(59877%num,[::0%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70629%num;70651%num;70679%num;72343%num;0%num;0%num]));
  (59878%num,(59578%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70629%num;70651%num;70679%num;72343%num;0%num;0%num]));
  (59874%num,(59671%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70629%num;70652%num;70679%num;72343%num;0%num;0%num]));
  (59690%num,(59672%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70629%num;70652%num;70679%num;72345%num;0%num;0%num]));
  (59673%num,(59579%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70629%num;70652%num;70679%num;72344%num;0%num;0%num]));
  (59479%num,(59177%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70629%num;70649%num;70679%num;72340%num;0%num;0%num]));
  (59474%num,(59271%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70629%num;70650%num;70679%num;72340%num;0%num;0%num]));
  (59290%num,(59272%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70629%num;70650%num;70679%num;72342%num;0%num;0%num]));
  (59273%num,(59178%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70629%num;70650%num;70679%num;72341%num;0%num;0%num]));
  (59078%num,(58848%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70629%num;70647%num;70679%num;72337%num;0%num;0%num]));
  (59073%num,(58869%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70630%num;70647%num;70679%num;72337%num;0%num;0%num]));
  (58889%num,(58870%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70630%num;70647%num;70681%num;72337%num;0%num;0%num]));
  (58871%num,(58849%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70630%num;70647%num;70680%num;72337%num;0%num;0%num]));
  (58815%num,(57408%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70627%num;70647%num;70676%num;72337%num;0%num;0%num]));
  (57708%num,(57505%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70627%num;70648%num;70676%num;72337%num;0%num;0%num]));
  (57524%num,(57506%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70627%num;70648%num;70676%num;72339%num;0%num;0%num]));
  (57507%num,(57409%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70627%num;70648%num;70676%num;72338%num;0%num;0%num]));
  (57309%num,(57077%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70627%num;70645%num;70676%num;72334%num;0%num;0%num]));
  (57303%num,(57099%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70628%num;70645%num;70676%num;72334%num;0%num;0%num]));
  (57119%num,(57100%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70628%num;70645%num;70678%num;72334%num;0%num;0%num]));
  (57101%num,(57078%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70628%num;70645%num;70677%num;72334%num;0%num;0%num]));
  (57044%num,(56714%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70625%num;70645%num;70673%num;72334%num;0%num;0%num]));
  (57036%num,(56833%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70625%num;70646%num;70673%num;72334%num;0%num;0%num]));
  (56852%num,(56834%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70625%num;70646%num;70673%num;72336%num;0%num;0%num]));
  (56835%num,(56715%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70625%num;70646%num;70673%num;72335%num;0%num;0%num]));
  (56615%num,(56320%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70625%num;70643%num;70673%num;72331%num;0%num;0%num]));
  (56583%num,(56379%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70626%num;70643%num;70673%num;72331%num;0%num;0%num]));
  (56399%num,(56380%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70626%num;70643%num;70675%num;72331%num;0%num;0%num]));
  (56381%num,(56321%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70626%num;70643%num;70674%num;72331%num;0%num;0%num]));
  (56287%num,(53957%num,[::65826%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70623%num;70643%num;70670%num;72331%num;0%num;0%num]));
  (53958%num,(53651%num,[::65825%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70623%num;70643%num;70670%num;72331%num;0%num;0%num]));
  (53952%num,(53749%num,[::65825%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70623%num;70644%num;70670%num;72331%num;0%num;0%num]));
  (53768%num,(53750%num,[::65825%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70623%num;70644%num;70670%num;72333%num;0%num;0%num]));
  (53751%num,(53652%num,[::65825%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70623%num;70644%num;70670%num;72332%num;0%num;0%num]));
  (53552%num,(53319%num,[::65825%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70623%num;70641%num;70670%num;72328%num;0%num;0%num]));
  (53546%num,(53342%num,[::65825%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70624%num;70641%num;70670%num;72328%num;0%num;0%num]));
  (53362%num,(53343%num,[::65825%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70624%num;70641%num;70672%num;72328%num;0%num;0%num]));
  (53344%num,(53320%num,[::65825%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70624%num;70641%num;70671%num;72328%num;0%num;0%num]));
  (53286%num,(52975%num,[::65825%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70621%num;70641%num;70667%num;72328%num;0%num;0%num]));
  (53279%num,(53076%num,[::65825%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70621%num;70642%num;70667%num;72328%num;0%num;0%num]));
  (53095%num,(53077%num,[::65825%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70621%num;70642%num;70667%num;72330%num;0%num;0%num]));
  (53078%num,(52976%num,[::65825%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70621%num;70642%num;70667%num;72329%num;0%num;0%num]));
  (52876%num,(52606%num,[::65825%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70621%num;70640%num;70667%num;72327%num;0%num;0%num]));
  (52869%num,(52665%num,[::65825%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70622%num;70640%num;70667%num;72327%num;0%num;0%num]));
  (52685%num,(52666%num,[::65825%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70622%num;70640%num;70669%num;72327%num;0%num;0%num]));
  (52667%num,(52607%num,[::65825%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70622%num;70640%num;70668%num;72327%num;0%num;0%num]));
  (52573%num,(50280%num,[::65825%num;65831%num;0%num;0%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (45354%num,(50281%num,[::65825%num;65831%num;0%num;65872%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (45344%num,(50278%num,[::65825%num;65831%num;0%num;65870%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (45128%num,(50279%num,[::65825%num;65831%num;0%num;65871%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (45115%num,(50273%num,[::65825%num;65831%num;0%num;65866%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (50277%num,(50275%num,[::65825%num;65831%num;0%num;65868%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (30706%num,(50276%num,[::65825%num;65831%num;0%num;65869%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (30666%num,(50274%num,[::65825%num;65831%num;0%num;65867%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (30588%num,(50267%num,[::65825%num;65831%num;0%num;65861%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (50272%num,(50269%num,[::65825%num;65831%num;0%num;65863%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (28545%num,(50271%num,[::65825%num;65831%num;0%num;65865%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (28538%num,(50270%num,[::65825%num;65831%num;0%num;65864%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (28500%num,(50268%num,[::65825%num;65831%num;0%num;65862%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (28418%num,(50261%num,[::65825%num;65831%num;0%num;65856%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (50266%num,(50263%num,[::65825%num;65831%num;0%num;65858%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (26375%num,(50265%num,[::65825%num;65831%num;0%num;65860%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (26368%num,(50264%num,[::65825%num;65831%num;0%num;65859%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (26329%num,(50262%num,[::65825%num;65831%num;0%num;65857%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (26247%num,(50256%num,[::65825%num;65831%num;0%num;65852%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (50260%num,(50258%num,[::65825%num;65831%num;0%num;65854%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (24168%num,(50259%num,[::65825%num;65831%num;0%num;65855%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (24129%num,(50257%num,[::65825%num;65831%num;0%num;65853%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (24051%num,(50250%num,[::65825%num;65831%num;0%num;65847%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (50255%num,(50252%num,[::65825%num;65831%num;0%num;65849%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (22008%num,(50254%num,[::65825%num;65831%num;0%num;65851%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (22003%num,(50253%num,[::65825%num;65831%num;0%num;65850%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (21965%num,(50251%num,[::65825%num;65831%num;0%num;65848%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (21887%num,(50244%num,[::65825%num;65831%num;0%num;65842%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (50249%num,(50246%num,[::65825%num;65831%num;0%num;65844%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (19676%num,(50248%num,[::65825%num;65831%num;0%num;65846%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (19670%num,(50247%num,[::65825%num;65831%num;0%num;65845%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (19631%num,(50245%num,[::65825%num;65831%num;0%num;65843%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (19553%num,(50242%num,[::65825%num;65831%num;0%num;65841%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (50243%num,(50241%num,[::65825%num;65831%num;0%num;65840%num;70261%num;70599%num;70605%num;70612%num;70620%num;70640%num;70666%num;72327%num;0%num;0%num]));
  (11610%num,(50240%num,[::65823%num;65829%num;0%num;65838%num;70259%num;70597%num;70603%num;70610%num;70618%num;70638%num;70664%num;72325%num;0%num;0%num]))].
Lemma ready_gates:ready [::0%num;1%num] gates.
Proof. vm_compute;reflexivity. Qed.
Lemma certificate:verified gates [::] steps.
Proof. vm_compute;reflexivity. Qed.
Lemma start:shrink gates 0%num true root \in map snd steps.
Proof. vm_compute;reflexivity. Qed.
Lemma locations:select positions=map statement gates.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute;reflexivity. Qed.
Lemma zero65834:link gates 0%num true 65834%num=0%num.
Proof. vm_compute;reflexivity. Qed.
Lemma zero75850:link gates 0%num true 75850%num=0%num.
Proof. vm_compute;reflexivity. Qed.
Lemma zero75852:link gates 0%num true 75852%num=0%num.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table TE.vtyp gates steps.
Lemma member g : List.In g gates -> List.In (statement g) lo_module_0_stmts.
Proof.
 move=> M. have H:List.In (statement g) (map statement gates):=List.in_map statement gates g M. rewrite -locations in H.
 apply (selected_nth_member (@Sskip VarOrder.T) _ positions);last exact H.
 move=> i Y. exact (N.all_list_member _ _ _ _ bounds Y).
Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma actual : forall g,List.In g gates -> holds s g.
Proof.
 apply (sound choices phase te s _ ready_gates).
 move=> g M. exact (S.nodes snap _ _ (member g M)).
Qed.
Theorem shared : agrees s root.
Proof. exact (conclusion s gates actual steps root certificate start). Qed.
Theorem access_clear :
 is_zero (Store.acc 65834%num s)=true /\ is_zero (Store.acc 75850%num s)=true /\ is_zero (Store.acc 75852%num s)=true.
Proof.
 have E65834:=linked s gates actual 0%num true 65834%num Logic.eq_refl.
 rewrite zero65834 in E65834. change (false= ~~is_zero (Store.acc 65834%num s)) in E65834.
 have E75850:=linked s gates actual 0%num true 75850%num Logic.eq_refl.
 rewrite zero75850 in E75850. change (false= ~~is_zero (Store.acc 75850%num s)) in E75850.
 have E75852:=linked s gates actual 0%num true 75852%num Logic.eq_refl.
 rewrite zero75852 in E75852. change (false= ~~is_zero (Store.acc 75852%num s)) in E75852.
 split;first by case X:(is_zero (Store.acc 65834%num s));rewrite X in E65834.
 split;first by case X:(is_zero (Store.acc 75850%num s));rewrite X in E75850.
 by case X:(is_zero (Store.acc 75852%num s));rewrite X in E75852.
Qed.
End Runtime.
Print Assumptions shared.
Print Assumptions access_clear.
End EventPortShared.
