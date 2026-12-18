From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.
From NutProof Require ImmediatePayloadNodeSemantics.
From NutFixed Require Import RFPortJointBits RFPortJointDestBits.
From NutFixed Require Import RFPortJointDestTrace.
Module RFJointDestFull.
Import CSRRead RFJointBits RFJointDestBits RFJointDestTrace.
Definition first:= [::
 Arm 73776%num 19546%num 73778%num (Cut 19 15 65724%num [::(19,19145%num)]);
 Arm 73777%num 19553%num 73780%num (Cut 19 15 65723%num [::(19,19145%num)]);
 Arm 73779%num 21887%num 73782%num (Cut 19 15 65722%num [::(19,19145%num)]);
 Arm 73781%num 24051%num 73784%num (Cut 19 15 65721%num [::(19,19145%num)]);
 Arm 73783%num 26247%num 73786%num (Cut 19 15 65720%num [::(19,19145%num)]);
 Arm 73785%num 28418%num 73788%num (Cut 19 15 65719%num [::(19,19145%num)]);
 Arm 73787%num 30588%num 73790%num (Cut 19 15 65718%num [::(19,19145%num)]);
 Arm 73789%num 45101%num 73792%num (Cut 19 15 65717%num [::(19,19145%num)]);
 Arm 73791%num 45108%num 73794%num (Cut 19 15 65716%num [::(19,19145%num)]);
 Arm 73793%num 45115%num 73796%num (Cut 19 15 65715%num [::(19,19145%num)]);
 Arm 73795%num 45344%num 73798%num (Cut 19 15 65714%num [::(19,19145%num)]);
 Arm 73797%num 50429%num 73800%num (Cut 19 15 65713%num [::(19,70606%num);(24,19145%num)]);
 Arm 73799%num 50556%num 73802%num (Cut 19 15 65712%num [::(19,70605%num);(24,19145%num)]);
 Arm 73801%num 50690%num 73804%num (Cut 19 15 65711%num [::(19,70604%num);(24,19145%num)]);
 Arm 73803%num 50816%num 73806%num (Cut 19 15 65710%num [::(19,70603%num);(24,19145%num)]);
 Arm 73805%num 50951%num 73808%num (Cut 19 15 65709%num [::(19,70602%num);(24,19145%num)]);
 Arm 73807%num 51075%num 73810%num (Cut 19 15 65708%num [::(19,70601%num);(24,19145%num)]);
 Arm 73809%num 51196%num 73812%num (Cut 19 15 65707%num [::(19,70600%num);(24,19145%num)]);
 Arm 73811%num 51328%num 73814%num (Cut 19 15 65706%num [::(19,70599%num);(24,19145%num)]);
 Arm 73813%num 51449%num 73816%num (Cut 19 15 65705%num [::(19,70598%num);(24,19145%num)]);
 Arm 73815%num 51581%num 73818%num (Cut 19 15 65704%num [::(19,70597%num);(24,19145%num)]);
 Arm 73817%num 51699%num 73820%num (Cut 19 15 65703%num [::(19,70596%num);(24,19145%num)]);
 Arm 73819%num 51822%num 73822%num (Cut 19 15 65702%num [::(19,70595%num);(24,19145%num)]);
 Arm 73821%num 51943%num 73824%num (Cut 19 15 65701%num [::(19,70594%num);(24,19145%num)]);
 Arm 73823%num 52447%num 73826%num (Cut 11 7 52568%num [::(11,52569%num);(12,52570%num);(15,19145%num)]);
 Arm 73825%num 53552%num 73828%num (Cut 11 7 53954%num [::(11,53955%num);(12,53956%num);(15,19145%num)]);
 Arm 73827%num 53958%num 73830%num (Cut 11 7 70593%num [::(11,53964%num);(15,19145%num)]);
 Arm 73829%num 53967%num 73832%num (Cut 11 7 53975%num [::(11,53976%num);(12,53977%num);(15,19145%num)]);
 Arm 73831%num 54719%num 73834%num (Cut 11 7 70592%num [::(11,54832%num);(15,19145%num)]);
 Arm 73833%num 54835%num 73836%num (Cut 11 7 70591%num [::(11,54944%num);(15,19145%num)]);
 Arm 73835%num 55407%num 73838%num (Cut 11 7 55521%num [::(11,55522%num);(12,55523%num);(15,19145%num)]);
 Arm 73837%num 55658%num 73840%num (Cut 11 7 55692%num [::(11,55693%num);(12,55694%num);(15,19145%num)]);
 Arm 73839%num 55697%num 73842%num (Cut 11 7 55857%num [::(11,55858%num);(12,55859%num);(15,19145%num)]);
 Arm 73841%num 55862%num 73844%num (Cut 11 7 55987%num [::(11,55988%num);(12,55989%num);(15,19145%num)]);
 Arm 73843%num 55992%num 73846%num (Cut 11 7 56101%num [::(11,56102%num);(12,56103%num);(15,19145%num)]);
 Arm 73845%num 56219%num 73848%num (Cut 11 7 70590%num [::(11,56238%num);(15,19145%num)]);
 Arm 73847%num 56241%num 73850%num (Cut 11 7 70589%num [::(11,56251%num);(15,19145%num)]);
 Arm 73849%num 57309%num 73852%num (Cut 11 7 57710%num [::(11,57711%num);(12,57712%num);(15,19145%num)]);
 Arm 73851%num 57715%num 73854%num (Cut 19 15 65700%num [::(19,70588%num);(24,19145%num)]);
 Arm 73853%num 57840%num 73856%num (Cut 19 15 65699%num [::(19,70587%num);(24,19145%num)]);
 Arm 73855%num 57964%num 73858%num (Cut 19 15 65698%num [::(19,70586%num);(24,19145%num)]);
 Arm 73857%num 58088%num 73860%num (Cut 19 15 65697%num [::(19,70585%num);(24,19145%num)]);
 Arm 73859%num 58213%num 73862%num (Cut 19 15 65696%num [::(19,70584%num);(24,19145%num)]);
 Arm 73861%num 58338%num 73864%num (Cut 19 15 65695%num [::(19,19145%num)]);
 Arm 73863%num 58458%num 73866%num (Cut 19 15 65694%num [::(19,19145%num)]);
 Arm 73865%num 58577%num 73868%num (Cut 19 15 65693%num [::(19,19145%num)]);
 Arm 73867%num 58696%num 73870%num (Cut 19 15 65692%num [::(19,19145%num)]);
 Arm 73869%num 58815%num 73872%num (Cut 19 15 73969%num [::(19,70583%num);(24,19145%num)]);
 Arm 73871%num 59078%num 73874%num (Cut 19 15 65691%num [::(19,19145%num)]);
 Arm 73873%num 59479%num 73876%num (Cut 19 15 65690%num [::(19,19145%num)]);
 Arm 73875%num 59878%num 73878%num (Cut 19 15 65689%num [::(19,19145%num)]);
 Arm 73877%num 59887%num 73880%num (Cut 19 15 65688%num [::(19,19145%num)]);
 Arm 73879%num 59901%num 73882%num (Cut 19 15 65687%num [::(19,19145%num)]);
 Arm 73881%num 59908%num 73884%num (Cut 19 15 65686%num [::(19,70582%num);(24,19145%num)]);
 Arm 73883%num 60025%num 73886%num (Cut 19 15 65685%num [::(19,70581%num);(24,19145%num)]);
 Arm 73885%num 60142%num 73888%num (Cut 19 15 65684%num [::(19,70580%num);(24,19145%num)]);
 Arm 73887%num 60262%num 73890%num (Cut 19 15 65683%num [::(19,70579%num);(24,19145%num)]);
 Arm 73889%num 60380%num 73892%num (Cut 19 15 65682%num [::(19,70578%num);(24,19145%num)]);
 Arm 73891%num 60497%num 73894%num (Cut 19 15 65681%num [::(19,70577%num);(24,19145%num)]);
 Arm 73893%num 60615%num 73896%num (Cut 19 15 65680%num [::(19,70576%num);(24,19145%num)]);
 Arm 73895%num 60735%num 73898%num (Cut 19 15 65679%num [::(19,70575%num);(24,19145%num)]);
 Arm 73897%num 60853%num 73900%num (Cut 19 15 65678%num [::(19,70574%num);(24,19145%num)]);
 Arm 73899%num 60971%num 73902%num (Cut 19 15 65677%num [::(19,70573%num);(24,19145%num)]);
 Arm 73901%num 61088%num 73904%num (Cut 19 15 65676%num [::(19,19145%num)]);
 Arm 73903%num 61203%num 73906%num (Cut 19 15 65675%num [::(19,19145%num)]);
 Arm 73905%num 61316%num 73908%num (Cut 19 15 65674%num [::(19,19145%num)]);
 Arm 73907%num 61429%num 73910%num (Cut 19 15 65673%num [::(19,19145%num)]);
 Arm 73909%num 61541%num 73912%num (Cut 19 15 65672%num [::(19,19145%num)]);
 Arm 73911%num 61653%num 73914%num (Cut 19 15 65671%num [::(19,19145%num)]);
 Arm 73913%num 61765%num 73916%num (Cut 19 15 65670%num [::(19,19145%num)]);
 Arm 73915%num 61878%num 73918%num (Cut 19 15 65669%num [::(19,19145%num)]);
 Arm 73917%num 61993%num 73920%num (Cut 19 15 65668%num [::(19,19145%num)]);
 Arm 73919%num 62106%num 73922%num (Cut 19 15 73958%num [::(19,70572%num);(24,19145%num)]);
 Arm 73921%num 62369%num 73924%num (Cut 19 15 73957%num [::(19,70571%num);(24,19145%num)]);
 Arm 73923%num 62631%num 73926%num (Cut 19 15 73956%num [::(19,70570%num);(24,19145%num)]);
 Arm 73925%num 62891%num 73928%num (Cut 19 15 65667%num [::(19,19145%num)]);
 Arm 73927%num 63291%num 73930%num (Cut 19 15 65666%num [::(19,19145%num)]);
 Arm 73929%num 63691%num 73932%num (Cut 19 15 65665%num [::(19,19145%num)]);
 Arm 73931%num 64094%num 73934%num (Cut 19 15 65664%num [::(19,19145%num)]);
 Arm 73933%num 64497%num 73936%num (Cut 19 15 65663%num [::(19,19145%num)]);
 Arm 73935%num 64884%num 73938%num (Cut 19 15 73955%num [::(19,70569%num);(24,75096%num);(30,19145%num)]);
 Arm 73937%num 64910%num 73940%num (Cut 19 15 73954%num [::(19,70568%num);(24,75095%num);(30,19145%num)]);
 Arm 73939%num 64936%num 73942%num (Cut 19 15 73953%num [::(19,70567%num);(24,75094%num);(30,19145%num)]);
 Arm 73941%num 64962%num 73944%num (Cut 19 15 73952%num [::(19,70566%num);(24,75093%num);(30,19145%num)]);
 Arm 73943%num 64988%num 73946%num (Cut 19 15 73951%num [::(19,70565%num);(24,75092%num);(30,19145%num)]);
 Arm 73945%num 65014%num 73948%num (Cut 19 15 73950%num [::(19,70564%num);(24,75091%num);(30,19145%num)]);
 Arm 73947%num 65038%num 73949%num (Cut 19 15 65662%num [::(19,19145%num)])].
Definition second:= [::
 Arm 65515%num 19546%num 65517%num (Cut 11 7 19549%num [::(11,19550%num);(14,65724%num);(19,19145%num)]);
 Arm 65516%num 19553%num 65519%num (Cut 11 7 21883%num [::(11,21884%num);(14,65723%num);(19,19145%num)]);
 Arm 65518%num 21887%num 65521%num (Cut 11 7 24047%num [::(11,24048%num);(14,65722%num);(19,19145%num)]);
 Arm 65520%num 24051%num 65523%num (Cut 11 7 26243%num [::(11,26244%num);(14,65721%num);(19,19145%num)]);
 Arm 65522%num 26247%num 65525%num (Cut 11 7 28414%num [::(11,28415%num);(14,65720%num);(19,19145%num)]);
 Arm 65524%num 28418%num 65527%num (Cut 11 7 30584%num [::(11,30585%num);(14,65719%num);(19,19145%num)]);
 Arm 65526%num 30588%num 65529%num (Cut 11 7 45097%num [::(11,45098%num);(14,65718%num);(19,19145%num)]);
 Arm 65528%num 45101%num 65531%num (Cut 11 7 45104%num [::(11,45105%num);(14,65717%num);(19,19145%num)]);
 Arm 65530%num 45108%num 65533%num (Cut 11 7 45111%num [::(11,45112%num);(14,65716%num);(19,19145%num)]);
 Arm 65532%num 45115%num 65535%num (Cut 11 7 45340%num [::(11,45341%num);(14,65715%num);(19,19145%num)]);
 Arm 65534%num 45344%num 65537%num (Cut 11 7 50425%num [::(11,50426%num);(14,65714%num);(19,19145%num)]);
 Arm 65536%num 50429%num 65539%num (Cut 11 7 50552%num [::(11,50553%num);(14,65713%num);(19,70606%num);(24,19145%num)]);
 Arm 65538%num 50556%num 65541%num (Cut 11 7 50686%num [::(11,50687%num);(14,65712%num);(19,70605%num);(24,19145%num)]);
 Arm 65540%num 50690%num 65543%num (Cut 11 7 50812%num [::(11,50813%num);(14,65711%num);(19,70604%num);(24,19145%num)]);
 Arm 65542%num 50816%num 65545%num (Cut 11 7 50947%num [::(11,50948%num);(14,65710%num);(19,70603%num);(24,19145%num)]);
 Arm 65544%num 50951%num 65547%num (Cut 11 7 51071%num [::(11,51072%num);(14,65709%num);(19,70602%num);(24,19145%num)]);
 Arm 65546%num 51075%num 65549%num (Cut 11 7 51192%num [::(11,51193%num);(14,65708%num);(19,70601%num);(24,19145%num)]);
 Arm 65548%num 51196%num 65551%num (Cut 11 7 51324%num [::(11,51325%num);(14,65707%num);(19,70600%num);(24,19145%num)]);
 Arm 65550%num 51328%num 65553%num (Cut 11 7 51445%num [::(11,51446%num);(14,65706%num);(19,70599%num);(24,19145%num)]);
 Arm 65552%num 51449%num 65555%num (Cut 11 7 51577%num [::(11,51578%num);(14,65705%num);(19,70598%num);(24,19145%num)]);
 Arm 65554%num 51581%num 65557%num (Cut 11 7 51695%num [::(11,51696%num);(14,65704%num);(19,70597%num);(24,19145%num)]);
 Arm 65556%num 51699%num 65559%num (Cut 11 7 51818%num [::(11,51819%num);(14,65703%num);(19,70596%num);(24,19145%num)]);
 Arm 65558%num 51822%num 65561%num (Cut 11 7 51939%num [::(11,51940%num);(14,65702%num);(19,70595%num);(24,19145%num)]);
 Arm 65560%num 51943%num 65563%num (Cut 11 7 52057%num [::(11,52058%num);(14,65701%num);(19,70594%num);(24,19145%num)]);
 Arm 65562%num 52447%num 26367%num Shared;
 Arm 65564%num 53552%num 26367%num Shared;
 Arm 65565%num 53958%num 26367%num Shared;
 Arm 65566%num 53967%num 26367%num Shared;
 Arm 65567%num 54719%num 26367%num Shared;
 Arm 65568%num 54835%num 26367%num Shared;
 Arm 65569%num 55407%num 26367%num Shared;
 Arm 65570%num 55658%num 26367%num Shared;
 Arm 65571%num 55697%num 26367%num Shared;
 Arm 65572%num 55862%num 26367%num Shared;
 Arm 65573%num 55992%num 26367%num Shared;
 Arm 65574%num 56219%num 26367%num Shared;
 Arm 65575%num 56241%num 26367%num Shared;
 Arm 65576%num 57309%num 26367%num Shared;
 Arm 65577%num 57715%num 65579%num (Cut 11 7 57836%num [::(11,57837%num);(14,65700%num);(19,70588%num);(24,19145%num)]);
 Arm 65578%num 57840%num 65581%num (Cut 11 7 57960%num [::(11,57961%num);(14,65699%num);(19,70587%num);(24,19145%num)]);
 Arm 65580%num 57964%num 65583%num (Cut 11 7 58084%num [::(11,58085%num);(14,65698%num);(19,70586%num);(24,19145%num)]);
 Arm 65582%num 58088%num 65585%num (Cut 11 7 58209%num [::(11,58210%num);(14,65697%num);(19,70585%num);(24,19145%num)]);
 Arm 65584%num 58213%num 65587%num (Cut 11 7 58334%num [::(11,58335%num);(14,65696%num);(19,70584%num);(24,19145%num)]);
 Arm 65586%num 58338%num 65589%num (Cut 11 7 58454%num [::(11,58455%num);(14,65695%num);(19,19145%num)]);
 Arm 65588%num 58458%num 65591%num (Cut 11 7 58573%num [::(11,58574%num);(14,65694%num);(19,19145%num)]);
 Arm 65590%num 58577%num 65593%num (Cut 11 7 58692%num [::(11,58693%num);(14,65693%num);(19,19145%num)]);
 Arm 65592%num 58696%num 65595%num (Cut 11 7 58811%num [::(11,58812%num);(14,65692%num);(19,19145%num)]);
 Arm 65594%num 59078%num 65597%num (Cut 11 7 59475%num [::(11,59476%num);(14,65691%num);(19,19145%num)]);
 Arm 65596%num 59479%num 65599%num (Cut 11 7 59875%num [::(11,59876%num);(14,65690%num);(19,19145%num)]);
 Arm 65598%num 59878%num 65601%num (Cut 11 7 59883%num [::(11,59884%num);(14,65689%num);(19,19145%num)]);
 Arm 65600%num 59887%num 65603%num (Cut 11 7 59897%num [::(11,59898%num);(14,65688%num);(19,19145%num)]);
 Arm 65602%num 59901%num 65605%num (Cut 11 7 59904%num [::(11,59905%num);(14,65687%num);(19,19145%num)]);
 Arm 65604%num 59908%num 65607%num (Cut 11 7 60021%num [::(11,60022%num);(14,65686%num);(19,70582%num);(24,19145%num)]);
 Arm 65606%num 60025%num 65609%num (Cut 11 7 60138%num [::(11,60139%num);(14,65685%num);(19,70581%num);(24,19145%num)]);
 Arm 65608%num 60142%num 65611%num (Cut 11 7 60258%num [::(11,60259%num);(14,65684%num);(19,70580%num);(24,19145%num)]);
 Arm 65610%num 60262%num 65613%num (Cut 11 7 60376%num [::(11,60377%num);(14,65683%num);(19,70579%num);(24,19145%num)]);
 Arm 65612%num 60380%num 65615%num (Cut 11 7 60493%num [::(11,60494%num);(14,65682%num);(19,70578%num);(24,19145%num)]);
 Arm 65614%num 60497%num 65617%num (Cut 11 7 60611%num [::(11,60612%num);(14,65681%num);(19,70577%num);(24,19145%num)]);
 Arm 65616%num 60615%num 65619%num (Cut 11 7 60731%num [::(11,60732%num);(14,65680%num);(19,70576%num);(24,19145%num)]);
 Arm 65618%num 60735%num 65621%num (Cut 11 7 60849%num [::(11,60850%num);(14,65679%num);(19,70575%num);(24,19145%num)]);
 Arm 65620%num 60853%num 65623%num (Cut 11 7 60967%num [::(11,60968%num);(14,65678%num);(19,70574%num);(24,19145%num)]);
 Arm 65622%num 60971%num 65625%num (Cut 11 7 61084%num [::(11,61085%num);(14,65677%num);(19,70573%num);(24,19145%num)]);
 Arm 65624%num 61088%num 65627%num (Cut 11 7 61199%num [::(11,61200%num);(14,65676%num);(19,19145%num)]);
 Arm 65626%num 61203%num 65629%num (Cut 11 7 61312%num [::(11,61313%num);(14,65675%num);(19,19145%num)]);
 Arm 65628%num 61316%num 65631%num (Cut 11 7 61425%num [::(11,61426%num);(14,65674%num);(19,19145%num)]);
 Arm 65630%num 61429%num 65633%num (Cut 11 7 61537%num [::(11,61538%num);(14,65673%num);(19,19145%num)]);
 Arm 65632%num 61541%num 65635%num (Cut 11 7 61649%num [::(11,61650%num);(14,65672%num);(19,19145%num)]);
 Arm 65634%num 61653%num 65637%num (Cut 11 7 61761%num [::(11,61762%num);(14,65671%num);(19,19145%num)]);
 Arm 65636%num 61765%num 65639%num (Cut 11 7 61874%num [::(11,61875%num);(14,65670%num);(19,19145%num)]);
 Arm 65638%num 61878%num 65641%num (Cut 11 7 61989%num [::(11,61990%num);(14,65669%num);(19,19145%num)]);
 Arm 65640%num 61993%num 65643%num (Cut 11 7 62102%num [::(11,62103%num);(14,65668%num);(19,19145%num)]);
 Arm 65642%num 62891%num 65645%num (Cut 11 7 63287%num [::(11,63288%num);(14,65667%num);(19,19145%num)]);
 Arm 65644%num 63291%num 65647%num (Cut 11 7 63687%num [::(11,63688%num);(14,65666%num);(19,19145%num)]);
 Arm 65646%num 63691%num 65649%num (Cut 11 7 64090%num [::(11,64091%num);(14,65665%num);(19,19145%num)]);
 Arm 65648%num 64094%num 65651%num (Cut 11 7 64493%num [::(11,64494%num);(14,65664%num);(19,19145%num)]);
 Arm 65650%num 64497%num 65653%num (Cut 11 7 64880%num [::(11,64881%num);(14,65663%num);(19,19145%num)]);
 Arm 65652%num 65038%num 65655%num (Cut 11 7 65187%num [::(11,65188%num);(14,65662%num);(19,19145%num)]);
 Arm 65654%num 65191%num 65657%num (Cut 11 7 65336%num [::(11,65661%num);(19,75006%num);(20,74998%num);(30,19145%num)]);
 Arm 65656%num 65339%num 65659%num (Cut 11 7 65443%num [::(11,19145%num)]);
 Arm 65658%num 65445%num 65660%num (Cut 11 7 65726%num [::(11,19145%num)])].
Lemma skeleton :
 hit 73778%num (ext 19 15 65724%num) && check 5 73778%num first &&
 hit 73775%num (gate (ref 11610%num) (ref 73776%num) (num 5 (zeros 5))) &&
 hit 26367%num (ref 73775%num) && check 5 26367%num second &&
 hit 65514%num (gate (ref 11610%num) (ref 65515%num) (num 5 (zeros 5))) &&
 hit 19664%num (ref 65514%num).
Proof. vm_compute;reflexivity. Qed.
Definition value s:=output s 5 (output s 5 (zeros 5) first) second.
Lemma first_uses_only_cuts s dummy : output s 5 dummy first=output s 5 (zeros 5) first.
Proof. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp dictionary.
Theorem actual {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 let s:=C.current_values state in
 is_zero (Store.acc 11610%num s)=false -> good te s 19664%num 5 (value s).
Proof.
 cbn zeta. move=> Live.
 have /andP[/andP[/andP[/andP[/andP[/andP[H First] G] A] Second] J] B]:=skeleton.
 have Seed:=raw snap _ _ _ _ H.
 have One:=calculate snap 5 73778%num _ first Seed First.
 rewrite first_uses_only_cuts in One.
 have M:=choose snap 5 73775%num 11610%num 73776%num None _ (zeros 5) G One Logic.eq_refl.
 have On:CSRRead.enabled (C.current_values state) 11610%num=true by rewrite /CSRRead.enabled Live.
 rewrite On in M.
 have Wire:=alias snap _ _ _ _ A M.
 have Two:=calculate snap 5 26367%num _ second Wire Second.
 have N:=choose snap 5 65514%num 11610%num 65515%num None _ (zeros 5) J Two Logic.eq_refl.
 rewrite On in N. exact (alias snap _ _ _ _ B N).
Qed.
Print Assumptions actual.
End RFJointDestFull.
