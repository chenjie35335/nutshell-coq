From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import UpdatedStatic CheckerSnapshot CheckerRows CSRRegister X0Logic X0Derivation.
Module X0Certificate.
Import X0Logic.X0Logic X0Derivation.X0Derivation.
Module S := CheckerSnapshot.CheckerSnapshot.
Module Q := CheckerRows.CheckerRows.

(* Every Write checks the three concrete nodes for rd != 0, the x0
   index test and the outer write enable. Select keeps both branches. *)
Definition rules := [::
 Write 65476%num 65480%num 19664%num 65511%num 65513%num 19286%num;
 Select 65400%num 65445%num 65476%num 19286%num;
 Write 65401%num 65408%num 19664%num 65439%num 65441%num 65400%num;
 Select 65255%num 65339%num 65401%num 65400%num;
 Write 65298%num 65301%num 19664%num 65332%num 65334%num 65255%num;
 Select 65256%num 65265%num 65298%num 65255%num;
 Select 65103%num 65191%num 65256%num 65255%num;
 Write 65149%num 65152%num 19664%num 65183%num 65185%num 65103%num;
 Select 65104%num 65116%num 65149%num 65103%num;
 Select 64558%num 65038%num 65104%num 65103%num;
 Write 64620%num 64623%num 19664%num 64654%num 64656%num 64558%num;
 Select 64559%num 64589%num 64620%num 64558%num;
 Select 64155%num 64497%num 64559%num 64558%num;
 Write 64233%num 64236%num 19664%num 64267%num 64269%num 64155%num;
 Select 64156%num 64202%num 64233%num 64155%num;
 Select 63752%num 64094%num 64156%num 64155%num;
 Write 63830%num 63833%num 19664%num 63864%num 63866%num 63752%num;
 Select 63753%num 63799%num 63830%num 63752%num;
 Select 63352%num 63691%num 63753%num 63752%num;
 Write 63430%num 63433%num 19664%num 63464%num 63466%num 63352%num;
 Select 63353%num 63399%num 63430%num 63352%num;
 Select 62952%num 63291%num 63353%num 63352%num;
 Write 63030%num 63033%num 19664%num 63064%num 63066%num 62952%num;
 Select 62953%num 62999%num 63030%num 62952%num;
 Select 62054%num 62891%num 62953%num 62952%num;
 Write 62055%num 62066%num 19664%num 62097%num 62099%num 62054%num;
 Select 61939%num 61993%num 62055%num 62054%num;
 Write 61940%num 61951%num 19664%num 61982%num 61984%num 61939%num;
 Select 61826%num 61878%num 61940%num 61939%num;
 Write 61827%num 61838%num 19664%num 61869%num 61871%num 61826%num;
 Select 61714%num 61765%num 61827%num 61826%num;
 Write 61715%num 61726%num 19664%num 61757%num 61759%num 61714%num;
 Select 61602%num 61653%num 61715%num 61714%num;
 Write 61603%num 61614%num 19664%num 61645%num 61647%num 61602%num;
 Select 61490%num 61541%num 61603%num 61602%num;
 Write 61491%num 61502%num 19664%num 61533%num 61535%num 61490%num;
 Select 61377%num 61429%num 61491%num 61490%num;
 Write 61378%num 61389%num 19664%num 61420%num 61422%num 61377%num;
 Select 61264%num 61316%num 61378%num 61377%num;
 Write 61265%num 61276%num 19664%num 61307%num 61309%num 61264%num;
 Select 61149%num 61203%num 61265%num 61264%num;
 Write 61150%num 61161%num 19664%num 61192%num 61194%num 61149%num;
 Select 61032%num 61088%num 61150%num 61149%num;
 Write 61033%num 61047%num 19664%num 61078%num 61080%num 61032%num;
 Select 60914%num 60971%num 61033%num 61032%num;
 Write 60915%num 60930%num 19664%num 60961%num 60963%num 60914%num;
 Select 60796%num 60853%num 60915%num 60914%num;
 Write 60797%num 60812%num 19664%num 60843%num 60845%num 60796%num;
 Select 60676%num 60735%num 60797%num 60796%num;
 Write 60677%num 60692%num 19664%num 60723%num 60725%num 60676%num;
 Select 60558%num 60615%num 60677%num 60676%num;
 Write 60559%num 60574%num 19664%num 60605%num 60607%num 60558%num;
 Select 60441%num 60497%num 60559%num 60558%num;
 Write 60442%num 60457%num 19664%num 60488%num 60490%num 60441%num;
 Select 60323%num 60380%num 60442%num 60441%num;
 Write 60324%num 60339%num 19664%num 60370%num 60372%num 60323%num;
 Select 60203%num 60262%num 60324%num 60323%num;
 Write 60204%num 60219%num 19664%num 60250%num 60252%num 60203%num;
 Select 60086%num 60142%num 60204%num 60203%num;
 Write 60087%num 60102%num 19664%num 60133%num 60135%num 60086%num;
 Select 59969%num 60025%num 60087%num 60086%num;
 Write 59970%num 59985%num 19664%num 60016%num 60018%num 59969%num;
 Select 59540%num 59908%num 59970%num 59969%num;
 Write 59618%num 59621%num 19664%num 59652%num 59654%num 59540%num;
 Select 59541%num 59587%num 59618%num 59540%num;
 Select 59139%num 59479%num 59541%num 59540%num;
 Write 59217%num 59220%num 19664%num 59251%num 59253%num 59139%num;
 Select 59140%num 59186%num 59217%num 59139%num;
 Select 58757%num 59078%num 59140%num 59139%num;
 Write 58758%num 58769%num 19664%num 58800%num 58802%num 58757%num;
 Select 58638%num 58696%num 58758%num 58757%num;
 Write 58639%num 58650%num 19664%num 58681%num 58683%num 58638%num;
 Select 58519%num 58577%num 58639%num 58638%num;
 Write 58520%num 58531%num 19664%num 58562%num 58564%num 58519%num;
 Select 58399%num 58458%num 58520%num 58519%num;
 Write 58400%num 58411%num 19664%num 58442%num 58444%num 58399%num;
 Select 58274%num 58338%num 58400%num 58399%num;
 Write 58275%num 58290%num 19664%num 58321%num 58323%num 58274%num;
 Select 58149%num 58213%num 58275%num 58274%num;
 Write 58150%num 58165%num 19664%num 58196%num 58198%num 58149%num;
 Select 58025%num 58088%num 58150%num 58149%num;
 Write 58026%num 58041%num 19664%num 58072%num 58074%num 58025%num;
 Select 57901%num 57964%num 58026%num 58025%num;
 Write 57902%num 57917%num 19664%num 57948%num 57950%num 57901%num;
 Select 57776%num 57840%num 57902%num 57901%num;
 Write 57777%num 57792%num 19664%num 57823%num 57825%num 57776%num;
 Select 57370%num 57715%num 57777%num 57776%num;
 Write 57449%num 57452%num 19664%num 57483%num 57485%num 57370%num;
 Select 57371%num 57418%num 57449%num 57370%num;
 Select 56676%num 57309%num 57371%num 57370%num;
 Write 56757%num 56761%num 56759%num 56792%num 56794%num 56676%num;
 Select 56677%num 56726%num 56757%num 56676%num;
 Select 56053%num 56615%num 56677%num 56676%num;
 Write 56054%num 56067%num 19664%num 56098%num 56099%num 56053%num;
 Select 55923%num 55992%num 56054%num 56053%num;
 Write 55924%num 55937%num 19664%num 55968%num 55970%num 55923%num;
 Select 55758%num 55862%num 55924%num 55923%num;
 Write 55759%num 55774%num 19664%num 55805%num 55807%num 55758%num;
 Select 55587%num 55697%num 55759%num 55758%num;
 Write 55588%num 55601%num 55592%num 55632%num 55634%num 55587%num;
 Select 55468%num 55526%num 55588%num 55587%num;
 Write 55469%num 55484%num 19664%num 55515%num 55517%num 55468%num;
 Select 55315%num 55407%num 55469%num 55468%num;
 Write 55316%num 55333%num 55320%num 55364%num 55366%num 55315%num;
 Select 55160%num 55254%num 55316%num 55315%num;
 Write 55161%num 55178%num 55165%num 55209%num 55211%num 55160%num;
 Select 55008%num 55099%num 55161%num 55160%num;
 Write 55009%num 55026%num 55013%num 55057%num 55059%num 55008%num;
 Select 54896%num 54947%num 55009%num 55008%num;
 Write 54897%num 54908%num 19664%num 54939%num 54941%num 54896%num;
 Select 54780%num 54835%num 54897%num 54896%num;
 Write 54781%num 54794%num 19664%num 54825%num 54827%num 54780%num;
 Select 54597%num 54719%num 54781%num 54780%num;
 Write 54598%num 54614%num 54602%num 54645%num 54647%num 54597%num;
 Select 54412%num 54536%num 54598%num 54597%num;
 Write 54413%num 54431%num 54417%num 54462%num 54464%num 54412%num;
 Select 54227%num 54351%num 54413%num 54412%num;
 Write 54228%num 54246%num 54232%num 54277%num 54279%num 54227%num;
 Select 54041%num 54166%num 54228%num 54227%num;
 Write 54042%num 54060%num 54046%num 54091%num 54093%num 54041%num;
 Select 53613%num 53980%num 54042%num 54041%num;
 Write 53695%num 53698%num 19664%num 53729%num 53731%num 53613%num;
 Select 53614%num 53664%num 53695%num 53613%num;
 Select 52937%num 53552%num 53614%num 53613%num;
 Write 53020%num 53024%num 53022%num 53055%num 53057%num 52937%num;
 Select 52938%num 52989%num 53020%num 52937%num;
 Select 52508%num 52876%num 52938%num 52937%num;
 Write 52509%num 52524%num 19664%num 52555%num 52557%num 52508%num;
 Select 52316%num 52447%num 52509%num 52508%num;
 Write 52317%num 52335%num 52321%num 52366%num 52368%num 52316%num;
 Select 52122%num 52255%num 52317%num 52316%num;
 Write 52123%num 52141%num 52127%num 52172%num 52174%num 52122%num;
 Select 52004%num 52061%num 52123%num 52122%num;
 Write 52005%num 52020%num 19664%num 52051%num 52053%num 52004%num;
 Select 51883%num 51943%num 52005%num 52004%num;
 Write 51884%num 51899%num 19664%num 51930%num 51932%num 51883%num;
 Select 51760%num 51822%num 51884%num 51883%num;
 Write 51761%num 51776%num 19664%num 51807%num 51809%num 51760%num;
 Select 51642%num 51699%num 51761%num 51760%num;
 Write 51643%num 51658%num 19664%num 51689%num 51691%num 51642%num;
 Select 51510%num 51581%num 51643%num 51642%num;
 Write 51511%num 51526%num 19664%num 51557%num 51559%num 51510%num;
 Select 51389%num 51449%num 51511%num 51510%num;
 Write 51390%num 51405%num 19664%num 51436%num 51438%num 51389%num;
 Select 51257%num 51328%num 51390%num 51389%num;
 Write 51258%num 51273%num 19664%num 51304%num 51306%num 51257%num;
 Select 51136%num 51196%num 51258%num 51257%num;
 Write 51137%num 51152%num 19664%num 51183%num 51185%num 51136%num;
 Select 51012%num 51075%num 51137%num 51136%num;
 Write 51013%num 51028%num 19664%num 51059%num 51061%num 51012%num;
 Select 50877%num 50951%num 51013%num 51012%num;
 Write 50878%num 50893%num 19664%num 50924%num 50926%num 50877%num;
 Select 50751%num 50816%num 50878%num 50877%num;
 Write 50752%num 50767%num 19664%num 50798%num 50800%num 50751%num;
 Select 50617%num 50690%num 50752%num 50751%num;
 Write 50618%num 50633%num 19664%num 50664%num 50666%num 50617%num;
 Select 50490%num 50556%num 50618%num 50617%num;
 Write 50491%num 50507%num 19664%num 50538%num 50540%num 50490%num;
 Select 30653%num 50429%num 50491%num 50490%num;
 Write 43860%num 43864%num 19664%num 43895%num 43897%num 30653%num;
 Select 30698%num 43829%num 43860%num 30653%num;
 Select 30654%num 30666%num 30698%num 30653%num;
 Select 28483%num 30588%num 30654%num 30653%num;
 Write 28533%num 29351%num 19664%num 29382%num 29384%num 28483%num;
 Select 28484%num 28500%num 28533%num 28483%num;
 Select 26312%num 28418%num 28484%num 28483%num;
 Write 26362%num 27181%num 19664%num 27212%num 27214%num 26312%num;
 Select 26313%num 26329%num 26362%num 26312%num;
 Select 24112%num 26247%num 26313%num 26312%num;
 Write 25006%num 25010%num 19664%num 25041%num 25043%num 24112%num;
 Select 24160%num 24975%num 25006%num 24112%num;
 Select 24113%num 24129%num 24160%num 24112%num;
 Select 21948%num 24051%num 24113%num 24112%num;
 Write 21996%num 22814%num 19664%num 22845%num 22847%num 21948%num;
 Select 21949%num 21965%num 21996%num 21948%num;
 Select 19614%num 21887%num 21949%num 21948%num;
 Write 19662%num 20482%num 19664%num 20513%num 20515%num 19614%num;
 Select 19615%num 19631%num 19662%num 19614%num;
 Select 19287%num 19553%num 19615%num 19614%num;
 Select 19142%num 11610%num 19287%num 19286%num].
Definition positions := [::
 37602; 37566; 37568; 37638; 37708; 37673; 37675; 37743; 37813; 37778;
 37780; 37849; 37889; 37962; 37927; 37929; 37998; 38042; 38583; 38548;
 38550; 38617; 38676; 39079; 39044; 39046; 39113; 39169; 39572; 39537;
 39539; 39606; 39662; 40062; 40027; 40029; 40096; 40152; 40552; 40517;
 40519; 40586; 40642; 41777; 41742; 41744; 41815; 41889; 41854; 41856;
 41927; 41999; 41964; 41966; 42037; 42108; 42073; 42075; 42146; 42217;
 42182; 42184; 42255; 42326; 42291; 42293; 42364; 42436; 42401; 42403;
 42474; 42546; 42511; 42513; 42584; 42658; 42623; 42625; 42696; 42770;
 42735; 42737; 42811; 42885; 42850; 42852; 42926; 43000; 42965; 42967;
 43041; 43117; 43082; 43084; 43158; 43232; 43197; 43199; 43273; 43346;
 43311; 43313; 43387; 43461; 43426; 43428; 43502; 43578; 43543; 43545;
 43619; 43692; 43657; 43659; 43733; 43806; 43771; 43773; 43847; 44264;
 44229; 44231; 44298; 44354; 44755; 44720; 44722; 44789; 44845; 45276;
 45241; 45243; 45314; 45392; 45357; 45359; 45430; 45508; 45473; 45475;
 45546; 45625; 45590; 45592; 45663; 45744; 45709; 45711; 45785; 45866;
 45831; 45833; 45907; 45987; 45952; 45954; 46028; 46108; 46073; 46075;
 46149; 46230; 46195; 46197; 46271; 46677; 46642; 46644; 46711; 46769;
 47556; 47521; 47523; 47590; 47648; 48310; 48275; 48277; 48348; 48436;
 48401; 48403; 48474; 48596; 48561; 48563; 48636; 48761; 48726; 48728;
 48800; 48875; 48840; 48842; 48915; 49024; 48989; 48991; 49064; 49175;
 49140; 49142; 49215; 49323; 49288; 49290; 49363; 49434; 49397; 49400;
 49472; 49545; 49510; 49512; 49585; 49725; 49690; 49692; 49766; 49906;
 49871; 49873; 49947; 50087; 50052; 50054; 50128; 50269; 50234; 50236;
 50310; 50728; 50693; 50695; 50762; 50820; 51579; 51544; 51546; 51613;
 51671; 52141; 52106; 52108; 52181; 52328; 52293; 52295; 52369; 52516;
 52481; 52483; 52557; 52631; 52596; 52598; 52672; 52749; 52714; 52716;
 52790; 52869; 52834; 52836; 52910; 52984; 52949; 52951; 53025; 53113;
 53078; 53080; 53154; 53231; 53196; 53198; 53272; 53360; 53325; 53327;
 53401; 53478; 53443; 53445; 53519; 53599; 53564; 53566; 53640; 53731;
 53696; 53698; 53772; 53854; 53819; 53821; 53895; 53985; 53950; 53952;
 54026; 54107; 54072; 54074; 54148; 60994; 60959; 60961; 61034; 75250;
 75291; 76565; 76530; 76532; 77241; 77282; 78556; 78521; 78523; 79232;
 79273; 80548; 80513; 80515; 80585; 81254; 81293; 82565; 82530; 82532;
 83239; 83278; 84550; 84515; 84517; 85224; 85263; 85533; 16791; 16884;
 93840; 94187; 92714; 93036; 92378; 91010; 26440; 85687; 88510; 90461;
 92067; 89108; 89377].
Definition endpoints := [::
 lo_module_0_stmt_16791; lo_module_0_stmt_16884; lo_module_0_stmt_93840;
 lo_module_0_stmt_94187; lo_module_0_stmt_92714; lo_module_0_stmt_93036;
 lo_module_0_stmt_92378; lo_module_0_stmt_91010; lo_module_0_stmt_26440;
 lo_module_0_stmt_85687; lo_module_0_stmt_88510; lo_module_0_stmt_90461;
 lo_module_0_stmt_92067; lo_module_0_stmt_89108; lo_module_0_stmt_89377].
Definition wires := [::
 8610%num; 8246%num; 9600%num; 9937%num; 11600%num; 12624%num; 10655%num; 10427%num].
Definition selected := flat_map bindings rules ++ endpoints.
Definition supported (st:C.stmt) := match st with
 | Snode _ _ => true | Sfcnct v _ => ~~ (v \in C.reg_ids lo_module_0_stmts)
 | _ => false end.
Lemma ready : valid rules [::19286%num] 19142%num = true.
Proof. vm_compute. reflexivity. Qed.
Lemma actual : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = selected.
Proof. vm_compute. reflexivity. Qed.
Lemma bounded : let n := size lo_module_0_stmts in all (fun i => i < n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma supported_all : all supported selected.
Proof. vm_compute. reflexivity. Qed.
Lemma typed : let a := S.table in let b := S.base in all (fun v => Q.check_wire a b v 64) wires.
Proof. vm_compute. reflexivity. Qed.
Lemma preserved : all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 11599%num) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
Definition drive := mux (ref 10444%num) 12149%num 12148%num.
Lemma bound : CSRRegister.CSRRegister.binding lo_module_0_stmts 11599%num 64 10445%num 88839 90730 drive.
Proof. vm_compute. repeat split; reflexivity. Qed.
End X0Certificate.
