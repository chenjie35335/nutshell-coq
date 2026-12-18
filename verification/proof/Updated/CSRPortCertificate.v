From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel X0ConnectionEquations.
From NutUpdated Require Import CSRTypePath CSRPortCones UpdatedStatic.
Module CSRPortCertificate.

(* Shared topological slice for the CSR write-data types. *)

Definition leaves : seq VarOrder.T := [::
 (7714%num); (8122%num); (8124%num); (8142%num); (8624%num); (8828%num); (8829%num); (8838%num);
 (9080%num); (9488%num); (9490%num); (9508%num); (9676%num); (9880%num); (9881%num); (9890%num);
 (10166%num); (10370%num); (10371%num); (10380%num); (10481%num); (10484%num); (10490%num); (10542%num);
 (11077%num); (11078%num); (11485%num); (11486%num); (11487%num); (11488%num); (11505%num); (11506%num);
 (11538%num); (11540%num); (11542%num); (11544%num); (11546%num); (11548%num); (11550%num); (11552%num);
 (11554%num); (11556%num); (11558%num); (11560%num); (11562%num); (11564%num); (11566%num); (11568%num);
 (11570%num); (11572%num); (11574%num); (11576%num); (11578%num); (11580%num); (11582%num); (11584%num);
 (11586%num); (11588%num); (11590%num); (11592%num); (11594%num); (11596%num); (11598%num); (11600%num);
 (12160%num); (12559%num); (12560%num); (12573%num); (76027%num); (76118%num); (76322%num); (76323%num);
 (76332%num); (76537%num); (76539%num); (76541%num); (76543%num); (76545%num); (76547%num); (76549%num);
 (76550%num); (76551%num); (76552%num); (76553%num); (76555%num); (76556%num); (76557%num); (76559%num);
 (76561%num); (76563%num); (76565%num); (76567%num); (76569%num); (76571%num); (76573%num); (76577%num);
 (76579%num); (76581%num); (76583%num); (76585%num); (76586%num); (76587%num); (76589%num); (76591%num);
 (76593%num); (76595%num); (76597%num); (76640%num); (76642%num); (76644%num)].
Definition regs : seq VarOrder.T := [::
 (76585%num); (76586%num); (76555%num); (76556%num); (76551%num); (76552%num); (76549%num); (76550%num);
 (11505%num); (11077%num); (11487%num); (11485%num)].
Definition type_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_55100; lo_module_0_stmt_63509; lo_module_0_stmt_63510; lo_module_0_stmt_63511; lo_module_0_stmt_26409; lo_module_0_stmt_26410; lo_module_0_stmt_26411; lo_module_0_stmt_26412;
 lo_module_0_stmt_26413; lo_module_0_stmt_26414; lo_module_0_stmt_26415; lo_module_0_stmt_26416; lo_module_0_stmt_26417; lo_module_0_stmt_26418; lo_module_0_stmt_26419; lo_module_0_stmt_26420;
 lo_module_0_stmt_26421; lo_module_0_stmt_26422; lo_module_0_stmt_26423; lo_module_0_stmt_26424; lo_module_0_stmt_26425; lo_module_0_stmt_26426; lo_module_0_stmt_26427; lo_module_0_stmt_26428;
 lo_module_0_stmt_26429; lo_module_0_stmt_26430; lo_module_0_stmt_26431; lo_module_0_stmt_26432; lo_module_0_stmt_26433; lo_module_0_stmt_26434; lo_module_0_stmt_26435; lo_module_0_stmt_26436;
 lo_module_0_stmt_26437; lo_module_0_stmt_26438; lo_module_0_stmt_26439; lo_module_0_stmt_26440; lo_module_0_stmt_28721; lo_module_0_stmt_28722; lo_module_0_stmt_28723; lo_module_0_stmt_28724;
 lo_module_0_stmt_28725; lo_module_0_stmt_28726; lo_module_0_stmt_28727; lo_module_0_stmt_28728; lo_module_0_stmt_28729; lo_module_0_stmt_28730; lo_module_0_stmt_28731; lo_module_0_stmt_28732;
 lo_module_0_stmt_28733; lo_module_0_stmt_28734; lo_module_0_stmt_28735; lo_module_0_stmt_28736; lo_module_0_stmt_28737; lo_module_0_stmt_28738; lo_module_0_stmt_28739; lo_module_0_stmt_28740;
 lo_module_0_stmt_28741; lo_module_0_stmt_28742; lo_module_0_stmt_28743; lo_module_0_stmt_28744; lo_module_0_stmt_28745; lo_module_0_stmt_28746; lo_module_0_stmt_28747; lo_module_0_stmt_28748;
 lo_module_0_stmt_28749; lo_module_0_stmt_28750; lo_module_0_stmt_28751; lo_module_0_stmt_28752; lo_module_0_stmt_63513; lo_module_0_stmt_63512; lo_module_0_stmt_63514; lo_module_0_stmt_63515;
 lo_module_0_stmt_63516; lo_module_0_stmt_63554; lo_module_0_stmt_63555; lo_module_0_stmt_63548; lo_module_0_stmt_63549; lo_module_0_stmt_63550; lo_module_0_stmt_59415; lo_module_0_stmt_59416;
 lo_module_0_stmt_59417; lo_module_0_stmt_63551; lo_module_0_stmt_63552; lo_module_0_stmt_63553; lo_module_0_stmt_63556; lo_module_0_stmt_63557; lo_module_0_stmt_63558; lo_module_0_stmt_63559;
 lo_module_0_stmt_63560; lo_module_0_stmt_63541; lo_module_0_stmt_63542; lo_module_0_stmt_63543; lo_module_0_stmt_58204; lo_module_0_stmt_58205; lo_module_0_stmt_58206; lo_module_0_stmt_58207;
 lo_module_0_stmt_63544; lo_module_0_stmt_63545; lo_module_0_stmt_63546; lo_module_0_stmt_63561; lo_module_0_stmt_63562; lo_module_0_stmt_63563; lo_module_0_stmt_63564; lo_module_0_stmt_63565;
 lo_module_0_stmt_63534; lo_module_0_stmt_63535; lo_module_0_stmt_63536; lo_module_0_stmt_28316; lo_module_0_stmt_28318; lo_module_0_stmt_28320; lo_module_0_stmt_28322; lo_module_0_stmt_28324;
 lo_module_0_stmt_28326; lo_module_0_stmt_28328; lo_module_0_stmt_28330; lo_module_0_stmt_28332; lo_module_0_stmt_28334; lo_module_0_stmt_28336; lo_module_0_stmt_28341; lo_module_0_stmt_28346;
 lo_module_0_stmt_28351; lo_module_0_stmt_28356; lo_module_0_stmt_28361; lo_module_0_stmt_28366; lo_module_0_stmt_28371; lo_module_0_stmt_28376; lo_module_0_stmt_28381; lo_module_0_stmt_28386;
 lo_module_0_stmt_28391; lo_module_0_stmt_28396; lo_module_0_stmt_28401; lo_module_0_stmt_28405; lo_module_0_stmt_28409; lo_module_0_stmt_28414; lo_module_0_stmt_28420; lo_module_0_stmt_28428;
 lo_module_0_stmt_28436; lo_module_0_stmt_28440; lo_module_0_stmt_28451; lo_module_0_stmt_28460; lo_module_0_stmt_28474; lo_module_0_stmt_28478; lo_module_0_stmt_28486; lo_module_0_stmt_28494;
 lo_module_0_stmt_28498; lo_module_0_stmt_28503; lo_module_0_stmt_28508; lo_module_0_stmt_28513; lo_module_0_stmt_28518; lo_module_0_stmt_28523; lo_module_0_stmt_28525; lo_module_0_stmt_28527;
 lo_module_0_stmt_28529; lo_module_0_stmt_28531; lo_module_0_stmt_28532; lo_module_0_stmt_28534; lo_module_0_stmt_28536; lo_module_0_stmt_28538; lo_module_0_stmt_28540; lo_module_0_stmt_28542;
 lo_module_0_stmt_28547; lo_module_0_stmt_28552; lo_module_0_stmt_28557; lo_module_0_stmt_28562; lo_module_0_stmt_28567; lo_module_0_stmt_28572; lo_module_0_stmt_28577; lo_module_0_stmt_28582;
 lo_module_0_stmt_28587; lo_module_0_stmt_28592; lo_module_0_stmt_28594; lo_module_0_stmt_28596; lo_module_0_stmt_28598; lo_module_0_stmt_28600; lo_module_0_stmt_28602; lo_module_0_stmt_28604;
 lo_module_0_stmt_28606; lo_module_0_stmt_28608; lo_module_0_stmt_28610; lo_module_0_stmt_28611; lo_module_0_stmt_28612; lo_module_0_stmt_28613; lo_module_0_stmt_28615; lo_module_0_stmt_28617;
 lo_module_0_stmt_28619; lo_module_0_stmt_28621; lo_module_0_stmt_28623; lo_module_0_stmt_28624; lo_module_0_stmt_28625; lo_module_0_stmt_28626; lo_module_0_stmt_28627; lo_module_0_stmt_28628;
 lo_module_0_stmt_28629; lo_module_0_stmt_28631; lo_module_0_stmt_28632; lo_module_0_stmt_28633; lo_module_0_stmt_28634; lo_module_0_stmt_28635; lo_module_0_stmt_28636; lo_module_0_stmt_28637;
 lo_module_0_stmt_28638; lo_module_0_stmt_28639; lo_module_0_stmt_28640; lo_module_0_stmt_28641; lo_module_0_stmt_28642; lo_module_0_stmt_28643; lo_module_0_stmt_28644; lo_module_0_stmt_28645;
 lo_module_0_stmt_28646; lo_module_0_stmt_28647; lo_module_0_stmt_28648; lo_module_0_stmt_28649; lo_module_0_stmt_28650; lo_module_0_stmt_28651; lo_module_0_stmt_28652; lo_module_0_stmt_28653;
 lo_module_0_stmt_28654; lo_module_0_stmt_28655; lo_module_0_stmt_28656; lo_module_0_stmt_28657; lo_module_0_stmt_28658; lo_module_0_stmt_28659; lo_module_0_stmt_28660; lo_module_0_stmt_28661;
 lo_module_0_stmt_28662; lo_module_0_stmt_28663; lo_module_0_stmt_28664; lo_module_0_stmt_28665; lo_module_0_stmt_28666; lo_module_0_stmt_28667; lo_module_0_stmt_28668; lo_module_0_stmt_28669;
 lo_module_0_stmt_28670; lo_module_0_stmt_28671; lo_module_0_stmt_28672; lo_module_0_stmt_28673; lo_module_0_stmt_28674; lo_module_0_stmt_28675; lo_module_0_stmt_28676; lo_module_0_stmt_28677;
 lo_module_0_stmt_28678; lo_module_0_stmt_28679; lo_module_0_stmt_28680; lo_module_0_stmt_28681; lo_module_0_stmt_28682; lo_module_0_stmt_28683; lo_module_0_stmt_28684; lo_module_0_stmt_28685;
 lo_module_0_stmt_28686; lo_module_0_stmt_28687; lo_module_0_stmt_28688; lo_module_0_stmt_28689; lo_module_0_stmt_28690; lo_module_0_stmt_28691; lo_module_0_stmt_28692; lo_module_0_stmt_28693;
 lo_module_0_stmt_28694; lo_module_0_stmt_28695; lo_module_0_stmt_28696; lo_module_0_stmt_28697; lo_module_0_stmt_28698; lo_module_0_stmt_28699; lo_module_0_stmt_28700; lo_module_0_stmt_28701;
 lo_module_0_stmt_28702; lo_module_0_stmt_28703; lo_module_0_stmt_28704; lo_module_0_stmt_28705; lo_module_0_stmt_28706; lo_module_0_stmt_28707; lo_module_0_stmt_28708; lo_module_0_stmt_28709;
 lo_module_0_stmt_28710; lo_module_0_stmt_28711; lo_module_0_stmt_28712; lo_module_0_stmt_28713; lo_module_0_stmt_28714; lo_module_0_stmt_28715; lo_module_0_stmt_28716; lo_module_0_stmt_28717;
 lo_module_0_stmt_28718; lo_module_0_stmt_28719; lo_module_0_stmt_28720; lo_module_0_stmt_56996; lo_module_0_stmt_63537; lo_module_0_stmt_63538; lo_module_0_stmt_63539; lo_module_0_stmt_63566;
 lo_module_0_stmt_63567; lo_module_0_stmt_63568; lo_module_0_stmt_63569; lo_module_0_stmt_63527; lo_module_0_stmt_63528; lo_module_0_stmt_63529; lo_module_0_stmt_56986; lo_module_0_stmt_56987;
 lo_module_0_stmt_56988; lo_module_0_stmt_63530; lo_module_0_stmt_63531; lo_module_0_stmt_63532; lo_module_0_stmt_63570; lo_module_0_stmt_63571; lo_module_0_stmt_63572; lo_module_0_stmt_63573;
 lo_module_0_stmt_63574; lo_module_0_stmt_63520; lo_module_0_stmt_63521; lo_module_0_stmt_63522; lo_module_0_stmt_55775; lo_module_0_stmt_55776; lo_module_0_stmt_55777; lo_module_0_stmt_55778;
 lo_module_0_stmt_63523; lo_module_0_stmt_63524; lo_module_0_stmt_63525; lo_module_0_stmt_63575; lo_module_0_stmt_63576; lo_module_0_stmt_63577; lo_module_0_stmt_63578; lo_module_0_stmt_63579;
 lo_module_0_stmt_19931; lo_module_0_stmt_19717; lo_module_0_stmt_19771; lo_module_0_stmt_19772; lo_module_0_stmt_19715; lo_module_0_stmt_19774; lo_module_0_stmt_19775; lo_module_0_stmt_19776;
 lo_module_0_stmt_19762; lo_module_0_stmt_19778; lo_module_0_stmt_19779; lo_module_0_stmt_19780; lo_module_0_stmt_19756; lo_module_0_stmt_19782; lo_module_0_stmt_19783; lo_module_0_stmt_19784;
 lo_module_0_stmt_19684; lo_module_0_stmt_19786; lo_module_0_stmt_19787; lo_module_0_stmt_19788; lo_module_0_stmt_19723; lo_module_0_stmt_19790; lo_module_0_stmt_19791; lo_module_0_stmt_19792;
 lo_module_0_stmt_19680; lo_module_0_stmt_19794; lo_module_0_stmt_19795; lo_module_0_stmt_19796; lo_module_0_stmt_19686; lo_module_0_stmt_19798; lo_module_0_stmt_19799; lo_module_0_stmt_19800;
 lo_module_0_stmt_19736; lo_module_0_stmt_19802; lo_module_0_stmt_19803; lo_module_0_stmt_19804; lo_module_0_stmt_19730; lo_module_0_stmt_19806; lo_module_0_stmt_19807; lo_module_0_stmt_19808;
 lo_module_0_stmt_19716; lo_module_0_stmt_19810; lo_module_0_stmt_19811; lo_module_0_stmt_19812; lo_module_0_stmt_19814; lo_module_0_stmt_19815; lo_module_0_stmt_19816; lo_module_0_stmt_19587;
 lo_module_0_stmt_19707; lo_module_0_stmt_19586; lo_module_0_stmt_19708; lo_module_0_stmt_19709; lo_module_0_stmt_19585; lo_module_0_stmt_19710; lo_module_0_stmt_19711; lo_module_0_stmt_19584;
 lo_module_0_stmt_19702; lo_module_0_stmt_19583; lo_module_0_stmt_19703; lo_module_0_stmt_19704; lo_module_0_stmt_19582; lo_module_0_stmt_19705; lo_module_0_stmt_19706; lo_module_0_stmt_19712;
 lo_module_0_stmt_19581; lo_module_0_stmt_19696; lo_module_0_stmt_19580; lo_module_0_stmt_19697; lo_module_0_stmt_19698; lo_module_0_stmt_19579; lo_module_0_stmt_19699; lo_module_0_stmt_19700;
 lo_module_0_stmt_19578; lo_module_0_stmt_19691; lo_module_0_stmt_19577; lo_module_0_stmt_19692; lo_module_0_stmt_19693; lo_module_0_stmt_19576; lo_module_0_stmt_19694; lo_module_0_stmt_19695;
 lo_module_0_stmt_19701; lo_module_0_stmt_19713; lo_module_0_stmt_19818; lo_module_0_stmt_19819; lo_module_0_stmt_19820; lo_module_0_stmt_19644; lo_module_0_stmt_19822; lo_module_0_stmt_19823;
 lo_module_0_stmt_19824; lo_module_0_stmt_19728; lo_module_0_stmt_19826; lo_module_0_stmt_19827; lo_module_0_stmt_19828; lo_module_0_stmt_19726; lo_module_0_stmt_19830; lo_module_0_stmt_19831;
 lo_module_0_stmt_19832; lo_module_0_stmt_19667; lo_module_0_stmt_19834; lo_module_0_stmt_19835; lo_module_0_stmt_19836; lo_module_0_stmt_19766; lo_module_0_stmt_19838; lo_module_0_stmt_19839;
 lo_module_0_stmt_19840; lo_module_0_stmt_19690; lo_module_0_stmt_19842; lo_module_0_stmt_19843; lo_module_0_stmt_19844; lo_module_0_stmt_19722; lo_module_0_stmt_19846; lo_module_0_stmt_19847;
 lo_module_0_stmt_19848; lo_module_0_stmt_19720; lo_module_0_stmt_19850; lo_module_0_stmt_19851; lo_module_0_stmt_19852; lo_module_0_stmt_19665; lo_module_0_stmt_19854; lo_module_0_stmt_19855;
 lo_module_0_stmt_19856; lo_module_0_stmt_19760; lo_module_0_stmt_19858; lo_module_0_stmt_19859; lo_module_0_stmt_19860; lo_module_0_stmt_19746; lo_module_0_stmt_19747; lo_module_0_stmt_19744;
 lo_module_0_stmt_19745; lo_module_0_stmt_19748; lo_module_0_stmt_19741; lo_module_0_stmt_19742; lo_module_0_stmt_19739; lo_module_0_stmt_19740; lo_module_0_stmt_19743; lo_module_0_stmt_19749;
 lo_module_0_stmt_19750; lo_module_0_stmt_19862; lo_module_0_stmt_19863; lo_module_0_stmt_19864; lo_module_0_stmt_19669; lo_module_0_stmt_19866; lo_module_0_stmt_19867; lo_module_0_stmt_19868;
 lo_module_0_stmt_19758; lo_module_0_stmt_19870; lo_module_0_stmt_19871; lo_module_0_stmt_19872; lo_module_0_stmt_19724; lo_module_0_stmt_19874; lo_module_0_stmt_19875; lo_module_0_stmt_19876;
 lo_module_0_stmt_19764; lo_module_0_stmt_19878; lo_module_0_stmt_19879; lo_module_0_stmt_19880; lo_module_0_stmt_19718; lo_module_0_stmt_19882; lo_module_0_stmt_19883; lo_module_0_stmt_19884;
 lo_module_0_stmt_19754; lo_module_0_stmt_19886; lo_module_0_stmt_19887; lo_module_0_stmt_19888; lo_module_0_stmt_19732; lo_module_0_stmt_19890; lo_module_0_stmt_19891; lo_module_0_stmt_19892;
 lo_module_0_stmt_19719; lo_module_0_stmt_19894; lo_module_0_stmt_19895; lo_module_0_stmt_19896; lo_module_0_stmt_19734; lo_module_0_stmt_19898; lo_module_0_stmt_19899; lo_module_0_stmt_19900;
 lo_module_0_stmt_19738; lo_module_0_stmt_19902; lo_module_0_stmt_19903; lo_module_0_stmt_19904; lo_module_0_stmt_19682; lo_module_0_stmt_19906; lo_module_0_stmt_19907; lo_module_0_stmt_19908;
 lo_module_0_stmt_19752; lo_module_0_stmt_19910; lo_module_0_stmt_19911; lo_module_0_stmt_19912; lo_module_0_stmt_19688; lo_module_0_stmt_19914; lo_module_0_stmt_19915; lo_module_0_stmt_19916;
 lo_module_0_stmt_19917; lo_module_0_stmt_19918; lo_module_0_stmt_19919; lo_module_0_stmt_19932; lo_module_0_stmt_19937; lo_module_0_stmt_19920; lo_module_0_stmt_19921; lo_module_0_stmt_19933;
 lo_module_0_stmt_19938; lo_module_0_stmt_19768; lo_module_0_stmt_19769; lo_module_0_stmt_19934; lo_module_0_stmt_19939; lo_module_0_stmt_19922; lo_module_0_stmt_19935; lo_module_0_stmt_19940;
 lo_module_0_stmt_19923; lo_module_0_stmt_19924; lo_module_0_stmt_19936; lo_module_0_stmt_19941; lo_module_0_stmt_19942; lo_module_0_stmt_19731; lo_module_0_stmt_20215; lo_module_0_stmt_20216;
 lo_module_0_stmt_20217; lo_module_0_stmt_20218; lo_module_0_stmt_54792; lo_module_0_stmt_74658; lo_module_0_stmt_74659; lo_module_0_stmt_74660; lo_module_0_stmt_74662; lo_module_0_stmt_74661;
 lo_module_0_stmt_74663; lo_module_0_stmt_74664; lo_module_0_stmt_74665; lo_module_0_stmt_74703; lo_module_0_stmt_74704; lo_module_0_stmt_74697; lo_module_0_stmt_74698; lo_module_0_stmt_74699;
 lo_module_0_stmt_74700; lo_module_0_stmt_74701; lo_module_0_stmt_74702; lo_module_0_stmt_74705; lo_module_0_stmt_74706; lo_module_0_stmt_74707; lo_module_0_stmt_74708; lo_module_0_stmt_74709;
 lo_module_0_stmt_74690; lo_module_0_stmt_74691; lo_module_0_stmt_74692; lo_module_0_stmt_74693; lo_module_0_stmt_74694; lo_module_0_stmt_74695; lo_module_0_stmt_74710; lo_module_0_stmt_74711;
 lo_module_0_stmt_74712; lo_module_0_stmt_74713; lo_module_0_stmt_74714; lo_module_0_stmt_74683; lo_module_0_stmt_74684; lo_module_0_stmt_74685; lo_module_0_stmt_74686; lo_module_0_stmt_74687;
 lo_module_0_stmt_74688; lo_module_0_stmt_74715; lo_module_0_stmt_74716; lo_module_0_stmt_74717; lo_module_0_stmt_74718; lo_module_0_stmt_74676; lo_module_0_stmt_74677; lo_module_0_stmt_74678;
 lo_module_0_stmt_74679; lo_module_0_stmt_74680; lo_module_0_stmt_74681; lo_module_0_stmt_74719; lo_module_0_stmt_74720; lo_module_0_stmt_74721; lo_module_0_stmt_74722; lo_module_0_stmt_74723;
 lo_module_0_stmt_74669; lo_module_0_stmt_74670; lo_module_0_stmt_74671; lo_module_0_stmt_74672; lo_module_0_stmt_74673; lo_module_0_stmt_74674; lo_module_0_stmt_74724; lo_module_0_stmt_74725;
 lo_module_0_stmt_74726; lo_module_0_stmt_74727; lo_module_0_stmt_74728; lo_module_0_stmt_19683; lo_module_0_stmt_20001; lo_module_0_stmt_20002; lo_module_0_stmt_20003; lo_module_0_stmt_20004;
 lo_module_0_stmt_54971; lo_module_0_stmt_68022; lo_module_0_stmt_68023; lo_module_0_stmt_68024; lo_module_0_stmt_68026; lo_module_0_stmt_68025; lo_module_0_stmt_68027; lo_module_0_stmt_68028;
 lo_module_0_stmt_68029; lo_module_0_stmt_68067; lo_module_0_stmt_68068; lo_module_0_stmt_68061; lo_module_0_stmt_68062; lo_module_0_stmt_68063; lo_module_0_stmt_68064; lo_module_0_stmt_68065;
 lo_module_0_stmt_68066; lo_module_0_stmt_68069; lo_module_0_stmt_68070; lo_module_0_stmt_68071; lo_module_0_stmt_68072; lo_module_0_stmt_68073; lo_module_0_stmt_68054; lo_module_0_stmt_68055;
 lo_module_0_stmt_68056; lo_module_0_stmt_68057; lo_module_0_stmt_68058; lo_module_0_stmt_68059; lo_module_0_stmt_68074; lo_module_0_stmt_68075; lo_module_0_stmt_68076; lo_module_0_stmt_68077;
 lo_module_0_stmt_68078; lo_module_0_stmt_68047; lo_module_0_stmt_68048; lo_module_0_stmt_68049; lo_module_0_stmt_68050; lo_module_0_stmt_68051; lo_module_0_stmt_68052; lo_module_0_stmt_68079;
 lo_module_0_stmt_68080; lo_module_0_stmt_68081; lo_module_0_stmt_68082; lo_module_0_stmt_68040; lo_module_0_stmt_68041; lo_module_0_stmt_68042; lo_module_0_stmt_68043; lo_module_0_stmt_68044;
 lo_module_0_stmt_68045; lo_module_0_stmt_68083; lo_module_0_stmt_68084; lo_module_0_stmt_68085; lo_module_0_stmt_68086; lo_module_0_stmt_68087; lo_module_0_stmt_68033; lo_module_0_stmt_68034;
 lo_module_0_stmt_68035; lo_module_0_stmt_68036; lo_module_0_stmt_68037; lo_module_0_stmt_68038; lo_module_0_stmt_68088; lo_module_0_stmt_68089; lo_module_0_stmt_68090; lo_module_0_stmt_68091;
 lo_module_0_stmt_68092; lo_module_0_stmt_19751; lo_module_0_stmt_20243; lo_module_0_stmt_20244; lo_module_0_stmt_20245; lo_module_0_stmt_20246; lo_module_0_stmt_54969; lo_module_0_stmt_68099;
 lo_module_0_stmt_68100; lo_module_0_stmt_68101; lo_module_0_stmt_68103; lo_module_0_stmt_68102; lo_module_0_stmt_68104; lo_module_0_stmt_68105; lo_module_0_stmt_68106; lo_module_0_stmt_68144;
 lo_module_0_stmt_68145; lo_module_0_stmt_68138; lo_module_0_stmt_68139; lo_module_0_stmt_68140; lo_module_0_stmt_68141; lo_module_0_stmt_68142; lo_module_0_stmt_68143; lo_module_0_stmt_68146;
 lo_module_0_stmt_68147; lo_module_0_stmt_68148; lo_module_0_stmt_68149; lo_module_0_stmt_68150; lo_module_0_stmt_68131; lo_module_0_stmt_68132; lo_module_0_stmt_68133; lo_module_0_stmt_68134;
 lo_module_0_stmt_68135; lo_module_0_stmt_68136; lo_module_0_stmt_68151; lo_module_0_stmt_68152; lo_module_0_stmt_68153; lo_module_0_stmt_68154; lo_module_0_stmt_68155; lo_module_0_stmt_68124;
 lo_module_0_stmt_68125; lo_module_0_stmt_68126; lo_module_0_stmt_68127; lo_module_0_stmt_68128; lo_module_0_stmt_68129; lo_module_0_stmt_68156; lo_module_0_stmt_68157; lo_module_0_stmt_68158;
 lo_module_0_stmt_68159; lo_module_0_stmt_68117; lo_module_0_stmt_68118; lo_module_0_stmt_68119; lo_module_0_stmt_68120; lo_module_0_stmt_68121; lo_module_0_stmt_68122; lo_module_0_stmt_68160;
 lo_module_0_stmt_68161; lo_module_0_stmt_68162; lo_module_0_stmt_68163; lo_module_0_stmt_68164; lo_module_0_stmt_68110; lo_module_0_stmt_68111; lo_module_0_stmt_68112; lo_module_0_stmt_68113;
 lo_module_0_stmt_68114; lo_module_0_stmt_68115; lo_module_0_stmt_68165; lo_module_0_stmt_68166; lo_module_0_stmt_68167; lo_module_0_stmt_68168; lo_module_0_stmt_68169; lo_module_0_stmt_19753;
 lo_module_0_stmt_20208; lo_module_0_stmt_20209; lo_module_0_stmt_20210; lo_module_0_stmt_20211].
Definition positions : seq nat := [::
 55100; 63509; 63510; 63511; 26409; 26410; 26411; 26412;
 26413; 26414; 26415; 26416; 26417; 26418; 26419; 26420;
 26421; 26422; 26423; 26424; 26425; 26426; 26427; 26428;
 26429; 26430; 26431; 26432; 26433; 26434; 26435; 26436;
 26437; 26438; 26439; 26440; 28721; 28722; 28723; 28724;
 28725; 28726; 28727; 28728; 28729; 28730; 28731; 28732;
 28733; 28734; 28735; 28736; 28737; 28738; 28739; 28740;
 28741; 28742; 28743; 28744; 28745; 28746; 28747; 28748;
 28749; 28750; 28751; 28752; 63513; 63512; 63514; 63515;
 63516; 63554; 63555; 63548; 63549; 63550; 59415; 59416;
 59417; 63551; 63552; 63553; 63556; 63557; 63558; 63559;
 63560; 63541; 63542; 63543; 58204; 58205; 58206; 58207;
 63544; 63545; 63546; 63561; 63562; 63563; 63564; 63565;
 63534; 63535; 63536; 28316; 28318; 28320; 28322; 28324;
 28326; 28328; 28330; 28332; 28334; 28336; 28341; 28346;
 28351; 28356; 28361; 28366; 28371; 28376; 28381; 28386;
 28391; 28396; 28401; 28405; 28409; 28414; 28420; 28428;
 28436; 28440; 28451; 28460; 28474; 28478; 28486; 28494;
 28498; 28503; 28508; 28513; 28518; 28523; 28525; 28527;
 28529; 28531; 28532; 28534; 28536; 28538; 28540; 28542;
 28547; 28552; 28557; 28562; 28567; 28572; 28577; 28582;
 28587; 28592; 28594; 28596; 28598; 28600; 28602; 28604;
 28606; 28608; 28610; 28611; 28612; 28613; 28615; 28617;
 28619; 28621; 28623; 28624; 28625; 28626; 28627; 28628;
 28629; 28631; 28632; 28633; 28634; 28635; 28636; 28637;
 28638; 28639; 28640; 28641; 28642; 28643; 28644; 28645;
 28646; 28647; 28648; 28649; 28650; 28651; 28652; 28653;
 28654; 28655; 28656; 28657; 28658; 28659; 28660; 28661;
 28662; 28663; 28664; 28665; 28666; 28667; 28668; 28669;
 28670; 28671; 28672; 28673; 28674; 28675; 28676; 28677;
 28678; 28679; 28680; 28681; 28682; 28683; 28684; 28685;
 28686; 28687; 28688; 28689; 28690; 28691; 28692; 28693;
 28694; 28695; 28696; 28697; 28698; 28699; 28700; 28701;
 28702; 28703; 28704; 28705; 28706; 28707; 28708; 28709;
 28710; 28711; 28712; 28713; 28714; 28715; 28716; 28717;
 28718; 28719; 28720; 56996; 63537; 63538; 63539; 63566;
 63567; 63568; 63569; 63527; 63528; 63529; 56986; 56987;
 56988; 63530; 63531; 63532; 63570; 63571; 63572; 63573;
 63574; 63520; 63521; 63522; 55775; 55776; 55777; 55778;
 63523; 63524; 63525; 63575; 63576; 63577; 63578; 63579;
 19931; 19717; 19771; 19772; 19715; 19774; 19775; 19776;
 19762; 19778; 19779; 19780; 19756; 19782; 19783; 19784;
 19684; 19786; 19787; 19788; 19723; 19790; 19791; 19792;
 19680; 19794; 19795; 19796; 19686; 19798; 19799; 19800;
 19736; 19802; 19803; 19804; 19730; 19806; 19807; 19808;
 19716; 19810; 19811; 19812; 19814; 19815; 19816; 19587;
 19707; 19586; 19708; 19709; 19585; 19710; 19711; 19584;
 19702; 19583; 19703; 19704; 19582; 19705; 19706; 19712;
 19581; 19696; 19580; 19697; 19698; 19579; 19699; 19700;
 19578; 19691; 19577; 19692; 19693; 19576; 19694; 19695;
 19701; 19713; 19818; 19819; 19820; 19644; 19822; 19823;
 19824; 19728; 19826; 19827; 19828; 19726; 19830; 19831;
 19832; 19667; 19834; 19835; 19836; 19766; 19838; 19839;
 19840; 19690; 19842; 19843; 19844; 19722; 19846; 19847;
 19848; 19720; 19850; 19851; 19852; 19665; 19854; 19855;
 19856; 19760; 19858; 19859; 19860; 19746; 19747; 19744;
 19745; 19748; 19741; 19742; 19739; 19740; 19743; 19749;
 19750; 19862; 19863; 19864; 19669; 19866; 19867; 19868;
 19758; 19870; 19871; 19872; 19724; 19874; 19875; 19876;
 19764; 19878; 19879; 19880; 19718; 19882; 19883; 19884;
 19754; 19886; 19887; 19888; 19732; 19890; 19891; 19892;
 19719; 19894; 19895; 19896; 19734; 19898; 19899; 19900;
 19738; 19902; 19903; 19904; 19682; 19906; 19907; 19908;
 19752; 19910; 19911; 19912; 19688; 19914; 19915; 19916;
 19917; 19918; 19919; 19932; 19937; 19920; 19921; 19933;
 19938; 19768; 19769; 19934; 19939; 19922; 19935; 19940;
 19923; 19924; 19936; 19941; 19942; 19731; 20215; 20216;
 20217; 20218; 54792; 74658; 74659; 74660; 74662; 74661;
 74663; 74664; 74665; 74703; 74704; 74697; 74698; 74699;
 74700; 74701; 74702; 74705; 74706; 74707; 74708; 74709;
 74690; 74691; 74692; 74693; 74694; 74695; 74710; 74711;
 74712; 74713; 74714; 74683; 74684; 74685; 74686; 74687;
 74688; 74715; 74716; 74717; 74718; 74676; 74677; 74678;
 74679; 74680; 74681; 74719; 74720; 74721; 74722; 74723;
 74669; 74670; 74671; 74672; 74673; 74674; 74724; 74725;
 74726; 74727; 74728; 19683; 20001; 20002; 20003; 20004;
 54971; 68022; 68023; 68024; 68026; 68025; 68027; 68028;
 68029; 68067; 68068; 68061; 68062; 68063; 68064; 68065;
 68066; 68069; 68070; 68071; 68072; 68073; 68054; 68055;
 68056; 68057; 68058; 68059; 68074; 68075; 68076; 68077;
 68078; 68047; 68048; 68049; 68050; 68051; 68052; 68079;
 68080; 68081; 68082; 68040; 68041; 68042; 68043; 68044;
 68045; 68083; 68084; 68085; 68086; 68087; 68033; 68034;
 68035; 68036; 68037; 68038; 68088; 68089; 68090; 68091;
 68092; 19751; 20243; 20244; 20245; 20246; 54969; 68099;
 68100; 68101; 68103; 68102; 68104; 68105; 68106; 68144;
 68145; 68138; 68139; 68140; 68141; 68142; 68143; 68146;
 68147; 68148; 68149; 68150; 68131; 68132; 68133; 68134;
 68135; 68136; 68151; 68152; 68153; 68154; 68155; 68124;
 68125; 68126; 68127; 68128; 68129; 68156; 68157; 68158;
 68159; 68117; 68118; 68119; 68120; 68121; 68122; 68160;
 68161; 68162; 68163; 68164; 68110; 68111; 68112; 68113;
 68114; 68115; 68165; 68166; 68167; 68168; 68169; 19753;
 20208; 20209; 20210; 20211; 22063; 22589; 23235; 93612;
 94239; 92761; 93082; 92425; 91057; 55100; 63556; 63561;
 63566; 63570; 63575; 63580; 63581; 63582; 88557; 90508;
 91921; 89452; 89453; 89454; 92114; 89155; 20219; 22476;
 22803; 23449; 93826; 94453; 92975; 93296; 92639; 91271;
 54792; 74705; 74710; 74715; 74719; 74724; 74729; 74730;
 74731; 88771; 90722; 91993; 90094; 90095; 90096; 92328;
 89369; 20005; 22076; 22598; 23244; 93621; 94248; 92770;
 93091; 92434; 91066; 54971; 68069; 68074; 68079; 68083;
 68088; 68093; 68094; 68095; 88566; 90517; 92001; 89479;
 89480; 89481; 92123; 89164; 20247; 22077; 22599; 23245;
 93622; 94249; 92771; 93092; 92435; 91067; 54969; 68146;
 68151; 68156; 68160; 68165; 68170; 68171; 68172; 88567;
 90518; 92005; 89482; 89483; 89484; 92124; 89165; 20212].
Definition statements := type_slice ++ CSRPortCones.CSRPortCones.mscratch_slice ++ CSRPortCones.CSRPortCones.sscratch_slice ++ CSRPortCones.CSRPortCones.pmpcfg0_slice ++ CSRPortCones.CSRPortCones.pmpcfg1_slice.
Definition reg_widths : seq (VarOrder.T * nat) :=
 map (fun i => (i, 64)) regs.
Definition required := reg_widths ++ CSRPortCones.CSRPortCones.mscratch_widths ++ CSRPortCones.CSRPortCones.sscratch_widths ++ CSRPortCones.CSRPortCones.pmpcfg0_widths ++ CSRPortCones.CSRPortCones.pmpcfg1_widths.
Definition initial := LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts.
Definition supported st := match st with
 | Snode _ _ => true | Sfcnct v _ => ~~ (v \in LoCircuit.LoCircuit.reg_ids lo_module_0_stmts)
 | _ => false end.
Lemma type_ready : CSRTypePath.CSRTypePath.ready leaves type_slice = true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_verified : let te := CSRTypePath.CSRTypePath.infer initial type_slice in
 all (fun kv => TE.vtyp kv.1 te == Fuint kv.2) required = true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_available : let ids := CSRTypePath.CSRTypePath.outputs leaves type_slice in
 all (fun kv => kv.1 \in ids) required = true.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_positions : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = statements.
Proof. vm_compute. reflexivity. Qed.
Lemma actual_bounds : let n := size lo_module_0_stmts in all (fun i => i < n) positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma support : all supported statements = true.
Proof. vm_compute. reflexivity. Qed.
Definition frames (p:seq LoCircuit.LoCircuit.stmt) :=
 all (fun i => all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside i) p) leaves &&
 all (fun i => all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets i) p) regs.
Lemma frame_checked : frames nut_pending = true.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. reflexivity. Qed.
End CSRPortCertificate.
