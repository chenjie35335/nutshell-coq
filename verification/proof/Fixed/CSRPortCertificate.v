From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import X0ConnectionEquations.
From NutFixed Require Import CSRTypePath CSRPortCones UpdatedStatic.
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
 (12160%num); (12559%num); (12560%num); (12573%num); (76039%num); (76130%num); (76334%num); (76335%num);
 (76344%num); (76549%num); (76551%num); (76553%num); (76555%num); (76557%num); (76559%num); (76561%num);
 (76562%num); (76563%num); (76564%num); (76565%num); (76567%num); (76568%num); (76569%num); (76571%num);
 (76573%num); (76575%num); (76577%num); (76579%num); (76581%num); (76583%num); (76585%num); (76589%num);
 (76591%num); (76593%num); (76595%num); (76597%num); (76598%num); (76599%num); (76601%num); (76603%num);
 (76605%num); (76607%num); (76609%num); (76652%num); (76654%num); (76656%num)].
Definition regs : seq VarOrder.T := [::
 (76597%num); (76598%num); (76567%num); (76568%num); (76563%num); (76564%num); (76561%num); (76562%num);
 (11505%num); (11077%num); (11487%num); (11485%num)].
Definition type_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_55118; lo_module_0_stmt_63527; lo_module_0_stmt_63528; lo_module_0_stmt_63529; lo_module_0_stmt_26415; lo_module_0_stmt_26416; lo_module_0_stmt_26417; lo_module_0_stmt_26418;
 lo_module_0_stmt_26419; lo_module_0_stmt_26420; lo_module_0_stmt_26421; lo_module_0_stmt_26422; lo_module_0_stmt_26423; lo_module_0_stmt_26424; lo_module_0_stmt_26425; lo_module_0_stmt_26426;
 lo_module_0_stmt_26427; lo_module_0_stmt_26428; lo_module_0_stmt_26429; lo_module_0_stmt_26430; lo_module_0_stmt_26431; lo_module_0_stmt_26432; lo_module_0_stmt_26433; lo_module_0_stmt_26434;
 lo_module_0_stmt_26435; lo_module_0_stmt_26436; lo_module_0_stmt_26437; lo_module_0_stmt_26438; lo_module_0_stmt_26439; lo_module_0_stmt_26440; lo_module_0_stmt_26441; lo_module_0_stmt_26442;
 lo_module_0_stmt_26443; lo_module_0_stmt_26444; lo_module_0_stmt_26445; lo_module_0_stmt_26446; lo_module_0_stmt_28727; lo_module_0_stmt_28728; lo_module_0_stmt_28729; lo_module_0_stmt_28730;
 lo_module_0_stmt_28731; lo_module_0_stmt_28732; lo_module_0_stmt_28733; lo_module_0_stmt_28734; lo_module_0_stmt_28735; lo_module_0_stmt_28736; lo_module_0_stmt_28737; lo_module_0_stmt_28738;
 lo_module_0_stmt_28739; lo_module_0_stmt_28740; lo_module_0_stmt_28741; lo_module_0_stmt_28742; lo_module_0_stmt_28743; lo_module_0_stmt_28744; lo_module_0_stmt_28745; lo_module_0_stmt_28746;
 lo_module_0_stmt_28747; lo_module_0_stmt_28748; lo_module_0_stmt_28749; lo_module_0_stmt_28750; lo_module_0_stmt_28751; lo_module_0_stmt_28752; lo_module_0_stmt_28753; lo_module_0_stmt_28754;
 lo_module_0_stmt_28755; lo_module_0_stmt_28756; lo_module_0_stmt_28757; lo_module_0_stmt_28758; lo_module_0_stmt_63531; lo_module_0_stmt_63530; lo_module_0_stmt_63532; lo_module_0_stmt_63533;
 lo_module_0_stmt_63534; lo_module_0_stmt_63572; lo_module_0_stmt_63573; lo_module_0_stmt_63566; lo_module_0_stmt_63567; lo_module_0_stmt_63568; lo_module_0_stmt_59433; lo_module_0_stmt_59434;
 lo_module_0_stmt_59435; lo_module_0_stmt_63569; lo_module_0_stmt_63570; lo_module_0_stmt_63571; lo_module_0_stmt_63574; lo_module_0_stmt_63575; lo_module_0_stmt_63576; lo_module_0_stmt_63577;
 lo_module_0_stmt_63578; lo_module_0_stmt_63559; lo_module_0_stmt_63560; lo_module_0_stmt_63561; lo_module_0_stmt_58222; lo_module_0_stmt_58223; lo_module_0_stmt_58224; lo_module_0_stmt_58225;
 lo_module_0_stmt_63562; lo_module_0_stmt_63563; lo_module_0_stmt_63564; lo_module_0_stmt_63579; lo_module_0_stmt_63580; lo_module_0_stmt_63581; lo_module_0_stmt_63582; lo_module_0_stmt_63583;
 lo_module_0_stmt_63552; lo_module_0_stmt_63553; lo_module_0_stmt_63554; lo_module_0_stmt_28322; lo_module_0_stmt_28324; lo_module_0_stmt_28326; lo_module_0_stmt_28328; lo_module_0_stmt_28330;
 lo_module_0_stmt_28332; lo_module_0_stmt_28334; lo_module_0_stmt_28336; lo_module_0_stmt_28338; lo_module_0_stmt_28340; lo_module_0_stmt_28342; lo_module_0_stmt_28347; lo_module_0_stmt_28352;
 lo_module_0_stmt_28357; lo_module_0_stmt_28362; lo_module_0_stmt_28367; lo_module_0_stmt_28372; lo_module_0_stmt_28377; lo_module_0_stmt_28382; lo_module_0_stmt_28387; lo_module_0_stmt_28392;
 lo_module_0_stmt_28397; lo_module_0_stmt_28402; lo_module_0_stmt_28407; lo_module_0_stmt_28411; lo_module_0_stmt_28415; lo_module_0_stmt_28420; lo_module_0_stmt_28426; lo_module_0_stmt_28434;
 lo_module_0_stmt_28442; lo_module_0_stmt_28446; lo_module_0_stmt_28457; lo_module_0_stmt_28466; lo_module_0_stmt_28480; lo_module_0_stmt_28484; lo_module_0_stmt_28492; lo_module_0_stmt_28500;
 lo_module_0_stmt_28504; lo_module_0_stmt_28509; lo_module_0_stmt_28514; lo_module_0_stmt_28519; lo_module_0_stmt_28524; lo_module_0_stmt_28529; lo_module_0_stmt_28531; lo_module_0_stmt_28533;
 lo_module_0_stmt_28535; lo_module_0_stmt_28537; lo_module_0_stmt_28538; lo_module_0_stmt_28540; lo_module_0_stmt_28542; lo_module_0_stmt_28544; lo_module_0_stmt_28546; lo_module_0_stmt_28548;
 lo_module_0_stmt_28553; lo_module_0_stmt_28558; lo_module_0_stmt_28563; lo_module_0_stmt_28568; lo_module_0_stmt_28573; lo_module_0_stmt_28578; lo_module_0_stmt_28583; lo_module_0_stmt_28588;
 lo_module_0_stmt_28593; lo_module_0_stmt_28598; lo_module_0_stmt_28600; lo_module_0_stmt_28602; lo_module_0_stmt_28604; lo_module_0_stmt_28606; lo_module_0_stmt_28608; lo_module_0_stmt_28610;
 lo_module_0_stmt_28612; lo_module_0_stmt_28614; lo_module_0_stmt_28616; lo_module_0_stmt_28617; lo_module_0_stmt_28618; lo_module_0_stmt_28619; lo_module_0_stmt_28621; lo_module_0_stmt_28623;
 lo_module_0_stmt_28625; lo_module_0_stmt_28627; lo_module_0_stmt_28629; lo_module_0_stmt_28630; lo_module_0_stmt_28631; lo_module_0_stmt_28632; lo_module_0_stmt_28633; lo_module_0_stmt_28634;
 lo_module_0_stmt_28635; lo_module_0_stmt_28637; lo_module_0_stmt_28638; lo_module_0_stmt_28639; lo_module_0_stmt_28640; lo_module_0_stmt_28641; lo_module_0_stmt_28642; lo_module_0_stmt_28643;
 lo_module_0_stmt_28644; lo_module_0_stmt_28645; lo_module_0_stmt_28646; lo_module_0_stmt_28647; lo_module_0_stmt_28648; lo_module_0_stmt_28649; lo_module_0_stmt_28650; lo_module_0_stmt_28651;
 lo_module_0_stmt_28652; lo_module_0_stmt_28653; lo_module_0_stmt_28654; lo_module_0_stmt_28655; lo_module_0_stmt_28656; lo_module_0_stmt_28657; lo_module_0_stmt_28658; lo_module_0_stmt_28659;
 lo_module_0_stmt_28660; lo_module_0_stmt_28661; lo_module_0_stmt_28662; lo_module_0_stmt_28663; lo_module_0_stmt_28664; lo_module_0_stmt_28665; lo_module_0_stmt_28666; lo_module_0_stmt_28667;
 lo_module_0_stmt_28668; lo_module_0_stmt_28669; lo_module_0_stmt_28670; lo_module_0_stmt_28671; lo_module_0_stmt_28672; lo_module_0_stmt_28673; lo_module_0_stmt_28674; lo_module_0_stmt_28675;
 lo_module_0_stmt_28676; lo_module_0_stmt_28677; lo_module_0_stmt_28678; lo_module_0_stmt_28679; lo_module_0_stmt_28680; lo_module_0_stmt_28681; lo_module_0_stmt_28682; lo_module_0_stmt_28683;
 lo_module_0_stmt_28684; lo_module_0_stmt_28685; lo_module_0_stmt_28686; lo_module_0_stmt_28687; lo_module_0_stmt_28688; lo_module_0_stmt_28689; lo_module_0_stmt_28690; lo_module_0_stmt_28691;
 lo_module_0_stmt_28692; lo_module_0_stmt_28693; lo_module_0_stmt_28694; lo_module_0_stmt_28695; lo_module_0_stmt_28696; lo_module_0_stmt_28697; lo_module_0_stmt_28698; lo_module_0_stmt_28699;
 lo_module_0_stmt_28700; lo_module_0_stmt_28701; lo_module_0_stmt_28702; lo_module_0_stmt_28703; lo_module_0_stmt_28704; lo_module_0_stmt_28705; lo_module_0_stmt_28706; lo_module_0_stmt_28707;
 lo_module_0_stmt_28708; lo_module_0_stmt_28709; lo_module_0_stmt_28710; lo_module_0_stmt_28711; lo_module_0_stmt_28712; lo_module_0_stmt_28713; lo_module_0_stmt_28714; lo_module_0_stmt_28715;
 lo_module_0_stmt_28716; lo_module_0_stmt_28717; lo_module_0_stmt_28718; lo_module_0_stmt_28719; lo_module_0_stmt_28720; lo_module_0_stmt_28721; lo_module_0_stmt_28722; lo_module_0_stmt_28723;
 lo_module_0_stmt_28724; lo_module_0_stmt_28725; lo_module_0_stmt_28726; lo_module_0_stmt_57014; lo_module_0_stmt_63555; lo_module_0_stmt_63556; lo_module_0_stmt_63557; lo_module_0_stmt_63584;
 lo_module_0_stmt_63585; lo_module_0_stmt_63586; lo_module_0_stmt_63587; lo_module_0_stmt_63545; lo_module_0_stmt_63546; lo_module_0_stmt_63547; lo_module_0_stmt_57004; lo_module_0_stmt_57005;
 lo_module_0_stmt_57006; lo_module_0_stmt_63548; lo_module_0_stmt_63549; lo_module_0_stmt_63550; lo_module_0_stmt_63588; lo_module_0_stmt_63589; lo_module_0_stmt_63590; lo_module_0_stmt_63591;
 lo_module_0_stmt_63592; lo_module_0_stmt_63538; lo_module_0_stmt_63539; lo_module_0_stmt_63540; lo_module_0_stmt_55793; lo_module_0_stmt_55794; lo_module_0_stmt_55795; lo_module_0_stmt_55796;
 lo_module_0_stmt_63541; lo_module_0_stmt_63542; lo_module_0_stmt_63543; lo_module_0_stmt_63593; lo_module_0_stmt_63594; lo_module_0_stmt_63595; lo_module_0_stmt_63596; lo_module_0_stmt_63597;
 lo_module_0_stmt_19937; lo_module_0_stmt_19723; lo_module_0_stmt_19777; lo_module_0_stmt_19778; lo_module_0_stmt_19721; lo_module_0_stmt_19780; lo_module_0_stmt_19781; lo_module_0_stmt_19782;
 lo_module_0_stmt_19768; lo_module_0_stmt_19784; lo_module_0_stmt_19785; lo_module_0_stmt_19786; lo_module_0_stmt_19762; lo_module_0_stmt_19788; lo_module_0_stmt_19789; lo_module_0_stmt_19790;
 lo_module_0_stmt_19690; lo_module_0_stmt_19792; lo_module_0_stmt_19793; lo_module_0_stmt_19794; lo_module_0_stmt_19729; lo_module_0_stmt_19796; lo_module_0_stmt_19797; lo_module_0_stmt_19798;
 lo_module_0_stmt_19686; lo_module_0_stmt_19800; lo_module_0_stmt_19801; lo_module_0_stmt_19802; lo_module_0_stmt_19692; lo_module_0_stmt_19804; lo_module_0_stmt_19805; lo_module_0_stmt_19806;
 lo_module_0_stmt_19742; lo_module_0_stmt_19808; lo_module_0_stmt_19809; lo_module_0_stmt_19810; lo_module_0_stmt_19736; lo_module_0_stmt_19812; lo_module_0_stmt_19813; lo_module_0_stmt_19814;
 lo_module_0_stmt_19722; lo_module_0_stmt_19816; lo_module_0_stmt_19817; lo_module_0_stmt_19818; lo_module_0_stmt_19820; lo_module_0_stmt_19821; lo_module_0_stmt_19822; lo_module_0_stmt_19593;
 lo_module_0_stmt_19713; lo_module_0_stmt_19592; lo_module_0_stmt_19714; lo_module_0_stmt_19715; lo_module_0_stmt_19591; lo_module_0_stmt_19716; lo_module_0_stmt_19717; lo_module_0_stmt_19590;
 lo_module_0_stmt_19708; lo_module_0_stmt_19589; lo_module_0_stmt_19709; lo_module_0_stmt_19710; lo_module_0_stmt_19588; lo_module_0_stmt_19711; lo_module_0_stmt_19712; lo_module_0_stmt_19718;
 lo_module_0_stmt_19587; lo_module_0_stmt_19702; lo_module_0_stmt_19586; lo_module_0_stmt_19703; lo_module_0_stmt_19704; lo_module_0_stmt_19585; lo_module_0_stmt_19705; lo_module_0_stmt_19706;
 lo_module_0_stmt_19584; lo_module_0_stmt_19697; lo_module_0_stmt_19583; lo_module_0_stmt_19698; lo_module_0_stmt_19699; lo_module_0_stmt_19582; lo_module_0_stmt_19700; lo_module_0_stmt_19701;
 lo_module_0_stmt_19707; lo_module_0_stmt_19719; lo_module_0_stmt_19824; lo_module_0_stmt_19825; lo_module_0_stmt_19826; lo_module_0_stmt_19650; lo_module_0_stmt_19828; lo_module_0_stmt_19829;
 lo_module_0_stmt_19830; lo_module_0_stmt_19734; lo_module_0_stmt_19832; lo_module_0_stmt_19833; lo_module_0_stmt_19834; lo_module_0_stmt_19732; lo_module_0_stmt_19836; lo_module_0_stmt_19837;
 lo_module_0_stmt_19838; lo_module_0_stmt_19673; lo_module_0_stmt_19840; lo_module_0_stmt_19841; lo_module_0_stmt_19842; lo_module_0_stmt_19772; lo_module_0_stmt_19844; lo_module_0_stmt_19845;
 lo_module_0_stmt_19846; lo_module_0_stmt_19696; lo_module_0_stmt_19848; lo_module_0_stmt_19849; lo_module_0_stmt_19850; lo_module_0_stmt_19728; lo_module_0_stmt_19852; lo_module_0_stmt_19853;
 lo_module_0_stmt_19854; lo_module_0_stmt_19726; lo_module_0_stmt_19856; lo_module_0_stmt_19857; lo_module_0_stmt_19858; lo_module_0_stmt_19671; lo_module_0_stmt_19860; lo_module_0_stmt_19861;
 lo_module_0_stmt_19862; lo_module_0_stmt_19766; lo_module_0_stmt_19864; lo_module_0_stmt_19865; lo_module_0_stmt_19866; lo_module_0_stmt_19752; lo_module_0_stmt_19753; lo_module_0_stmt_19750;
 lo_module_0_stmt_19751; lo_module_0_stmt_19754; lo_module_0_stmt_19747; lo_module_0_stmt_19748; lo_module_0_stmt_19745; lo_module_0_stmt_19746; lo_module_0_stmt_19749; lo_module_0_stmt_19755;
 lo_module_0_stmt_19756; lo_module_0_stmt_19868; lo_module_0_stmt_19869; lo_module_0_stmt_19870; lo_module_0_stmt_19675; lo_module_0_stmt_19872; lo_module_0_stmt_19873; lo_module_0_stmt_19874;
 lo_module_0_stmt_19764; lo_module_0_stmt_19876; lo_module_0_stmt_19877; lo_module_0_stmt_19878; lo_module_0_stmt_19730; lo_module_0_stmt_19880; lo_module_0_stmt_19881; lo_module_0_stmt_19882;
 lo_module_0_stmt_19770; lo_module_0_stmt_19884; lo_module_0_stmt_19885; lo_module_0_stmt_19886; lo_module_0_stmt_19724; lo_module_0_stmt_19888; lo_module_0_stmt_19889; lo_module_0_stmt_19890;
 lo_module_0_stmt_19760; lo_module_0_stmt_19892; lo_module_0_stmt_19893; lo_module_0_stmt_19894; lo_module_0_stmt_19738; lo_module_0_stmt_19896; lo_module_0_stmt_19897; lo_module_0_stmt_19898;
 lo_module_0_stmt_19725; lo_module_0_stmt_19900; lo_module_0_stmt_19901; lo_module_0_stmt_19902; lo_module_0_stmt_19740; lo_module_0_stmt_19904; lo_module_0_stmt_19905; lo_module_0_stmt_19906;
 lo_module_0_stmt_19744; lo_module_0_stmt_19908; lo_module_0_stmt_19909; lo_module_0_stmt_19910; lo_module_0_stmt_19688; lo_module_0_stmt_19912; lo_module_0_stmt_19913; lo_module_0_stmt_19914;
 lo_module_0_stmt_19758; lo_module_0_stmt_19916; lo_module_0_stmt_19917; lo_module_0_stmt_19918; lo_module_0_stmt_19694; lo_module_0_stmt_19920; lo_module_0_stmt_19921; lo_module_0_stmt_19922;
 lo_module_0_stmt_19923; lo_module_0_stmt_19924; lo_module_0_stmt_19925; lo_module_0_stmt_19938; lo_module_0_stmt_19943; lo_module_0_stmt_19926; lo_module_0_stmt_19927; lo_module_0_stmt_19939;
 lo_module_0_stmt_19944; lo_module_0_stmt_19774; lo_module_0_stmt_19775; lo_module_0_stmt_19940; lo_module_0_stmt_19945; lo_module_0_stmt_19928; lo_module_0_stmt_19941; lo_module_0_stmt_19946;
 lo_module_0_stmt_19929; lo_module_0_stmt_19930; lo_module_0_stmt_19942; lo_module_0_stmt_19947; lo_module_0_stmt_19948; lo_module_0_stmt_19737; lo_module_0_stmt_20221; lo_module_0_stmt_20222;
 lo_module_0_stmt_20223; lo_module_0_stmt_20224; lo_module_0_stmt_54810; lo_module_0_stmt_74676; lo_module_0_stmt_74677; lo_module_0_stmt_74678; lo_module_0_stmt_74680; lo_module_0_stmt_74679;
 lo_module_0_stmt_74681; lo_module_0_stmt_74682; lo_module_0_stmt_74683; lo_module_0_stmt_74721; lo_module_0_stmt_74722; lo_module_0_stmt_74715; lo_module_0_stmt_74716; lo_module_0_stmt_74717;
 lo_module_0_stmt_74718; lo_module_0_stmt_74719; lo_module_0_stmt_74720; lo_module_0_stmt_74723; lo_module_0_stmt_74724; lo_module_0_stmt_74725; lo_module_0_stmt_74726; lo_module_0_stmt_74727;
 lo_module_0_stmt_74708; lo_module_0_stmt_74709; lo_module_0_stmt_74710; lo_module_0_stmt_74711; lo_module_0_stmt_74712; lo_module_0_stmt_74713; lo_module_0_stmt_74728; lo_module_0_stmt_74729;
 lo_module_0_stmt_74730; lo_module_0_stmt_74731; lo_module_0_stmt_74732; lo_module_0_stmt_74701; lo_module_0_stmt_74702; lo_module_0_stmt_74703; lo_module_0_stmt_74704; lo_module_0_stmt_74705;
 lo_module_0_stmt_74706; lo_module_0_stmt_74733; lo_module_0_stmt_74734; lo_module_0_stmt_74735; lo_module_0_stmt_74736; lo_module_0_stmt_74694; lo_module_0_stmt_74695; lo_module_0_stmt_74696;
 lo_module_0_stmt_74697; lo_module_0_stmt_74698; lo_module_0_stmt_74699; lo_module_0_stmt_74737; lo_module_0_stmt_74738; lo_module_0_stmt_74739; lo_module_0_stmt_74740; lo_module_0_stmt_74741;
 lo_module_0_stmt_74687; lo_module_0_stmt_74688; lo_module_0_stmt_74689; lo_module_0_stmt_74690; lo_module_0_stmt_74691; lo_module_0_stmt_74692; lo_module_0_stmt_74742; lo_module_0_stmt_74743;
 lo_module_0_stmt_74744; lo_module_0_stmt_74745; lo_module_0_stmt_74746; lo_module_0_stmt_19689; lo_module_0_stmt_20007; lo_module_0_stmt_20008; lo_module_0_stmt_20009; lo_module_0_stmt_20010;
 lo_module_0_stmt_54989; lo_module_0_stmt_68040; lo_module_0_stmt_68041; lo_module_0_stmt_68042; lo_module_0_stmt_68044; lo_module_0_stmt_68043; lo_module_0_stmt_68045; lo_module_0_stmt_68046;
 lo_module_0_stmt_68047; lo_module_0_stmt_68085; lo_module_0_stmt_68086; lo_module_0_stmt_68079; lo_module_0_stmt_68080; lo_module_0_stmt_68081; lo_module_0_stmt_68082; lo_module_0_stmt_68083;
 lo_module_0_stmt_68084; lo_module_0_stmt_68087; lo_module_0_stmt_68088; lo_module_0_stmt_68089; lo_module_0_stmt_68090; lo_module_0_stmt_68091; lo_module_0_stmt_68072; lo_module_0_stmt_68073;
 lo_module_0_stmt_68074; lo_module_0_stmt_68075; lo_module_0_stmt_68076; lo_module_0_stmt_68077; lo_module_0_stmt_68092; lo_module_0_stmt_68093; lo_module_0_stmt_68094; lo_module_0_stmt_68095;
 lo_module_0_stmt_68096; lo_module_0_stmt_68065; lo_module_0_stmt_68066; lo_module_0_stmt_68067; lo_module_0_stmt_68068; lo_module_0_stmt_68069; lo_module_0_stmt_68070; lo_module_0_stmt_68097;
 lo_module_0_stmt_68098; lo_module_0_stmt_68099; lo_module_0_stmt_68100; lo_module_0_stmt_68058; lo_module_0_stmt_68059; lo_module_0_stmt_68060; lo_module_0_stmt_68061; lo_module_0_stmt_68062;
 lo_module_0_stmt_68063; lo_module_0_stmt_68101; lo_module_0_stmt_68102; lo_module_0_stmt_68103; lo_module_0_stmt_68104; lo_module_0_stmt_68105; lo_module_0_stmt_68051; lo_module_0_stmt_68052;
 lo_module_0_stmt_68053; lo_module_0_stmt_68054; lo_module_0_stmt_68055; lo_module_0_stmt_68056; lo_module_0_stmt_68106; lo_module_0_stmt_68107; lo_module_0_stmt_68108; lo_module_0_stmt_68109;
 lo_module_0_stmt_68110; lo_module_0_stmt_19757; lo_module_0_stmt_20249; lo_module_0_stmt_20250; lo_module_0_stmt_20251; lo_module_0_stmt_20252; lo_module_0_stmt_54987; lo_module_0_stmt_68117;
 lo_module_0_stmt_68118; lo_module_0_stmt_68119; lo_module_0_stmt_68121; lo_module_0_stmt_68120; lo_module_0_stmt_68122; lo_module_0_stmt_68123; lo_module_0_stmt_68124; lo_module_0_stmt_68162;
 lo_module_0_stmt_68163; lo_module_0_stmt_68156; lo_module_0_stmt_68157; lo_module_0_stmt_68158; lo_module_0_stmt_68159; lo_module_0_stmt_68160; lo_module_0_stmt_68161; lo_module_0_stmt_68164;
 lo_module_0_stmt_68165; lo_module_0_stmt_68166; lo_module_0_stmt_68167; lo_module_0_stmt_68168; lo_module_0_stmt_68149; lo_module_0_stmt_68150; lo_module_0_stmt_68151; lo_module_0_stmt_68152;
 lo_module_0_stmt_68153; lo_module_0_stmt_68154; lo_module_0_stmt_68169; lo_module_0_stmt_68170; lo_module_0_stmt_68171; lo_module_0_stmt_68172; lo_module_0_stmt_68173; lo_module_0_stmt_68142;
 lo_module_0_stmt_68143; lo_module_0_stmt_68144; lo_module_0_stmt_68145; lo_module_0_stmt_68146; lo_module_0_stmt_68147; lo_module_0_stmt_68174; lo_module_0_stmt_68175; lo_module_0_stmt_68176;
 lo_module_0_stmt_68177; lo_module_0_stmt_68135; lo_module_0_stmt_68136; lo_module_0_stmt_68137; lo_module_0_stmt_68138; lo_module_0_stmt_68139; lo_module_0_stmt_68140; lo_module_0_stmt_68178;
 lo_module_0_stmt_68179; lo_module_0_stmt_68180; lo_module_0_stmt_68181; lo_module_0_stmt_68182; lo_module_0_stmt_68128; lo_module_0_stmt_68129; lo_module_0_stmt_68130; lo_module_0_stmt_68131;
 lo_module_0_stmt_68132; lo_module_0_stmt_68133; lo_module_0_stmt_68183; lo_module_0_stmt_68184; lo_module_0_stmt_68185; lo_module_0_stmt_68186; lo_module_0_stmt_68187; lo_module_0_stmt_19759;
 lo_module_0_stmt_20214; lo_module_0_stmt_20215; lo_module_0_stmt_20216; lo_module_0_stmt_20217].
Definition positions : seq nat := [::
 55118; 63527; 63528; 63529; 26415; 26416; 26417; 26418;
 26419; 26420; 26421; 26422; 26423; 26424; 26425; 26426;
 26427; 26428; 26429; 26430; 26431; 26432; 26433; 26434;
 26435; 26436; 26437; 26438; 26439; 26440; 26441; 26442;
 26443; 26444; 26445; 26446; 28727; 28728; 28729; 28730;
 28731; 28732; 28733; 28734; 28735; 28736; 28737; 28738;
 28739; 28740; 28741; 28742; 28743; 28744; 28745; 28746;
 28747; 28748; 28749; 28750; 28751; 28752; 28753; 28754;
 28755; 28756; 28757; 28758; 63531; 63530; 63532; 63533;
 63534; 63572; 63573; 63566; 63567; 63568; 59433; 59434;
 59435; 63569; 63570; 63571; 63574; 63575; 63576; 63577;
 63578; 63559; 63560; 63561; 58222; 58223; 58224; 58225;
 63562; 63563; 63564; 63579; 63580; 63581; 63582; 63583;
 63552; 63553; 63554; 28322; 28324; 28326; 28328; 28330;
 28332; 28334; 28336; 28338; 28340; 28342; 28347; 28352;
 28357; 28362; 28367; 28372; 28377; 28382; 28387; 28392;
 28397; 28402; 28407; 28411; 28415; 28420; 28426; 28434;
 28442; 28446; 28457; 28466; 28480; 28484; 28492; 28500;
 28504; 28509; 28514; 28519; 28524; 28529; 28531; 28533;
 28535; 28537; 28538; 28540; 28542; 28544; 28546; 28548;
 28553; 28558; 28563; 28568; 28573; 28578; 28583; 28588;
 28593; 28598; 28600; 28602; 28604; 28606; 28608; 28610;
 28612; 28614; 28616; 28617; 28618; 28619; 28621; 28623;
 28625; 28627; 28629; 28630; 28631; 28632; 28633; 28634;
 28635; 28637; 28638; 28639; 28640; 28641; 28642; 28643;
 28644; 28645; 28646; 28647; 28648; 28649; 28650; 28651;
 28652; 28653; 28654; 28655; 28656; 28657; 28658; 28659;
 28660; 28661; 28662; 28663; 28664; 28665; 28666; 28667;
 28668; 28669; 28670; 28671; 28672; 28673; 28674; 28675;
 28676; 28677; 28678; 28679; 28680; 28681; 28682; 28683;
 28684; 28685; 28686; 28687; 28688; 28689; 28690; 28691;
 28692; 28693; 28694; 28695; 28696; 28697; 28698; 28699;
 28700; 28701; 28702; 28703; 28704; 28705; 28706; 28707;
 28708; 28709; 28710; 28711; 28712; 28713; 28714; 28715;
 28716; 28717; 28718; 28719; 28720; 28721; 28722; 28723;
 28724; 28725; 28726; 57014; 63555; 63556; 63557; 63584;
 63585; 63586; 63587; 63545; 63546; 63547; 57004; 57005;
 57006; 63548; 63549; 63550; 63588; 63589; 63590; 63591;
 63592; 63538; 63539; 63540; 55793; 55794; 55795; 55796;
 63541; 63542; 63543; 63593; 63594; 63595; 63596; 63597;
 19937; 19723; 19777; 19778; 19721; 19780; 19781; 19782;
 19768; 19784; 19785; 19786; 19762; 19788; 19789; 19790;
 19690; 19792; 19793; 19794; 19729; 19796; 19797; 19798;
 19686; 19800; 19801; 19802; 19692; 19804; 19805; 19806;
 19742; 19808; 19809; 19810; 19736; 19812; 19813; 19814;
 19722; 19816; 19817; 19818; 19820; 19821; 19822; 19593;
 19713; 19592; 19714; 19715; 19591; 19716; 19717; 19590;
 19708; 19589; 19709; 19710; 19588; 19711; 19712; 19718;
 19587; 19702; 19586; 19703; 19704; 19585; 19705; 19706;
 19584; 19697; 19583; 19698; 19699; 19582; 19700; 19701;
 19707; 19719; 19824; 19825; 19826; 19650; 19828; 19829;
 19830; 19734; 19832; 19833; 19834; 19732; 19836; 19837;
 19838; 19673; 19840; 19841; 19842; 19772; 19844; 19845;
 19846; 19696; 19848; 19849; 19850; 19728; 19852; 19853;
 19854; 19726; 19856; 19857; 19858; 19671; 19860; 19861;
 19862; 19766; 19864; 19865; 19866; 19752; 19753; 19750;
 19751; 19754; 19747; 19748; 19745; 19746; 19749; 19755;
 19756; 19868; 19869; 19870; 19675; 19872; 19873; 19874;
 19764; 19876; 19877; 19878; 19730; 19880; 19881; 19882;
 19770; 19884; 19885; 19886; 19724; 19888; 19889; 19890;
 19760; 19892; 19893; 19894; 19738; 19896; 19897; 19898;
 19725; 19900; 19901; 19902; 19740; 19904; 19905; 19906;
 19744; 19908; 19909; 19910; 19688; 19912; 19913; 19914;
 19758; 19916; 19917; 19918; 19694; 19920; 19921; 19922;
 19923; 19924; 19925; 19938; 19943; 19926; 19927; 19939;
 19944; 19774; 19775; 19940; 19945; 19928; 19941; 19946;
 19929; 19930; 19942; 19947; 19948; 19737; 20221; 20222;
 20223; 20224; 54810; 74676; 74677; 74678; 74680; 74679;
 74681; 74682; 74683; 74721; 74722; 74715; 74716; 74717;
 74718; 74719; 74720; 74723; 74724; 74725; 74726; 74727;
 74708; 74709; 74710; 74711; 74712; 74713; 74728; 74729;
 74730; 74731; 74732; 74701; 74702; 74703; 74704; 74705;
 74706; 74733; 74734; 74735; 74736; 74694; 74695; 74696;
 74697; 74698; 74699; 74737; 74738; 74739; 74740; 74741;
 74687; 74688; 74689; 74690; 74691; 74692; 74742; 74743;
 74744; 74745; 74746; 19689; 20007; 20008; 20009; 20010;
 54989; 68040; 68041; 68042; 68044; 68043; 68045; 68046;
 68047; 68085; 68086; 68079; 68080; 68081; 68082; 68083;
 68084; 68087; 68088; 68089; 68090; 68091; 68072; 68073;
 68074; 68075; 68076; 68077; 68092; 68093; 68094; 68095;
 68096; 68065; 68066; 68067; 68068; 68069; 68070; 68097;
 68098; 68099; 68100; 68058; 68059; 68060; 68061; 68062;
 68063; 68101; 68102; 68103; 68104; 68105; 68051; 68052;
 68053; 68054; 68055; 68056; 68106; 68107; 68108; 68109;
 68110; 19757; 20249; 20250; 20251; 20252; 54987; 68117;
 68118; 68119; 68121; 68120; 68122; 68123; 68124; 68162;
 68163; 68156; 68157; 68158; 68159; 68160; 68161; 68164;
 68165; 68166; 68167; 68168; 68149; 68150; 68151; 68152;
 68153; 68154; 68169; 68170; 68171; 68172; 68173; 68142;
 68143; 68144; 68145; 68146; 68147; 68174; 68175; 68176;
 68177; 68135; 68136; 68137; 68138; 68139; 68140; 68178;
 68179; 68180; 68181; 68182; 68128; 68129; 68130; 68131;
 68132; 68133; 68183; 68184; 68185; 68186; 68187; 19759;
 20214; 20215; 20216; 20217; 22069; 22595; 23241; 93630;
 94257; 92779; 93100; 92443; 91075; 55118; 63574; 63579;
 63584; 63588; 63593; 63598; 63599; 63600; 88575; 90526;
 91939; 89470; 89471; 89472; 92132; 89173; 20225; 22482;
 22809; 23455; 93844; 94471; 92993; 93314; 92657; 91289;
 54810; 74723; 74728; 74733; 74737; 74742; 74747; 74748;
 74749; 88789; 90740; 92011; 90112; 90113; 90114; 92346;
 89387; 20011; 22082; 22604; 23250; 93639; 94266; 92788;
 93109; 92452; 91084; 54989; 68087; 68092; 68097; 68101;
 68106; 68111; 68112; 68113; 88584; 90535; 92019; 89497;
 89498; 89499; 92141; 89182; 20253; 22083; 22605; 23251;
 93640; 94267; 92789; 93110; 92453; 91085; 54987; 68164;
 68169; 68174; 68178; 68183; 68188; 68189; 68190; 88585;
 90536; 92023; 89500; 89501; 89502; 92142; 89183; 20218].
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
