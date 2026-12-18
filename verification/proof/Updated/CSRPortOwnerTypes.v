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
Module CSRPortOwnerTypes.
Import CheckerRows.CheckerRows.
Module T := CSRTypePath.CSRTypePath.
Definition leaves : seq VarOrder.T := [::
 (11610%num); (76029%num); (76025%num); (75980%num); (76646%num); (76027%num); (8367%num);
 (8409%num); (8351%num); (11611%num); (76026%num); (76593%num); (76553%num); (76541%num);
 (76547%num); (76555%num); (76579%num); (76561%num); (76559%num); (76569%num); (76581%num);
 (76595%num); (76573%num); (76587%num); (76583%num); (76642%num); (76537%num); (76557%num);
 (76597%num); (76644%num); (76543%num); (76640%num); (76545%num); (76577%num); (76539%num);
 (76591%num); (76549%num); (76585%num); (76589%num); (76571%num); (76567%num); (76565%num);
 (76551%num); (76563%num)].
Definition ss : seq C.stmt := [::
 lo_module_0_stmt_19956; lo_module_0_stmt_19957; lo_module_0_stmt_19767; lo_module_0_stmt_19958; lo_module_0_stmt_19946; lo_module_0_stmt_19947; lo_module_0_stmt_19948;
 lo_module_0_stmt_19952; lo_module_0_stmt_19953; lo_module_0_stmt_19954; lo_module_0_stmt_19955; lo_module_0_stmt_19959; lo_module_0_stmt_19960; lo_module_0_stmt_19961;
 lo_module_0_stmt_19962; lo_module_0_stmt_19963; lo_module_0_stmt_19964; lo_module_0_stmt_19970; lo_module_0_stmt_19971; lo_module_0_stmt_19972; lo_module_0_stmt_19965;
 lo_module_0_stmt_19966; lo_module_0_stmt_19967; lo_module_0_stmt_19968; lo_module_0_stmt_19969; lo_module_0_stmt_19973; lo_module_0_stmt_19974; lo_module_0_stmt_19975;
 lo_module_0_stmt_23007; lo_module_0_stmt_23008; lo_module_0_stmt_23009; lo_module_0_stmt_23010; lo_module_0_stmt_23036; lo_module_0_stmt_19976; lo_module_0_stmt_19977;
 lo_module_0_stmt_20332; lo_module_0_stmt_20333; lo_module_0_stmt_32794; lo_module_0_stmt_32795; lo_module_0_stmt_32796; lo_module_0_stmt_32797; lo_module_0_stmt_32798;
 lo_module_0_stmt_32799; lo_module_0_stmt_32800; lo_module_0_stmt_32801; lo_module_0_stmt_32802; lo_module_0_stmt_32803; lo_module_0_stmt_32804; lo_module_0_stmt_32805;
 lo_module_0_stmt_32806; lo_module_0_stmt_32807; lo_module_0_stmt_26476; lo_module_0_stmt_26479; lo_module_0_stmt_26482; lo_module_0_stmt_26485; lo_module_0_stmt_26488;
 lo_module_0_stmt_26491; lo_module_0_stmt_26494; lo_module_0_stmt_26497; lo_module_0_stmt_26500; lo_module_0_stmt_26503; lo_module_0_stmt_26506; lo_module_0_stmt_26509;
 lo_module_0_stmt_26512; lo_module_0_stmt_26515; lo_module_0_stmt_26518; lo_module_0_stmt_26521; lo_module_0_stmt_26524; lo_module_0_stmt_26527; lo_module_0_stmt_26530;
 lo_module_0_stmt_26533; lo_module_0_stmt_26536; lo_module_0_stmt_26539; lo_module_0_stmt_26542; lo_module_0_stmt_26545; lo_module_0_stmt_26548; lo_module_0_stmt_26551;
 lo_module_0_stmt_26554; lo_module_0_stmt_26557; lo_module_0_stmt_26560; lo_module_0_stmt_26563; lo_module_0_stmt_26566; lo_module_0_stmt_26569; lo_module_0_stmt_26572;
 lo_module_0_stmt_26575; lo_module_0_stmt_26578; lo_module_0_stmt_26579; lo_module_0_stmt_26580; lo_module_0_stmt_26581; lo_module_0_stmt_26582; lo_module_0_stmt_26583;
 lo_module_0_stmt_26584; lo_module_0_stmt_26585; lo_module_0_stmt_26586; lo_module_0_stmt_26587; lo_module_0_stmt_26588; lo_module_0_stmt_26589; lo_module_0_stmt_26590;
 lo_module_0_stmt_26591; lo_module_0_stmt_26592; lo_module_0_stmt_26593; lo_module_0_stmt_26594; lo_module_0_stmt_26595; lo_module_0_stmt_26596; lo_module_0_stmt_26597;
 lo_module_0_stmt_26598; lo_module_0_stmt_26599; lo_module_0_stmt_26600; lo_module_0_stmt_26601; lo_module_0_stmt_26602; lo_module_0_stmt_26603; lo_module_0_stmt_26604;
 lo_module_0_stmt_26605; lo_module_0_stmt_26606; lo_module_0_stmt_26607; lo_module_0_stmt_26608; lo_module_0_stmt_26609; lo_module_0_stmt_26610; lo_module_0_stmt_26611;
 lo_module_0_stmt_26612; lo_module_0_stmt_26613; lo_module_0_stmt_26614; lo_module_0_stmt_26615; lo_module_0_stmt_26301; lo_module_0_stmt_26302; lo_module_0_stmt_26303;
 lo_module_0_stmt_19931; lo_module_0_stmt_19717; lo_module_0_stmt_19771; lo_module_0_stmt_19772; lo_module_0_stmt_19715; lo_module_0_stmt_19774; lo_module_0_stmt_19775;
 lo_module_0_stmt_19776; lo_module_0_stmt_19762; lo_module_0_stmt_19778; lo_module_0_stmt_19779; lo_module_0_stmt_19780; lo_module_0_stmt_19756; lo_module_0_stmt_19782;
 lo_module_0_stmt_19783; lo_module_0_stmt_19784; lo_module_0_stmt_19684; lo_module_0_stmt_19786; lo_module_0_stmt_19787; lo_module_0_stmt_19788; lo_module_0_stmt_19723;
 lo_module_0_stmt_19790; lo_module_0_stmt_19791; lo_module_0_stmt_19792; lo_module_0_stmt_19680; lo_module_0_stmt_19794; lo_module_0_stmt_19795; lo_module_0_stmt_19796;
 lo_module_0_stmt_19686; lo_module_0_stmt_19798; lo_module_0_stmt_19799; lo_module_0_stmt_19800; lo_module_0_stmt_19736; lo_module_0_stmt_19802; lo_module_0_stmt_19803;
 lo_module_0_stmt_19804; lo_module_0_stmt_19730; lo_module_0_stmt_19806; lo_module_0_stmt_19807; lo_module_0_stmt_19808; lo_module_0_stmt_19716; lo_module_0_stmt_19810;
 lo_module_0_stmt_19811; lo_module_0_stmt_19812; lo_module_0_stmt_19814; lo_module_0_stmt_19815; lo_module_0_stmt_19816; lo_module_0_stmt_19587; lo_module_0_stmt_19707;
 lo_module_0_stmt_19586; lo_module_0_stmt_19708; lo_module_0_stmt_19709; lo_module_0_stmt_19585; lo_module_0_stmt_19710; lo_module_0_stmt_19711; lo_module_0_stmt_19584;
 lo_module_0_stmt_19702; lo_module_0_stmt_19583; lo_module_0_stmt_19703; lo_module_0_stmt_19704; lo_module_0_stmt_19582; lo_module_0_stmt_19705; lo_module_0_stmt_19706;
 lo_module_0_stmt_19712; lo_module_0_stmt_19581; lo_module_0_stmt_19696; lo_module_0_stmt_19580; lo_module_0_stmt_19697; lo_module_0_stmt_19698; lo_module_0_stmt_19579;
 lo_module_0_stmt_19699; lo_module_0_stmt_19700; lo_module_0_stmt_19578; lo_module_0_stmt_19691; lo_module_0_stmt_19577; lo_module_0_stmt_19692; lo_module_0_stmt_19693;
 lo_module_0_stmt_19576; lo_module_0_stmt_19694; lo_module_0_stmt_19695; lo_module_0_stmt_19701; lo_module_0_stmt_19713; lo_module_0_stmt_19818; lo_module_0_stmt_19819;
 lo_module_0_stmt_19820; lo_module_0_stmt_19644; lo_module_0_stmt_19822; lo_module_0_stmt_19823; lo_module_0_stmt_19824; lo_module_0_stmt_19728; lo_module_0_stmt_19826;
 lo_module_0_stmt_19827; lo_module_0_stmt_19828; lo_module_0_stmt_19726; lo_module_0_stmt_19830; lo_module_0_stmt_19831; lo_module_0_stmt_19832; lo_module_0_stmt_19667;
 lo_module_0_stmt_19834; lo_module_0_stmt_19835; lo_module_0_stmt_19836; lo_module_0_stmt_19766; lo_module_0_stmt_19838; lo_module_0_stmt_19839; lo_module_0_stmt_19840;
 lo_module_0_stmt_19690; lo_module_0_stmt_19842; lo_module_0_stmt_19843; lo_module_0_stmt_19844; lo_module_0_stmt_19722; lo_module_0_stmt_19846; lo_module_0_stmt_19847;
 lo_module_0_stmt_19848; lo_module_0_stmt_19720; lo_module_0_stmt_19850; lo_module_0_stmt_19851; lo_module_0_stmt_19852; lo_module_0_stmt_19665; lo_module_0_stmt_19854;
 lo_module_0_stmt_19855; lo_module_0_stmt_19856; lo_module_0_stmt_19760; lo_module_0_stmt_19858; lo_module_0_stmt_19859; lo_module_0_stmt_19860; lo_module_0_stmt_19746;
 lo_module_0_stmt_19747; lo_module_0_stmt_19744; lo_module_0_stmt_19745; lo_module_0_stmt_19748; lo_module_0_stmt_19741; lo_module_0_stmt_19742; lo_module_0_stmt_19739;
 lo_module_0_stmt_19740; lo_module_0_stmt_19743; lo_module_0_stmt_19749; lo_module_0_stmt_19750; lo_module_0_stmt_19862; lo_module_0_stmt_19863; lo_module_0_stmt_19864;
 lo_module_0_stmt_19669; lo_module_0_stmt_19866; lo_module_0_stmt_19867; lo_module_0_stmt_19868; lo_module_0_stmt_19758; lo_module_0_stmt_19870; lo_module_0_stmt_19871;
 lo_module_0_stmt_19872; lo_module_0_stmt_19724; lo_module_0_stmt_19874; lo_module_0_stmt_19875; lo_module_0_stmt_19876; lo_module_0_stmt_19764; lo_module_0_stmt_19878;
 lo_module_0_stmt_19879; lo_module_0_stmt_19880; lo_module_0_stmt_19718; lo_module_0_stmt_19882; lo_module_0_stmt_19883; lo_module_0_stmt_19884; lo_module_0_stmt_19754;
 lo_module_0_stmt_19886; lo_module_0_stmt_19887; lo_module_0_stmt_19888; lo_module_0_stmt_19732; lo_module_0_stmt_19890; lo_module_0_stmt_19891; lo_module_0_stmt_19892;
 lo_module_0_stmt_19719; lo_module_0_stmt_19894; lo_module_0_stmt_19895; lo_module_0_stmt_19896; lo_module_0_stmt_19734; lo_module_0_stmt_19898; lo_module_0_stmt_19899;
 lo_module_0_stmt_19900; lo_module_0_stmt_19738; lo_module_0_stmt_19902; lo_module_0_stmt_19903; lo_module_0_stmt_19904; lo_module_0_stmt_19682; lo_module_0_stmt_19906;
 lo_module_0_stmt_19907; lo_module_0_stmt_19908; lo_module_0_stmt_19752; lo_module_0_stmt_19910; lo_module_0_stmt_19911; lo_module_0_stmt_19912; lo_module_0_stmt_19688;
 lo_module_0_stmt_19914; lo_module_0_stmt_19915; lo_module_0_stmt_19916; lo_module_0_stmt_19917; lo_module_0_stmt_19918; lo_module_0_stmt_19919; lo_module_0_stmt_19932;
 lo_module_0_stmt_19937; lo_module_0_stmt_19920; lo_module_0_stmt_19921; lo_module_0_stmt_19933; lo_module_0_stmt_19938; lo_module_0_stmt_19768; lo_module_0_stmt_19769;
 lo_module_0_stmt_19934; lo_module_0_stmt_19939; lo_module_0_stmt_19922; lo_module_0_stmt_19935; lo_module_0_stmt_19940; lo_module_0_stmt_19923; lo_module_0_stmt_19924;
 lo_module_0_stmt_19936; lo_module_0_stmt_19941; lo_module_0_stmt_19942; lo_module_0_stmt_19949; lo_module_0_stmt_19943; lo_module_0_stmt_26618; lo_module_0_stmt_26619;
 lo_module_0_stmt_26622; lo_module_0_stmt_26623; lo_module_0_stmt_26626; lo_module_0_stmt_26627; lo_module_0_stmt_26630; lo_module_0_stmt_26631; lo_module_0_stmt_26634;
 lo_module_0_stmt_26635; lo_module_0_stmt_26638; lo_module_0_stmt_26639; lo_module_0_stmt_26642; lo_module_0_stmt_26643; lo_module_0_stmt_26646; lo_module_0_stmt_26647;
 lo_module_0_stmt_26650; lo_module_0_stmt_26651; lo_module_0_stmt_26654; lo_module_0_stmt_26655; lo_module_0_stmt_26658; lo_module_0_stmt_26659; lo_module_0_stmt_26678;
 lo_module_0_stmt_26665; lo_module_0_stmt_26666; lo_module_0_stmt_26667; lo_module_0_stmt_26668; lo_module_0_stmt_26669; lo_module_0_stmt_26670; lo_module_0_stmt_26671;
 lo_module_0_stmt_26672; lo_module_0_stmt_26673; lo_module_0_stmt_26674; lo_module_0_stmt_26675; lo_module_0_stmt_26679; lo_module_0_stmt_26680; lo_module_0_stmt_26681;
 lo_module_0_stmt_26682; lo_module_0_stmt_26683; lo_module_0_stmt_26684; lo_module_0_stmt_26685; lo_module_0_stmt_26686; lo_module_0_stmt_26687; lo_module_0_stmt_26688;
 lo_module_0_stmt_26689; lo_module_0_stmt_26690; lo_module_0_stmt_26691; lo_module_0_stmt_26692; lo_module_0_stmt_26693; lo_module_0_stmt_26694; lo_module_0_stmt_26695;
 lo_module_0_stmt_26696; lo_module_0_stmt_26697; lo_module_0_stmt_26698; lo_module_0_stmt_26699; lo_module_0_stmt_26700; lo_module_0_stmt_26701; lo_module_0_stmt_26704;
 lo_module_0_stmt_26705; lo_module_0_stmt_26706; lo_module_0_stmt_26707; lo_module_0_stmt_26708; lo_module_0_stmt_26709; lo_module_0_stmt_26710; lo_module_0_stmt_26711;
 lo_module_0_stmt_26712; lo_module_0_stmt_26713; lo_module_0_stmt_26714; lo_module_0_stmt_26715; lo_module_0_stmt_26716; lo_module_0_stmt_26722; lo_module_0_stmt_26723;
 lo_module_0_stmt_26724; lo_module_0_stmt_26725; lo_module_0_stmt_26726; lo_module_0_stmt_26727; lo_module_0_stmt_26728; lo_module_0_stmt_26729; lo_module_0_stmt_26730;
 lo_module_0_stmt_26731; lo_module_0_stmt_26732; lo_module_0_stmt_26733; lo_module_0_stmt_26734; lo_module_0_stmt_26748; lo_module_0_stmt_26735; lo_module_0_stmt_26736;
 lo_module_0_stmt_26737; lo_module_0_stmt_26738; lo_module_0_stmt_26739; lo_module_0_stmt_26740; lo_module_0_stmt_26741; lo_module_0_stmt_26742; lo_module_0_stmt_26743;
 lo_module_0_stmt_26744; lo_module_0_stmt_26745; lo_module_0_stmt_26749; lo_module_0_stmt_26750; lo_module_0_stmt_26751; lo_module_0_stmt_26752; lo_module_0_stmt_26753;
 lo_module_0_stmt_26754; lo_module_0_stmt_26755; lo_module_0_stmt_26756; lo_module_0_stmt_26757; lo_module_0_stmt_26758; lo_module_0_stmt_26759; lo_module_0_stmt_26760;
 lo_module_0_stmt_26761; lo_module_0_stmt_26762; lo_module_0_stmt_26763; lo_module_0_stmt_26764; lo_module_0_stmt_26765; lo_module_0_stmt_26766; lo_module_0_stmt_26767;
 lo_module_0_stmt_26768; lo_module_0_stmt_26769; lo_module_0_stmt_26770; lo_module_0_stmt_26771; lo_module_0_stmt_26775; lo_module_0_stmt_26776; lo_module_0_stmt_26777;
 lo_module_0_stmt_26778; lo_module_0_stmt_26779; lo_module_0_stmt_26780; lo_module_0_stmt_26781; lo_module_0_stmt_26782; lo_module_0_stmt_26783; lo_module_0_stmt_26784;
 lo_module_0_stmt_26785; lo_module_0_stmt_26801; lo_module_0_stmt_26788; lo_module_0_stmt_26789; lo_module_0_stmt_26790; lo_module_0_stmt_26791; lo_module_0_stmt_26792;
 lo_module_0_stmt_26793; lo_module_0_stmt_26794; lo_module_0_stmt_26795; lo_module_0_stmt_26796; lo_module_0_stmt_26797; lo_module_0_stmt_26798; lo_module_0_stmt_26802;
 lo_module_0_stmt_26821; lo_module_0_stmt_26803; lo_module_0_stmt_26804; lo_module_0_stmt_26805; lo_module_0_stmt_26806; lo_module_0_stmt_26807; lo_module_0_stmt_26808;
 lo_module_0_stmt_26809; lo_module_0_stmt_26810; lo_module_0_stmt_26811; lo_module_0_stmt_26812; lo_module_0_stmt_26813; lo_module_0_stmt_26814; lo_module_0_stmt_26815;
 lo_module_0_stmt_26816; lo_module_0_stmt_26817; lo_module_0_stmt_26818; lo_module_0_stmt_26822; lo_module_0_stmt_26841; lo_module_0_stmt_26823; lo_module_0_stmt_26824;
 lo_module_0_stmt_26825; lo_module_0_stmt_26826; lo_module_0_stmt_26827; lo_module_0_stmt_26828; lo_module_0_stmt_26829; lo_module_0_stmt_26830; lo_module_0_stmt_26831;
 lo_module_0_stmt_26832; lo_module_0_stmt_26833; lo_module_0_stmt_26834; lo_module_0_stmt_26835; lo_module_0_stmt_26836; lo_module_0_stmt_26837; lo_module_0_stmt_26838;
 lo_module_0_stmt_26842; lo_module_0_stmt_26870; lo_module_0_stmt_26846; lo_module_0_stmt_26847; lo_module_0_stmt_26848; lo_module_0_stmt_26849; lo_module_0_stmt_26850;
 lo_module_0_stmt_26851; lo_module_0_stmt_26852; lo_module_0_stmt_26853; lo_module_0_stmt_26854; lo_module_0_stmt_26855; lo_module_0_stmt_26856; lo_module_0_stmt_26857;
 lo_module_0_stmt_26858; lo_module_0_stmt_26859; lo_module_0_stmt_26860; lo_module_0_stmt_26861; lo_module_0_stmt_26862; lo_module_0_stmt_26863; lo_module_0_stmt_26864;
 lo_module_0_stmt_26865; lo_module_0_stmt_26866; lo_module_0_stmt_26867; lo_module_0_stmt_26871; lo_module_0_stmt_26898; lo_module_0_stmt_26874; lo_module_0_stmt_26875;
 lo_module_0_stmt_26876; lo_module_0_stmt_26877; lo_module_0_stmt_26878; lo_module_0_stmt_26879; lo_module_0_stmt_26880; lo_module_0_stmt_26881; lo_module_0_stmt_26882;
 lo_module_0_stmt_26883; lo_module_0_stmt_26884; lo_module_0_stmt_26885; lo_module_0_stmt_26886; lo_module_0_stmt_26887; lo_module_0_stmt_26888; lo_module_0_stmt_26889;
 lo_module_0_stmt_26890; lo_module_0_stmt_26891; lo_module_0_stmt_26892; lo_module_0_stmt_26893; lo_module_0_stmt_26894; lo_module_0_stmt_26895; lo_module_0_stmt_26899;
 lo_module_0_stmt_26900; lo_module_0_stmt_26901; lo_module_0_stmt_26902; lo_module_0_stmt_26903; lo_module_0_stmt_26904; lo_module_0_stmt_26905; lo_module_0_stmt_26906;
 lo_module_0_stmt_26907; lo_module_0_stmt_26908; lo_module_0_stmt_26909; lo_module_0_stmt_26910; lo_module_0_stmt_26911; lo_module_0_stmt_26912; lo_module_0_stmt_26913;
 lo_module_0_stmt_26914; lo_module_0_stmt_26915; lo_module_0_stmt_26916; lo_module_0_stmt_26917; lo_module_0_stmt_26918; lo_module_0_stmt_26919; lo_module_0_stmt_26920;
 lo_module_0_stmt_26921; lo_module_0_stmt_26924; lo_module_0_stmt_26925; lo_module_0_stmt_26926; lo_module_0_stmt_26927; lo_module_0_stmt_26928; lo_module_0_stmt_26929;
 lo_module_0_stmt_26930; lo_module_0_stmt_26931; lo_module_0_stmt_26932; lo_module_0_stmt_26933; lo_module_0_stmt_26934; lo_module_0_stmt_26935; lo_module_0_stmt_26936;
 lo_module_0_stmt_26942; lo_module_0_stmt_26943; lo_module_0_stmt_26944; lo_module_0_stmt_26945; lo_module_0_stmt_26946; lo_module_0_stmt_26947; lo_module_0_stmt_26948;
 lo_module_0_stmt_26949; lo_module_0_stmt_26950; lo_module_0_stmt_26951; lo_module_0_stmt_26952; lo_module_0_stmt_26953; lo_module_0_stmt_26954; lo_module_0_stmt_26957;
 lo_module_0_stmt_26958; lo_module_0_stmt_26961; lo_module_0_stmt_26962; lo_module_0_stmt_26965; lo_module_0_stmt_26966; lo_module_0_stmt_26969; lo_module_0_stmt_26970;
 lo_module_0_stmt_27018; lo_module_0_stmt_26973; lo_module_0_stmt_26976; lo_module_0_stmt_26979; lo_module_0_stmt_26982; lo_module_0_stmt_26983; lo_module_0_stmt_26984;
 lo_module_0_stmt_26985; lo_module_0_stmt_26986; lo_module_0_stmt_26987; lo_module_0_stmt_26988; lo_module_0_stmt_26993; lo_module_0_stmt_26998; lo_module_0_stmt_27003;
 lo_module_0_stmt_27008; lo_module_0_stmt_27009; lo_module_0_stmt_27010; lo_module_0_stmt_27011; lo_module_0_stmt_27012; lo_module_0_stmt_27013; lo_module_0_stmt_27014;
 lo_module_0_stmt_27015; lo_module_0_stmt_27019; lo_module_0_stmt_27022; lo_module_0_stmt_27023; lo_module_0_stmt_27026; lo_module_0_stmt_27027; lo_module_0_stmt_27030;
 lo_module_0_stmt_27031; lo_module_0_stmt_27034; lo_module_0_stmt_27035; lo_module_0_stmt_27038; lo_module_0_stmt_27039; lo_module_0_stmt_27042; lo_module_0_stmt_27043;
 lo_module_0_stmt_27046; lo_module_0_stmt_27047; lo_module_0_stmt_27050; lo_module_0_stmt_27051; lo_module_0_stmt_27054; lo_module_0_stmt_27055; lo_module_0_stmt_27058;
 lo_module_0_stmt_27059; lo_module_0_stmt_27062; lo_module_0_stmt_27063; lo_module_0_stmt_27066; lo_module_0_stmt_27067; lo_module_0_stmt_27070; lo_module_0_stmt_27071;
 lo_module_0_stmt_27074; lo_module_0_stmt_27075; lo_module_0_stmt_27079; lo_module_0_stmt_27076; lo_module_0_stmt_27080; lo_module_0_stmt_27084; lo_module_0_stmt_27081;
 lo_module_0_stmt_27085; lo_module_0_stmt_27089; lo_module_0_stmt_27086; lo_module_0_stmt_27090; lo_module_0_stmt_27093; lo_module_0_stmt_27094; lo_module_0_stmt_27097;
 lo_module_0_stmt_27098; lo_module_0_stmt_27101; lo_module_0_stmt_27102; lo_module_0_stmt_27105; lo_module_0_stmt_27106; lo_module_0_stmt_27109; lo_module_0_stmt_27110;
 lo_module_0_stmt_27227; lo_module_0_stmt_27113; lo_module_0_stmt_27116; lo_module_0_stmt_27119; lo_module_0_stmt_27122; lo_module_0_stmt_27125; lo_module_0_stmt_27128;
 lo_module_0_stmt_27129; lo_module_0_stmt_27130; lo_module_0_stmt_27131; lo_module_0_stmt_27132; lo_module_0_stmt_27133; lo_module_0_stmt_27134; lo_module_0_stmt_27135;
 lo_module_0_stmt_27136; lo_module_0_stmt_27143; lo_module_0_stmt_27150; lo_module_0_stmt_27157; lo_module_0_stmt_27164; lo_module_0_stmt_27171; lo_module_0_stmt_27178;
 lo_module_0_stmt_27183; lo_module_0_stmt_27184; lo_module_0_stmt_27185; lo_module_0_stmt_27186; lo_module_0_stmt_27187; lo_module_0_stmt_27188; lo_module_0_stmt_27189;
 lo_module_0_stmt_27190; lo_module_0_stmt_27191; lo_module_0_stmt_27192; lo_module_0_stmt_27193; lo_module_0_stmt_27194; lo_module_0_stmt_27195; lo_module_0_stmt_27196;
 lo_module_0_stmt_27197; lo_module_0_stmt_27198; lo_module_0_stmt_27199; lo_module_0_stmt_27200; lo_module_0_stmt_27201; lo_module_0_stmt_27202; lo_module_0_stmt_27203;
 lo_module_0_stmt_27204; lo_module_0_stmt_27205; lo_module_0_stmt_27206; lo_module_0_stmt_27207; lo_module_0_stmt_27208; lo_module_0_stmt_27209; lo_module_0_stmt_27210;
 lo_module_0_stmt_27211; lo_module_0_stmt_27212; lo_module_0_stmt_27213; lo_module_0_stmt_27214; lo_module_0_stmt_27215; lo_module_0_stmt_27216; lo_module_0_stmt_27217;
 lo_module_0_stmt_27218; lo_module_0_stmt_27219; lo_module_0_stmt_27220; lo_module_0_stmt_27221; lo_module_0_stmt_27222; lo_module_0_stmt_27223; lo_module_0_stmt_27224;
 lo_module_0_stmt_27228; lo_module_0_stmt_27235; lo_module_0_stmt_27229; lo_module_0_stmt_27230; lo_module_0_stmt_27231; lo_module_0_stmt_27232; lo_module_0_stmt_27236;
 lo_module_0_stmt_27243; lo_module_0_stmt_27237; lo_module_0_stmt_27238; lo_module_0_stmt_27239; lo_module_0_stmt_27240; lo_module_0_stmt_27244; lo_module_0_stmt_27251;
 lo_module_0_stmt_27245; lo_module_0_stmt_27246; lo_module_0_stmt_27247; lo_module_0_stmt_27248; lo_module_0_stmt_27252; lo_module_0_stmt_27259; lo_module_0_stmt_27253;
 lo_module_0_stmt_27254; lo_module_0_stmt_27255; lo_module_0_stmt_27256; lo_module_0_stmt_27260; lo_module_0_stmt_27267; lo_module_0_stmt_27261; lo_module_0_stmt_27262;
 lo_module_0_stmt_27263; lo_module_0_stmt_27264; lo_module_0_stmt_27268; lo_module_0_stmt_27271; lo_module_0_stmt_27272; lo_module_0_stmt_27292; lo_module_0_stmt_27273;
 lo_module_0_stmt_27274; lo_module_0_stmt_27275; lo_module_0_stmt_27276; lo_module_0_stmt_27278; lo_module_0_stmt_27279; lo_module_0_stmt_27280; lo_module_0_stmt_27281;
 lo_module_0_stmt_27282; lo_module_0_stmt_27283; lo_module_0_stmt_27284; lo_module_0_stmt_27285; lo_module_0_stmt_27286; lo_module_0_stmt_27287; lo_module_0_stmt_27288;
 lo_module_0_stmt_27289; lo_module_0_stmt_27293; lo_module_0_stmt_27307; lo_module_0_stmt_27296; lo_module_0_stmt_27299; lo_module_0_stmt_27300; lo_module_0_stmt_27301;
 lo_module_0_stmt_27302; lo_module_0_stmt_27303; lo_module_0_stmt_27304; lo_module_0_stmt_27308; lo_module_0_stmt_27312; lo_module_0_stmt_27309; lo_module_0_stmt_27313;
 lo_module_0_stmt_27314; lo_module_0_stmt_27315; lo_module_0_stmt_27316; lo_module_0_stmt_27317; lo_module_0_stmt_27318; lo_module_0_stmt_27319; lo_module_0_stmt_27320;
 lo_module_0_stmt_27321; lo_module_0_stmt_27322; lo_module_0_stmt_27323; lo_module_0_stmt_27324; lo_module_0_stmt_27325; lo_module_0_stmt_27326; lo_module_0_stmt_27327;
 lo_module_0_stmt_27328; lo_module_0_stmt_27329; lo_module_0_stmt_27330; lo_module_0_stmt_27331; lo_module_0_stmt_27332; lo_module_0_stmt_27333; lo_module_0_stmt_27334;
 lo_module_0_stmt_27335; lo_module_0_stmt_27336; lo_module_0_stmt_27337; lo_module_0_stmt_27338; lo_module_0_stmt_27339; lo_module_0_stmt_27340; lo_module_0_stmt_27341;
 lo_module_0_stmt_27342; lo_module_0_stmt_27343; lo_module_0_stmt_27344; lo_module_0_stmt_27345; lo_module_0_stmt_27346; lo_module_0_stmt_27347; lo_module_0_stmt_27348;
 lo_module_0_stmt_27349; lo_module_0_stmt_27350; lo_module_0_stmt_27351; lo_module_0_stmt_27352; lo_module_0_stmt_27353; lo_module_0_stmt_27354; lo_module_0_stmt_27355;
 lo_module_0_stmt_27356; lo_module_0_stmt_27357; lo_module_0_stmt_27358; lo_module_0_stmt_27359; lo_module_0_stmt_27360; lo_module_0_stmt_27361; lo_module_0_stmt_27362;
 lo_module_0_stmt_27363; lo_module_0_stmt_27364; lo_module_0_stmt_27365; lo_module_0_stmt_27366; lo_module_0_stmt_27367; lo_module_0_stmt_27368; lo_module_0_stmt_27369;
 lo_module_0_stmt_27370; lo_module_0_stmt_27371; lo_module_0_stmt_27372; lo_module_0_stmt_27373; lo_module_0_stmt_27374; lo_module_0_stmt_27375; lo_module_0_stmt_27376;
 lo_module_0_stmt_27377; lo_module_0_stmt_27378; lo_module_0_stmt_27379; lo_module_0_stmt_27380; lo_module_0_stmt_27381].
Definition positions : seq nat := [::
 19956; 19957; 19767; 19958; 19946; 19947; 19948;
 19952; 19953; 19954; 19955; 19959; 19960; 19961;
 19962; 19963; 19964; 19970; 19971; 19972; 19965;
 19966; 19967; 19968; 19969; 19973; 19974; 19975;
 23007; 23008; 23009; 23010; 23036; 19976; 19977;
 20332; 20333; 32794; 32795; 32796; 32797; 32798;
 32799; 32800; 32801; 32802; 32803; 32804; 32805;
 32806; 32807; 26476; 26479; 26482; 26485; 26488;
 26491; 26494; 26497; 26500; 26503; 26506; 26509;
 26512; 26515; 26518; 26521; 26524; 26527; 26530;
 26533; 26536; 26539; 26542; 26545; 26548; 26551;
 26554; 26557; 26560; 26563; 26566; 26569; 26572;
 26575; 26578; 26579; 26580; 26581; 26582; 26583;
 26584; 26585; 26586; 26587; 26588; 26589; 26590;
 26591; 26592; 26593; 26594; 26595; 26596; 26597;
 26598; 26599; 26600; 26601; 26602; 26603; 26604;
 26605; 26606; 26607; 26608; 26609; 26610; 26611;
 26612; 26613; 26614; 26615; 26301; 26302; 26303;
 19931; 19717; 19771; 19772; 19715; 19774; 19775;
 19776; 19762; 19778; 19779; 19780; 19756; 19782;
 19783; 19784; 19684; 19786; 19787; 19788; 19723;
 19790; 19791; 19792; 19680; 19794; 19795; 19796;
 19686; 19798; 19799; 19800; 19736; 19802; 19803;
 19804; 19730; 19806; 19807; 19808; 19716; 19810;
 19811; 19812; 19814; 19815; 19816; 19587; 19707;
 19586; 19708; 19709; 19585; 19710; 19711; 19584;
 19702; 19583; 19703; 19704; 19582; 19705; 19706;
 19712; 19581; 19696; 19580; 19697; 19698; 19579;
 19699; 19700; 19578; 19691; 19577; 19692; 19693;
 19576; 19694; 19695; 19701; 19713; 19818; 19819;
 19820; 19644; 19822; 19823; 19824; 19728; 19826;
 19827; 19828; 19726; 19830; 19831; 19832; 19667;
 19834; 19835; 19836; 19766; 19838; 19839; 19840;
 19690; 19842; 19843; 19844; 19722; 19846; 19847;
 19848; 19720; 19850; 19851; 19852; 19665; 19854;
 19855; 19856; 19760; 19858; 19859; 19860; 19746;
 19747; 19744; 19745; 19748; 19741; 19742; 19739;
 19740; 19743; 19749; 19750; 19862; 19863; 19864;
 19669; 19866; 19867; 19868; 19758; 19870; 19871;
 19872; 19724; 19874; 19875; 19876; 19764; 19878;
 19879; 19880; 19718; 19882; 19883; 19884; 19754;
 19886; 19887; 19888; 19732; 19890; 19891; 19892;
 19719; 19894; 19895; 19896; 19734; 19898; 19899;
 19900; 19738; 19902; 19903; 19904; 19682; 19906;
 19907; 19908; 19752; 19910; 19911; 19912; 19688;
 19914; 19915; 19916; 19917; 19918; 19919; 19932;
 19937; 19920; 19921; 19933; 19938; 19768; 19769;
 19934; 19939; 19922; 19935; 19940; 19923; 19924;
 19936; 19941; 19942; 19949; 19943; 26618; 26619;
 26622; 26623; 26626; 26627; 26630; 26631; 26634;
 26635; 26638; 26639; 26642; 26643; 26646; 26647;
 26650; 26651; 26654; 26655; 26658; 26659; 26678;
 26665; 26666; 26667; 26668; 26669; 26670; 26671;
 26672; 26673; 26674; 26675; 26679; 26680; 26681;
 26682; 26683; 26684; 26685; 26686; 26687; 26688;
 26689; 26690; 26691; 26692; 26693; 26694; 26695;
 26696; 26697; 26698; 26699; 26700; 26701; 26704;
 26705; 26706; 26707; 26708; 26709; 26710; 26711;
 26712; 26713; 26714; 26715; 26716; 26722; 26723;
 26724; 26725; 26726; 26727; 26728; 26729; 26730;
 26731; 26732; 26733; 26734; 26748; 26735; 26736;
 26737; 26738; 26739; 26740; 26741; 26742; 26743;
 26744; 26745; 26749; 26750; 26751; 26752; 26753;
 26754; 26755; 26756; 26757; 26758; 26759; 26760;
 26761; 26762; 26763; 26764; 26765; 26766; 26767;
 26768; 26769; 26770; 26771; 26775; 26776; 26777;
 26778; 26779; 26780; 26781; 26782; 26783; 26784;
 26785; 26801; 26788; 26789; 26790; 26791; 26792;
 26793; 26794; 26795; 26796; 26797; 26798; 26802;
 26821; 26803; 26804; 26805; 26806; 26807; 26808;
 26809; 26810; 26811; 26812; 26813; 26814; 26815;
 26816; 26817; 26818; 26822; 26841; 26823; 26824;
 26825; 26826; 26827; 26828; 26829; 26830; 26831;
 26832; 26833; 26834; 26835; 26836; 26837; 26838;
 26842; 26870; 26846; 26847; 26848; 26849; 26850;
 26851; 26852; 26853; 26854; 26855; 26856; 26857;
 26858; 26859; 26860; 26861; 26862; 26863; 26864;
 26865; 26866; 26867; 26871; 26898; 26874; 26875;
 26876; 26877; 26878; 26879; 26880; 26881; 26882;
 26883; 26884; 26885; 26886; 26887; 26888; 26889;
 26890; 26891; 26892; 26893; 26894; 26895; 26899;
 26900; 26901; 26902; 26903; 26904; 26905; 26906;
 26907; 26908; 26909; 26910; 26911; 26912; 26913;
 26914; 26915; 26916; 26917; 26918; 26919; 26920;
 26921; 26924; 26925; 26926; 26927; 26928; 26929;
 26930; 26931; 26932; 26933; 26934; 26935; 26936;
 26942; 26943; 26944; 26945; 26946; 26947; 26948;
 26949; 26950; 26951; 26952; 26953; 26954; 26957;
 26958; 26961; 26962; 26965; 26966; 26969; 26970;
 27018; 26973; 26976; 26979; 26982; 26983; 26984;
 26985; 26986; 26987; 26988; 26993; 26998; 27003;
 27008; 27009; 27010; 27011; 27012; 27013; 27014;
 27015; 27019; 27022; 27023; 27026; 27027; 27030;
 27031; 27034; 27035; 27038; 27039; 27042; 27043;
 27046; 27047; 27050; 27051; 27054; 27055; 27058;
 27059; 27062; 27063; 27066; 27067; 27070; 27071;
 27074; 27075; 27079; 27076; 27080; 27084; 27081;
 27085; 27089; 27086; 27090; 27093; 27094; 27097;
 27098; 27101; 27102; 27105; 27106; 27109; 27110;
 27227; 27113; 27116; 27119; 27122; 27125; 27128;
 27129; 27130; 27131; 27132; 27133; 27134; 27135;
 27136; 27143; 27150; 27157; 27164; 27171; 27178;
 27183; 27184; 27185; 27186; 27187; 27188; 27189;
 27190; 27191; 27192; 27193; 27194; 27195; 27196;
 27197; 27198; 27199; 27200; 27201; 27202; 27203;
 27204; 27205; 27206; 27207; 27208; 27209; 27210;
 27211; 27212; 27213; 27214; 27215; 27216; 27217;
 27218; 27219; 27220; 27221; 27222; 27223; 27224;
 27228; 27235; 27229; 27230; 27231; 27232; 27236;
 27243; 27237; 27238; 27239; 27240; 27244; 27251;
 27245; 27246; 27247; 27248; 27252; 27259; 27253;
 27254; 27255; 27256; 27260; 27267; 27261; 27262;
 27263; 27264; 27268; 27271; 27272; 27292; 27273;
 27274; 27275; 27276; 27278; 27279; 27280; 27281;
 27282; 27283; 27284; 27285; 27286; 27287; 27288;
 27289; 27293; 27307; 27296; 27299; 27300; 27301;
 27302; 27303; 27304; 27308; 27312; 27309; 27313;
 27314; 27315; 27316; 27317; 27318; 27319; 27320;
 27321; 27322; 27323; 27324; 27325; 27326; 27327;
 27328; 27329; 27330; 27331; 27332; 27333; 27334;
 27335; 27336; 27337; 27338; 27339; 27340; 27341;
 27342; 27343; 27344; 27345; 27346; 27347; 27348;
 27349; 27350; 27351; 27352; 27353; 27354; 27355;
 27356; 27357; 27358; 27359; 27360; 27361; 27362;
 27363; 27364; 27365; 27366; 27367; 27368; 27369;
 27370; 27371; 27372; 27373; 27374; 27375; 27376;
 27377; 27378; 27379; 27380; 27381].
Definition required : seq (VarOrder.T * nat) := [::
 ((11610%num),1); ((78517%num),1); ((78519%num),1); ((76029%num),1); ((76028%num),1); ((76474%num),1); ((76499%num),1);
 ((76498%num),1); ((76500%num),1); ((8409%num),1); ((8351%num),1); ((75980%num),1); ((79007%num),1); ((78911%num),1);
 ((78925%num),1); ((79229%num),1); ((79230%num),1); ((79231%num),1); ((79232%num),1); ((79233%num),1); ((79234%num),1);
 ((79235%num),1); ((79237%num),1); ((79238%num),1); ((79239%num),1); ((79240%num),1); ((79242%num),1); ((79243%num),1);
 ((79244%num),1); ((79245%num),1); ((79246%num),1); ((79247%num),1); ((79248%num),1); ((79249%num),1); ((79250%num),1);
 ((76646%num),2); ((79236%num),2); ((79241%num),2); ((79251%num),4); ((79252%num),4); ((79254%num),4); ((79255%num),4);
 ((76025%num),7); ((78886%num),12); ((19671%num),12); ((70129%num),12); ((74998%num),12); ((75530%num),12); ((70130%num),12);
 ((70131%num),12); ((70132%num),12); ((70133%num),12); ((70134%num),12); ((70135%num),12); ((70136%num),12); ((70137%num),12);
 ((70138%num),12); ((70139%num),12); ((70140%num),12); ((70141%num),12); ((75531%num),12); ((75532%num),12); ((75533%num),12);
 ((75534%num),12); ((75535%num),12); ((75536%num),12); ((75537%num),12); ((75538%num),12); ((75539%num),12); ((75540%num),12);
 ((75541%num),12); ((75542%num),12); ((75543%num),12); ((75544%num),12); ((75545%num),12); ((19145%num),32); ((76027%num),64);
 ((76026%num),64); ((78909%num),64); ((79253%num),64); ((79256%num),64); ((52564%num),64); ((74827%num),64); ((74828%num),64);
 ((74829%num),64); ((74830%num),64); ((74831%num),64); ((74832%num),64); ((74833%num),64); ((74834%num),64); ((74835%num),64);
 ((74836%num),64); ((74837%num),64); ((74838%num),64); ((74839%num),64); ((74840%num),64); ((74841%num),64); ((74842%num),64);
 ((75509%num),52); ((75512%num),52); ((75515%num),52); ((75518%num),52); ((75521%num),52); ((75524%num),52); ((75527%num),52);
 ((8367%num),3)].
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
End CSRPortOwnerTypes.
