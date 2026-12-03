From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
Module ReferenceRFSharedMetadata.
(* Numeric metadata extracted from the checked report. It becomes a circuit
   binding only through ReferenceRFSharedASTCertificates, not by an ID formula.
   Current reference RF is distinct from DUT physical RF and from next output. *)
Record reference_lane := mk_reference_lane {
 lane_index : nat;
 current_register : VarOrder.T;
 lane_clock : VarOrder.T;
 lane_reset : VarOrder.T;
 zero_node : VarOrder.T;
 now_input : VarOrder.T;
 next_output : VarOrder.T;
 checker_next_output : VarOrder.T;
 next_alias_node : VarOrder.T;
 valid_mux_node : VarOrder.T;
 valid_signal : VarOrder.T;
 active_value_node : VarOrder.T;
 hold_value_node : VarOrder.T;
 statement_positions : seq nat
}.
Definition lanes : seq reference_lane := [::
 mk_reference_lane 1 (9761%num) (8903%num) (8902%num) (9913%num) (9762%num) (9912%num) (9113%num) (10237%num) (14612%num) (9772%num) (14782%num) (14781%num)
   [::54145;54530;54215;54455;54028;51718;51623;24398;54611;22641;22711;22517];
 mk_reference_lane 2 (9759%num) (8903%num) (8902%num) (9911%num) (9760%num) (9910%num) (9110%num) (10236%num) (14611%num) (9772%num) (14780%num) (14779%num)
   [::54146;54531;54216;54456;54029;51719;51624;24397;54612;22642;22712;22518];
 mk_reference_lane 3 (9757%num) (8903%num) (8902%num) (9909%num) (9758%num) (9908%num) (9107%num) (10235%num) (14610%num) (9772%num) (14778%num) (14777%num)
   [::54147;54532;54217;54457;54030;51720;51625;24396;54613;22643;22713;22519];
 mk_reference_lane 4 (9755%num) (8903%num) (8902%num) (9907%num) (9756%num) (9906%num) (9104%num) (10234%num) (14609%num) (9772%num) (14776%num) (14775%num)
   [::54148;54533;54218;54458;54031;51721;51626;24395;54614;22644;22714;22520];
 mk_reference_lane 5 (9753%num) (8903%num) (8902%num) (9905%num) (9754%num) (9904%num) (9101%num) (10233%num) (14608%num) (9772%num) (14774%num) (14773%num)
   [::54149;54534;54219;54459;54032;51722;51627;24394;54615;22645;22715;22521];
 mk_reference_lane 6 (9751%num) (8903%num) (8902%num) (9903%num) (9752%num) (9902%num) (9098%num) (10232%num) (14607%num) (9772%num) (14772%num) (14771%num)
   [::54150;54535;54220;54460;54033;51723;51628;24393;54616;22646;22716;22522];
 mk_reference_lane 7 (9749%num) (8903%num) (8902%num) (9901%num) (9750%num) (9900%num) (9095%num) (10231%num) (14606%num) (9772%num) (14770%num) (14769%num)
   [::54151;54536;54221;54461;54034;51724;51629;24392;54617;22647;22717;22523];
 mk_reference_lane 8 (9747%num) (8903%num) (8902%num) (9899%num) (9748%num) (9898%num) (9092%num) (10230%num) (14605%num) (9772%num) (14768%num) (14767%num)
   [::54152;54537;54222;54462;54035;51725;51630;24391;54618;22648;22718;22524];
 mk_reference_lane 9 (9745%num) (8903%num) (8902%num) (9897%num) (9746%num) (9896%num) (9089%num) (10229%num) (14604%num) (9772%num) (14766%num) (14765%num)
   [::54153;54538;54223;54463;54036;51726;51631;24390;54619;22649;22719;22525];
 mk_reference_lane 10 (9743%num) (8903%num) (8902%num) (9895%num) (9744%num) (9894%num) (9086%num) (10228%num) (14603%num) (9772%num) (14764%num) (14763%num)
   [::54154;54539;54224;54464;54037;51727;51632;24389;54620;22650;22720;22526];
 mk_reference_lane 11 (9741%num) (8903%num) (8902%num) (9893%num) (9742%num) (9892%num) (9083%num) (10227%num) (14602%num) (9772%num) (14762%num) (14761%num)
   [::54155;54540;54225;54465;54038;51728;51633;24388;54621;22651;22721;22527];
 mk_reference_lane 12 (9739%num) (8903%num) (8902%num) (9891%num) (9740%num) (9890%num) (9080%num) (10226%num) (14601%num) (9772%num) (14760%num) (14759%num)
   [::54156;54541;54226;54466;54039;51729;51634;24387;54622;22652;22722;22528];
 mk_reference_lane 13 (9737%num) (8903%num) (8902%num) (9889%num) (9738%num) (9888%num) (9077%num) (10225%num) (14600%num) (9772%num) (14758%num) (14757%num)
   [::54157;54542;54227;54467;54040;51730;51635;24386;54623;22653;22723;22529];
 mk_reference_lane 14 (9735%num) (8903%num) (8902%num) (9887%num) (9736%num) (9886%num) (9074%num) (10224%num) (14599%num) (9772%num) (14756%num) (14755%num)
   [::54158;54543;54228;54468;54041;51731;51636;24385;54624;22654;22724;22530];
 mk_reference_lane 15 (9733%num) (8903%num) (8902%num) (9885%num) (9734%num) (9884%num) (9071%num) (10223%num) (14598%num) (9772%num) (14754%num) (14753%num)
   [::54159;54544;54229;54469;54042;51732;51637;24384;54625;22655;22725;22531];
 mk_reference_lane 16 (9731%num) (8903%num) (8902%num) (9883%num) (9732%num) (9882%num) (9068%num) (10222%num) (14597%num) (9772%num) (14752%num) (14751%num)
   [::54160;54545;54230;54470;54043;51733;51638;24383;54626;22656;22726;22532];
 mk_reference_lane 17 (9729%num) (8903%num) (8902%num) (9881%num) (9730%num) (9880%num) (9065%num) (10221%num) (14596%num) (9772%num) (14750%num) (14749%num)
   [::54161;54546;54231;54471;54044;51734;51639;24382;54627;22657;22727;22533];
 mk_reference_lane 18 (9727%num) (8903%num) (8902%num) (9879%num) (9728%num) (9878%num) (9062%num) (10220%num) (14595%num) (9772%num) (14748%num) (14747%num)
   [::54162;54547;54232;54472;54045;51735;51640;24381;54628;22658;22728;22534];
 mk_reference_lane 19 (9725%num) (8903%num) (8902%num) (9877%num) (9726%num) (9876%num) (9059%num) (10219%num) (14594%num) (9772%num) (14746%num) (14745%num)
   [::54163;54548;54233;54473;54046;51736;51641;24380;54629;22659;22729;22535];
 mk_reference_lane 20 (9723%num) (8903%num) (8902%num) (9875%num) (9724%num) (9874%num) (9056%num) (10218%num) (14593%num) (9772%num) (14744%num) (14743%num)
   [::54164;54549;54234;54474;54047;51737;51642;24379;54630;22660;22730;22536];
 mk_reference_lane 21 (9721%num) (8903%num) (8902%num) (9873%num) (9722%num) (9872%num) (9053%num) (10217%num) (14592%num) (9772%num) (14742%num) (14741%num)
   [::54165;54550;54235;54475;54048;51738;51643;24378;54631;22661;22731;22537];
 mk_reference_lane 22 (9719%num) (8903%num) (8902%num) (9871%num) (9720%num) (9870%num) (9050%num) (10216%num) (14591%num) (9772%num) (14740%num) (14739%num)
   [::54166;54551;54236;54476;54049;51739;51644;24377;54632;22662;22732;22538];
 mk_reference_lane 23 (9717%num) (8903%num) (8902%num) (9869%num) (9718%num) (9868%num) (9047%num) (10215%num) (14590%num) (9772%num) (14738%num) (14737%num)
   [::54167;54552;54237;54477;54050;51740;51645;24376;54633;22663;22733;22539];
 mk_reference_lane 24 (9715%num) (8903%num) (8902%num) (9867%num) (9716%num) (9866%num) (9044%num) (10214%num) (14589%num) (9772%num) (14736%num) (14735%num)
   [::54168;54553;54238;54478;54051;51741;51646;24375;54634;22664;22734;22540];
 mk_reference_lane 25 (9713%num) (8903%num) (8902%num) (9865%num) (9714%num) (9864%num) (9041%num) (10213%num) (14588%num) (9772%num) (14734%num) (14733%num)
   [::54169;54554;54239;54479;54052;51742;51647;24374;54635;22665;22735;22541];
 mk_reference_lane 26 (9711%num) (8903%num) (8902%num) (9863%num) (9712%num) (9862%num) (9038%num) (10212%num) (14587%num) (9772%num) (14732%num) (14731%num)
   [::54170;54555;54240;54480;54053;51743;51648;24373;54636;22666;22736;22542];
 mk_reference_lane 27 (9709%num) (8903%num) (8902%num) (9861%num) (9710%num) (9860%num) (9035%num) (10211%num) (14586%num) (9772%num) (14730%num) (14729%num)
   [::54171;54556;54241;54481;54054;51744;51649;24372;54637;22667;22737;22543];
 mk_reference_lane 28 (9707%num) (8903%num) (8902%num) (9859%num) (9708%num) (9858%num) (9032%num) (10210%num) (14585%num) (9772%num) (14728%num) (14727%num)
   [::54172;54557;54242;54482;54055;51745;51650;24371;54638;22668;22738;22544];
 mk_reference_lane 29 (9705%num) (8903%num) (8902%num) (9857%num) (9706%num) (9856%num) (9029%num) (10209%num) (14584%num) (9772%num) (14726%num) (14725%num)
   [::54173;54558;54243;54483;54056;51746;51651;24370;54639;22669;22739;22545];
 mk_reference_lane 30 (9703%num) (8903%num) (8902%num) (9855%num) (9704%num) (9854%num) (9026%num) (10208%num) (14583%num) (9772%num) (14724%num) (14723%num)
   [::54174;54559;54244;54484;54057;51747;51652;24369;54640;22670;22740;22546];
 mk_reference_lane 31 (9701%num) (8903%num) (8902%num) (9853%num) (9702%num) (9852%num) (9023%num) (10207%num) (14582%num) (9772%num) (14722%num) (14721%num)
   [::54175;54560;54245;54485;54058;51748;51653;24368;54641;22671;22741;22547]].
Lemma lanes_cover_nonzero_registers : map lane_index lanes = iota 1 31.
Proof. vm_compute. reflexivity. Qed.
Lemma current_registers_unique : uniq (map current_register lanes) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma common_controls_certificate :
 all (fun p => (lane_clock p == (8903%num)) &&
   (lane_reset p == (8902%num)) && (valid_signal p == (9772%num))) lanes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma row_lengths : all (fun p => size (statement_positions p) == 12) lanes = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions lanes_cover_nonzero_registers.
Print Assumptions current_registers_unique.
Print Assumptions common_controls_certificate.
End ReferenceRFSharedMetadata.
