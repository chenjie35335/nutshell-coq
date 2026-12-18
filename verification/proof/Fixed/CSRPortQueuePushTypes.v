From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath.
Module CSRPortQueuePushTypes.
Import CheckerRows.CheckerRows.
Module T := CSRTypePath.CSRTypePath.
Definition leaves : seq VarOrder.T := [::
 (2999%num); (3388%num); (974%num); (809%num); (644%num); (479%num); (2915%num);
 (3346%num); (848%num); (683%num); (518%num); (353%num); (2917%num); (3347%num);
 (851%num); (686%num); (521%num); (356%num); (2891%num); (3333%num); (812%num);
 (647%num); (482%num); (317%num); (2919%num); (3348%num); (854%num); (689%num);
 (524%num); (359%num); (2911%num); (3344%num); (842%num); (677%num); (512%num);
 (347%num)].
Definition ss : seq C.stmt := [::
 lo_module_0_stmt_101725; lo_module_0_stmt_101945; lo_module_0_stmt_100394; lo_module_0_stmt_99842; lo_module_0_stmt_99897; lo_module_0_stmt_99898; lo_module_0_stmt_100172;
 lo_module_0_stmt_100395; lo_module_0_stmt_100669; lo_module_0_stmt_100891; lo_module_0_stmt_101780; lo_module_0_stmt_102000; lo_module_0_stmt_99899; lo_module_0_stmt_100173;
 lo_module_0_stmt_100396; lo_module_0_stmt_100670; lo_module_0_stmt_100892; lo_module_0_stmt_101835; lo_module_0_stmt_102055; lo_module_0_stmt_99900; lo_module_0_stmt_100174;
 lo_module_0_stmt_100397; lo_module_0_stmt_100671; lo_module_0_stmt_100893; lo_module_0_stmt_101890; lo_module_0_stmt_102110; lo_module_0_stmt_99901; lo_module_0_stmt_100175;
 lo_module_0_stmt_100398; lo_module_0_stmt_100672; lo_module_0_stmt_100894; lo_module_0_stmt_101767; lo_module_0_stmt_101987; lo_module_0_stmt_100604; lo_module_0_stmt_99884;
 lo_module_0_stmt_100107; lo_module_0_stmt_100108; lo_module_0_stmt_100340; lo_module_0_stmt_100605; lo_module_0_stmt_100837; lo_module_0_stmt_101059; lo_module_0_stmt_101822;
 lo_module_0_stmt_102042; lo_module_0_stmt_100109; lo_module_0_stmt_100341; lo_module_0_stmt_100606; lo_module_0_stmt_100838; lo_module_0_stmt_101060; lo_module_0_stmt_101877;
 lo_module_0_stmt_102097; lo_module_0_stmt_100110; lo_module_0_stmt_100342; lo_module_0_stmt_100607; lo_module_0_stmt_100839; lo_module_0_stmt_101061; lo_module_0_stmt_101932;
 lo_module_0_stmt_102152; lo_module_0_stmt_100111; lo_module_0_stmt_100343; lo_module_0_stmt_100608; lo_module_0_stmt_100840; lo_module_0_stmt_101062; lo_module_0_stmt_101766;
 lo_module_0_stmt_101986; lo_module_0_stmt_100599; lo_module_0_stmt_99883; lo_module_0_stmt_100102; lo_module_0_stmt_100103; lo_module_0_stmt_100336; lo_module_0_stmt_100600;
 lo_module_0_stmt_100833; lo_module_0_stmt_101055; lo_module_0_stmt_101821; lo_module_0_stmt_102041; lo_module_0_stmt_100104; lo_module_0_stmt_100337; lo_module_0_stmt_100601;
 lo_module_0_stmt_100834; lo_module_0_stmt_101056; lo_module_0_stmt_101876; lo_module_0_stmt_102096; lo_module_0_stmt_100105; lo_module_0_stmt_100338; lo_module_0_stmt_100602;
 lo_module_0_stmt_100835; lo_module_0_stmt_101057; lo_module_0_stmt_101931; lo_module_0_stmt_102151; lo_module_0_stmt_100106; lo_module_0_stmt_100339; lo_module_0_stmt_100603;
 lo_module_0_stmt_100836; lo_module_0_stmt_101058; lo_module_0_stmt_101779; lo_module_0_stmt_101999; lo_module_0_stmt_100664; lo_module_0_stmt_99896; lo_module_0_stmt_100167;
 lo_module_0_stmt_100168; lo_module_0_stmt_100388; lo_module_0_stmt_100665; lo_module_0_stmt_100885; lo_module_0_stmt_101107; lo_module_0_stmt_101834; lo_module_0_stmt_102054;
 lo_module_0_stmt_100169; lo_module_0_stmt_100389; lo_module_0_stmt_100666; lo_module_0_stmt_100886; lo_module_0_stmt_101108; lo_module_0_stmt_101889; lo_module_0_stmt_102109;
 lo_module_0_stmt_100170; lo_module_0_stmt_100390; lo_module_0_stmt_100667; lo_module_0_stmt_100887; lo_module_0_stmt_101109; lo_module_0_stmt_101944; lo_module_0_stmt_102164;
 lo_module_0_stmt_100171; lo_module_0_stmt_100391; lo_module_0_stmt_100668; lo_module_0_stmt_100888; lo_module_0_stmt_101110; lo_module_0_stmt_101765; lo_module_0_stmt_101985;
 lo_module_0_stmt_100594; lo_module_0_stmt_99882; lo_module_0_stmt_100097; lo_module_0_stmt_100098; lo_module_0_stmt_100332; lo_module_0_stmt_100595; lo_module_0_stmt_100829;
 lo_module_0_stmt_101051; lo_module_0_stmt_101820; lo_module_0_stmt_102040; lo_module_0_stmt_100099; lo_module_0_stmt_100333; lo_module_0_stmt_100596; lo_module_0_stmt_100830;
 lo_module_0_stmt_101052; lo_module_0_stmt_101875; lo_module_0_stmt_102095; lo_module_0_stmt_100100; lo_module_0_stmt_100334; lo_module_0_stmt_100597; lo_module_0_stmt_100831;
 lo_module_0_stmt_101053; lo_module_0_stmt_101930; lo_module_0_stmt_102150; lo_module_0_stmt_100101; lo_module_0_stmt_100335; lo_module_0_stmt_100598; lo_module_0_stmt_100832;
 lo_module_0_stmt_101054; lo_module_0_stmt_101769; lo_module_0_stmt_101989; lo_module_0_stmt_100614; lo_module_0_stmt_99886; lo_module_0_stmt_100117; lo_module_0_stmt_100118;
 lo_module_0_stmt_100348; lo_module_0_stmt_100615; lo_module_0_stmt_100845; lo_module_0_stmt_101067; lo_module_0_stmt_101824; lo_module_0_stmt_102044; lo_module_0_stmt_100119;
 lo_module_0_stmt_100349; lo_module_0_stmt_100616; lo_module_0_stmt_100846; lo_module_0_stmt_101068; lo_module_0_stmt_101879; lo_module_0_stmt_102099; lo_module_0_stmt_100120;
 lo_module_0_stmt_100350; lo_module_0_stmt_100617; lo_module_0_stmt_100847; lo_module_0_stmt_101069; lo_module_0_stmt_101934; lo_module_0_stmt_102154; lo_module_0_stmt_100121;
 lo_module_0_stmt_100351; lo_module_0_stmt_100618; lo_module_0_stmt_100848; lo_module_0_stmt_101070].
Definition positions : seq nat := [::
 101725; 101945; 100394; 99842; 99897; 99898; 100172;
 100395; 100669; 100891; 101780; 102000; 99899; 100173;
 100396; 100670; 100892; 101835; 102055; 99900; 100174;
 100397; 100671; 100893; 101890; 102110; 99901; 100175;
 100398; 100672; 100894; 101767; 101987; 100604; 99884;
 100107; 100108; 100340; 100605; 100837; 101059; 101822;
 102042; 100109; 100341; 100606; 100838; 101060; 101877;
 102097; 100110; 100342; 100607; 100839; 101061; 101932;
 102152; 100111; 100343; 100608; 100840; 101062; 101766;
 101986; 100599; 99883; 100102; 100103; 100336; 100600;
 100833; 101055; 101821; 102041; 100104; 100337; 100601;
 100834; 101056; 101876; 102096; 100105; 100338; 100602;
 100835; 101057; 101931; 102151; 100106; 100339; 100603;
 100836; 101058; 101779; 101999; 100664; 99896; 100167;
 100168; 100388; 100665; 100885; 101107; 101834; 102054;
 100169; 100389; 100666; 100886; 101108; 101889; 102109;
 100170; 100390; 100667; 100887; 101109; 101944; 102164;
 100171; 100391; 100668; 100888; 101110; 101765; 101985;
 100594; 99882; 100097; 100098; 100332; 100595; 100829;
 101051; 101820; 102040; 100099; 100333; 100596; 100830;
 101052; 101875; 102095; 100100; 100334; 100597; 100831;
 101053; 101930; 102150; 100101; 100335; 100598; 100832;
 101054; 101769; 101989; 100614; 99886; 100117; 100118;
 100348; 100615; 100845; 101067; 101824; 102044; 100119;
 100349; 100616; 100846; 101068; 101879; 102099; 100120;
 100350; 100617; 100847; 101069; 101934; 102154; 100121;
 100351; 100618; 100848; 101070].
Definition required : seq (VarOrder.T * nat) := [::
 ((973%num),64); ((972%num),64); ((2445%num),64); ((2888%num),64); ((2998%num),64); ((2887%num),64); ((3221%num),64);
 ((3331%num),64); ((3332%num),64); ((3388%num),64); ((2999%num),64); ((974%num),64); ((808%num),64); ((807%num),64);
 ((2444%num),64); ((2886%num),64); ((2885%num),64); ((3220%num),64); ((809%num),64); ((643%num),64); ((642%num),64);
 ((2443%num),64); ((2884%num),64); ((2883%num),64); ((3219%num),64); ((644%num),64); ((478%num),64); ((477%num),64);
 ((2442%num),64); ((2882%num),64); ((2881%num),64); ((3218%num),64); ((479%num),64); ((847%num),7); ((846%num),7);
 ((2277%num),7); ((2552%num),7); ((2914%num),7); ((2551%num),7); ((3053%num),7); ((3247%num),7); ((3248%num),7);
 ((3346%num),7); ((2915%num),7); ((848%num),7); ((682%num),7); ((681%num),7); ((2276%num),7); ((2550%num),7);
 ((2549%num),7); ((3052%num),7); ((683%num),7); ((517%num),7); ((516%num),7); ((2275%num),7); ((2548%num),7);
 ((2547%num),7); ((3051%num),7); ((518%num),7); ((352%num),7); ((351%num),7); ((2274%num),7); ((2546%num),7);
 ((2545%num),7); ((3050%num),7); ((353%num),7); ((850%num),3); ((849%num),3); ((2281%num),3); ((2560%num),3);
 ((2916%num),3); ((2559%num),3); ((3057%num),3); ((3249%num),3); ((3250%num),3); ((3347%num),3); ((2917%num),3);
 ((851%num),3); ((685%num),3); ((684%num),3); ((2280%num),3); ((2558%num),3); ((2557%num),3); ((3056%num),3);
 ((686%num),3); ((520%num),3); ((519%num),3); ((2279%num),3); ((2556%num),3); ((2555%num),3); ((3055%num),3);
 ((521%num),3); ((355%num),3); ((354%num),3); ((2278%num),3); ((2554%num),3); ((2553%num),3); ((3054%num),3);
 ((356%num),3); ((811%num),64); ((810%num),64); ((2229%num),64); ((2456%num),64); ((2889%num),64); ((2455%num),64);
 ((3005%num),64); ((3222%num),64); ((3224%num),64); ((3333%num),64); ((2891%num),64); ((812%num),64); ((646%num),64);
 ((645%num),64); ((2228%num),64); ((2454%num),64); ((2453%num),64); ((3004%num),64); ((647%num),64); ((481%num),64);
 ((480%num),64); ((2227%num),64); ((2452%num),64); ((2451%num),64); ((3003%num),64); ((482%num),64); ((316%num),64);
 ((315%num),64); ((2226%num),64); ((2449%num),64); ((2448%num),64); ((3001%num),64); ((317%num),64); ((853%num),1);
 ((852%num),1); ((2285%num),1); ((2568%num),1); ((2918%num),1); ((2567%num),1); ((3061%num),1); ((3251%num),1);
 ((3252%num),1); ((3348%num),1); ((2919%num),1); ((854%num),1); ((688%num),1); ((687%num),1); ((2284%num),1);
 ((2566%num),1); ((2565%num),1); ((3060%num),1); ((689%num),1); ((523%num),1); ((522%num),1); ((2283%num),1);
 ((2564%num),1); ((2563%num),1); ((3059%num),1); ((524%num),1); ((358%num),1); ((357%num),1); ((2282%num),1);
 ((2562%num),1); ((2561%num),1); ((3058%num),1); ((359%num),1); ((841%num),5); ((840%num),5); ((2269%num),5);
 ((2536%num),5); ((2910%num),5); ((2535%num),5); ((3045%num),5); ((3243%num),5); ((3244%num),5); ((3344%num),5);
 ((2911%num),5); ((842%num),5); ((676%num),5); ((675%num),5); ((2268%num),5); ((2534%num),5); ((2533%num),5);
 ((3044%num),5); ((677%num),5); ((511%num),5); ((510%num),5); ((2267%num),5); ((2532%num),5); ((2531%num),5);
 ((3043%num),5); ((512%num),5); ((346%num),5); ((345%num),5); ((2266%num),5); ((2530%num),5); ((2529%num),5);
 ((3042%num),5); ((347%num),5)].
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
End CSRPortQueuePushTypes.
