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
 lo_module_0_stmt_101707; lo_module_0_stmt_101927; lo_module_0_stmt_100376; lo_module_0_stmt_99824; lo_module_0_stmt_99879; lo_module_0_stmt_99880; lo_module_0_stmt_100154;
 lo_module_0_stmt_100377; lo_module_0_stmt_100651; lo_module_0_stmt_100873; lo_module_0_stmt_101762; lo_module_0_stmt_101982; lo_module_0_stmt_99881; lo_module_0_stmt_100155;
 lo_module_0_stmt_100378; lo_module_0_stmt_100652; lo_module_0_stmt_100874; lo_module_0_stmt_101817; lo_module_0_stmt_102037; lo_module_0_stmt_99882; lo_module_0_stmt_100156;
 lo_module_0_stmt_100379; lo_module_0_stmt_100653; lo_module_0_stmt_100875; lo_module_0_stmt_101872; lo_module_0_stmt_102092; lo_module_0_stmt_99883; lo_module_0_stmt_100157;
 lo_module_0_stmt_100380; lo_module_0_stmt_100654; lo_module_0_stmt_100876; lo_module_0_stmt_101749; lo_module_0_stmt_101969; lo_module_0_stmt_100586; lo_module_0_stmt_99866;
 lo_module_0_stmt_100089; lo_module_0_stmt_100090; lo_module_0_stmt_100322; lo_module_0_stmt_100587; lo_module_0_stmt_100819; lo_module_0_stmt_101041; lo_module_0_stmt_101804;
 lo_module_0_stmt_102024; lo_module_0_stmt_100091; lo_module_0_stmt_100323; lo_module_0_stmt_100588; lo_module_0_stmt_100820; lo_module_0_stmt_101042; lo_module_0_stmt_101859;
 lo_module_0_stmt_102079; lo_module_0_stmt_100092; lo_module_0_stmt_100324; lo_module_0_stmt_100589; lo_module_0_stmt_100821; lo_module_0_stmt_101043; lo_module_0_stmt_101914;
 lo_module_0_stmt_102134; lo_module_0_stmt_100093; lo_module_0_stmt_100325; lo_module_0_stmt_100590; lo_module_0_stmt_100822; lo_module_0_stmt_101044; lo_module_0_stmt_101748;
 lo_module_0_stmt_101968; lo_module_0_stmt_100581; lo_module_0_stmt_99865; lo_module_0_stmt_100084; lo_module_0_stmt_100085; lo_module_0_stmt_100318; lo_module_0_stmt_100582;
 lo_module_0_stmt_100815; lo_module_0_stmt_101037; lo_module_0_stmt_101803; lo_module_0_stmt_102023; lo_module_0_stmt_100086; lo_module_0_stmt_100319; lo_module_0_stmt_100583;
 lo_module_0_stmt_100816; lo_module_0_stmt_101038; lo_module_0_stmt_101858; lo_module_0_stmt_102078; lo_module_0_stmt_100087; lo_module_0_stmt_100320; lo_module_0_stmt_100584;
 lo_module_0_stmt_100817; lo_module_0_stmt_101039; lo_module_0_stmt_101913; lo_module_0_stmt_102133; lo_module_0_stmt_100088; lo_module_0_stmt_100321; lo_module_0_stmt_100585;
 lo_module_0_stmt_100818; lo_module_0_stmt_101040; lo_module_0_stmt_101761; lo_module_0_stmt_101981; lo_module_0_stmt_100646; lo_module_0_stmt_99878; lo_module_0_stmt_100149;
 lo_module_0_stmt_100150; lo_module_0_stmt_100370; lo_module_0_stmt_100647; lo_module_0_stmt_100867; lo_module_0_stmt_101089; lo_module_0_stmt_101816; lo_module_0_stmt_102036;
 lo_module_0_stmt_100151; lo_module_0_stmt_100371; lo_module_0_stmt_100648; lo_module_0_stmt_100868; lo_module_0_stmt_101090; lo_module_0_stmt_101871; lo_module_0_stmt_102091;
 lo_module_0_stmt_100152; lo_module_0_stmt_100372; lo_module_0_stmt_100649; lo_module_0_stmt_100869; lo_module_0_stmt_101091; lo_module_0_stmt_101926; lo_module_0_stmt_102146;
 lo_module_0_stmt_100153; lo_module_0_stmt_100373; lo_module_0_stmt_100650; lo_module_0_stmt_100870; lo_module_0_stmt_101092; lo_module_0_stmt_101747; lo_module_0_stmt_101967;
 lo_module_0_stmt_100576; lo_module_0_stmt_99864; lo_module_0_stmt_100079; lo_module_0_stmt_100080; lo_module_0_stmt_100314; lo_module_0_stmt_100577; lo_module_0_stmt_100811;
 lo_module_0_stmt_101033; lo_module_0_stmt_101802; lo_module_0_stmt_102022; lo_module_0_stmt_100081; lo_module_0_stmt_100315; lo_module_0_stmt_100578; lo_module_0_stmt_100812;
 lo_module_0_stmt_101034; lo_module_0_stmt_101857; lo_module_0_stmt_102077; lo_module_0_stmt_100082; lo_module_0_stmt_100316; lo_module_0_stmt_100579; lo_module_0_stmt_100813;
 lo_module_0_stmt_101035; lo_module_0_stmt_101912; lo_module_0_stmt_102132; lo_module_0_stmt_100083; lo_module_0_stmt_100317; lo_module_0_stmt_100580; lo_module_0_stmt_100814;
 lo_module_0_stmt_101036; lo_module_0_stmt_101751; lo_module_0_stmt_101971; lo_module_0_stmt_100596; lo_module_0_stmt_99868; lo_module_0_stmt_100099; lo_module_0_stmt_100100;
 lo_module_0_stmt_100330; lo_module_0_stmt_100597; lo_module_0_stmt_100827; lo_module_0_stmt_101049; lo_module_0_stmt_101806; lo_module_0_stmt_102026; lo_module_0_stmt_100101;
 lo_module_0_stmt_100331; lo_module_0_stmt_100598; lo_module_0_stmt_100828; lo_module_0_stmt_101050; lo_module_0_stmt_101861; lo_module_0_stmt_102081; lo_module_0_stmt_100102;
 lo_module_0_stmt_100332; lo_module_0_stmt_100599; lo_module_0_stmt_100829; lo_module_0_stmt_101051; lo_module_0_stmt_101916; lo_module_0_stmt_102136; lo_module_0_stmt_100103;
 lo_module_0_stmt_100333; lo_module_0_stmt_100600; lo_module_0_stmt_100830; lo_module_0_stmt_101052].
Definition positions : seq nat := [::
 101707; 101927; 100376; 99824; 99879; 99880; 100154;
 100377; 100651; 100873; 101762; 101982; 99881; 100155;
 100378; 100652; 100874; 101817; 102037; 99882; 100156;
 100379; 100653; 100875; 101872; 102092; 99883; 100157;
 100380; 100654; 100876; 101749; 101969; 100586; 99866;
 100089; 100090; 100322; 100587; 100819; 101041; 101804;
 102024; 100091; 100323; 100588; 100820; 101042; 101859;
 102079; 100092; 100324; 100589; 100821; 101043; 101914;
 102134; 100093; 100325; 100590; 100822; 101044; 101748;
 101968; 100581; 99865; 100084; 100085; 100318; 100582;
 100815; 101037; 101803; 102023; 100086; 100319; 100583;
 100816; 101038; 101858; 102078; 100087; 100320; 100584;
 100817; 101039; 101913; 102133; 100088; 100321; 100585;
 100818; 101040; 101761; 101981; 100646; 99878; 100149;
 100150; 100370; 100647; 100867; 101089; 101816; 102036;
 100151; 100371; 100648; 100868; 101090; 101871; 102091;
 100152; 100372; 100649; 100869; 101091; 101926; 102146;
 100153; 100373; 100650; 100870; 101092; 101747; 101967;
 100576; 99864; 100079; 100080; 100314; 100577; 100811;
 101033; 101802; 102022; 100081; 100315; 100578; 100812;
 101034; 101857; 102077; 100082; 100316; 100579; 100813;
 101035; 101912; 102132; 100083; 100317; 100580; 100814;
 101036; 101751; 101971; 100596; 99868; 100099; 100100;
 100330; 100597; 100827; 101049; 101806; 102026; 100101;
 100331; 100598; 100828; 101050; 101861; 102081; 100102;
 100332; 100599; 100829; 101051; 101916; 102136; 100103;
 100333; 100600; 100830; 101052].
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
