From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import UpdatedStatic CheckerRows CheckerSnapshot CSRRegister CSRTypePath X0Logic MemoryLane.
Module MemoryCertificate.
Import X0Logic.X0Logic MemoryLane.MemoryLane.
Definition stores := [::
 Lane 19183%num 52573%num 52579%num 52622%num 52623%num 52667%num 52669%num 52668%num 52685%num 52868%num;
 Lane 52578%num 53286%num 53292%num 53331%num 53332%num 53344%num 53346%num 53345%num 53362%num 53545%num;
 Lane 53291%num 56287%num 56293%num 56336%num 56337%num 56381%num 56383%num 56382%num 56399%num 56582%num;
 Lane 56292%num 57044%num 57050%num 57088%num 57089%num 57101%num 57103%num 57102%num 57119%num 57302%num;
 Lane 57049%num 58815%num 58821%num 58858%num 58859%num 58871%num 58873%num 58872%num 58889%num 59072%num;
 Lane 58820%num 62106%num 62112%num 62149%num 62150%num 62162%num 62164%num 62163%num 62180%num 62363%num;
 Lane 62111%num 62369%num 62375%num 62412%num 62413%num 62425%num 62427%num 62426%num 62443%num 62626%num;
 Lane 62374%num 62631%num 62634%num 62671%num 62672%num 62684%num 62686%num 62685%num 62702%num 62885%num].
Definition loads := [::
 Lane 19187%num 52876%num 52948%num 53061%num 53062%num 53078%num 53080%num 53079%num 53095%num 53278%num;
 Lane 52947%num 53552%num 53624%num 53735%num 53736%num 53751%num 53753%num 53752%num 53768%num 53951%num;
 Lane 53623%num 56615%num 56687%num 56819%num 56820%num 56835%num 56837%num 56836%num 56852%num 57035%num;
 Lane 56686%num 57309%num 57381%num 57491%num 57492%num 57507%num 57509%num 57508%num 57524%num 57707%num;
 Lane 57380%num 59078%num 59150%num 59257%num 59258%num 59273%num 59275%num 59274%num 59290%num 59473%num;
 Lane 59149%num 59479%num 59551%num 59657%num 59658%num 59673%num 59675%num 59674%num 59690%num 59873%num;
 Lane 59550%num 62891%num 62963%num 63069%num 63070%num 63085%num 63087%num 63086%num 63102%num 63285%num;
 Lane 62962%num 63291%num 63363%num 63469%num 63470%num 63485%num 63487%num 63486%num 63502%num 63685%num;
 Lane 63362%num 63691%num 63763%num 63872%num 63873%num 63888%num 63890%num 63889%num 63905%num 64088%num;
 Lane 63762%num 64094%num 64166%num 64275%num 64276%num 64291%num 64293%num 64292%num 64308%num 64491%num;
 Lane 64165%num 64497%num 64566%num 64662%num 64663%num 64678%num 64680%num 64679%num 64695%num 64878%num].
Definition widths := [::
 lo_module_0_stmt_30410; lo_module_0_stmt_30407; lo_module_0_stmt_30408;
 lo_module_0_stmt_30411; lo_module_0_stmt_30404; lo_module_0_stmt_30405;
 lo_module_0_stmt_30412; lo_module_0_stmt_30401; lo_module_0_stmt_30402;
 lo_module_0_stmt_30413; lo_module_0_stmt_30634; lo_module_0_stmt_30631;
 lo_module_0_stmt_30632; lo_module_0_stmt_30635; lo_module_0_stmt_30628;
 lo_module_0_stmt_30629; lo_module_0_stmt_30636; lo_module_0_stmt_30625;
 lo_module_0_stmt_30626; lo_module_0_stmt_30637; lo_module_0_stmt_30892;
 lo_module_0_stmt_30889; lo_module_0_stmt_30890; lo_module_0_stmt_30893;
 lo_module_0_stmt_30886; lo_module_0_stmt_30887; lo_module_0_stmt_30894;
 lo_module_0_stmt_30883; lo_module_0_stmt_30884; lo_module_0_stmt_30895;
 lo_module_0_stmt_31116; lo_module_0_stmt_31113; lo_module_0_stmt_31114;
 lo_module_0_stmt_31117; lo_module_0_stmt_31110; lo_module_0_stmt_31111;
 lo_module_0_stmt_31118; lo_module_0_stmt_31107; lo_module_0_stmt_31108;
 lo_module_0_stmt_31119; lo_module_0_stmt_31341; lo_module_0_stmt_31338;
 lo_module_0_stmt_31339; lo_module_0_stmt_31342; lo_module_0_stmt_31335;
 lo_module_0_stmt_31336; lo_module_0_stmt_31343; lo_module_0_stmt_31332;
 lo_module_0_stmt_31333; lo_module_0_stmt_31344; lo_module_0_stmt_31566;
 lo_module_0_stmt_31563; lo_module_0_stmt_31564; lo_module_0_stmt_31567;
 lo_module_0_stmt_31560; lo_module_0_stmt_31561; lo_module_0_stmt_31568;
 lo_module_0_stmt_31557; lo_module_0_stmt_31558; lo_module_0_stmt_31569;
 lo_module_0_stmt_31791; lo_module_0_stmt_31788; lo_module_0_stmt_31789;
 lo_module_0_stmt_31792; lo_module_0_stmt_31785; lo_module_0_stmt_31786;
 lo_module_0_stmt_31793; lo_module_0_stmt_31782; lo_module_0_stmt_31783;
 lo_module_0_stmt_31794; lo_module_0_stmt_32016; lo_module_0_stmt_32013;
 lo_module_0_stmt_32014; lo_module_0_stmt_32017; lo_module_0_stmt_32010;
 lo_module_0_stmt_32011; lo_module_0_stmt_32018; lo_module_0_stmt_32007;
 lo_module_0_stmt_32008; lo_module_0_stmt_32019; lo_module_0_stmt_27393;
 lo_module_0_stmt_27390; lo_module_0_stmt_27391; lo_module_0_stmt_27394;
 lo_module_0_stmt_27387; lo_module_0_stmt_27388; lo_module_0_stmt_27395;
 lo_module_0_stmt_27384; lo_module_0_stmt_27385; lo_module_0_stmt_27396;
 lo_module_0_stmt_27620; lo_module_0_stmt_27617; lo_module_0_stmt_27618;
 lo_module_0_stmt_27621; lo_module_0_stmt_27614; lo_module_0_stmt_27615;
 lo_module_0_stmt_27622; lo_module_0_stmt_27611; lo_module_0_stmt_27612;
 lo_module_0_stmt_27623; lo_module_0_stmt_27878; lo_module_0_stmt_27875;
 lo_module_0_stmt_27876; lo_module_0_stmt_27879; lo_module_0_stmt_27872;
 lo_module_0_stmt_27873; lo_module_0_stmt_27880; lo_module_0_stmt_27869;
 lo_module_0_stmt_27870; lo_module_0_stmt_27881; lo_module_0_stmt_28102;
 lo_module_0_stmt_28099; lo_module_0_stmt_28100; lo_module_0_stmt_28103;
 lo_module_0_stmt_28096; lo_module_0_stmt_28097; lo_module_0_stmt_28104;
 lo_module_0_stmt_28093; lo_module_0_stmt_28094; lo_module_0_stmt_28105;
 lo_module_0_stmt_28765; lo_module_0_stmt_28762; lo_module_0_stmt_28763;
 lo_module_0_stmt_28766; lo_module_0_stmt_28759; lo_module_0_stmt_28760;
 lo_module_0_stmt_28767; lo_module_0_stmt_28756; lo_module_0_stmt_28757;
 lo_module_0_stmt_28768; lo_module_0_stmt_28990; lo_module_0_stmt_28987;
 lo_module_0_stmt_28988; lo_module_0_stmt_28991; lo_module_0_stmt_28984;
 lo_module_0_stmt_28985; lo_module_0_stmt_28992; lo_module_0_stmt_28981;
 lo_module_0_stmt_28982; lo_module_0_stmt_28993; lo_module_0_stmt_29215;
 lo_module_0_stmt_29212; lo_module_0_stmt_29213; lo_module_0_stmt_29216;
 lo_module_0_stmt_29209; lo_module_0_stmt_29210; lo_module_0_stmt_29217;
 lo_module_0_stmt_29206; lo_module_0_stmt_29207; lo_module_0_stmt_29218;
 lo_module_0_stmt_29440; lo_module_0_stmt_29437; lo_module_0_stmt_29438;
 lo_module_0_stmt_29441; lo_module_0_stmt_29434; lo_module_0_stmt_29435;
 lo_module_0_stmt_29442; lo_module_0_stmt_29431; lo_module_0_stmt_29432;
 lo_module_0_stmt_29443; lo_module_0_stmt_29665; lo_module_0_stmt_29662;
 lo_module_0_stmt_29663; lo_module_0_stmt_29666; lo_module_0_stmt_29659;
 lo_module_0_stmt_29660; lo_module_0_stmt_29667; lo_module_0_stmt_29656;
 lo_module_0_stmt_29657; lo_module_0_stmt_29668; lo_module_0_stmt_29890;
 lo_module_0_stmt_29887; lo_module_0_stmt_29888; lo_module_0_stmt_29891;
 lo_module_0_stmt_29884; lo_module_0_stmt_29885; lo_module_0_stmt_29892;
 lo_module_0_stmt_29881; lo_module_0_stmt_29882; lo_module_0_stmt_29893;
 lo_module_0_stmt_30115; lo_module_0_stmt_30112; lo_module_0_stmt_30113;
 lo_module_0_stmt_30116; lo_module_0_stmt_30109; lo_module_0_stmt_30110;
 lo_module_0_stmt_30117; lo_module_0_stmt_30106; lo_module_0_stmt_30107;
 lo_module_0_stmt_30118].
Definition endpoints := [::
 lo_module_0_stmt_20738; lo_module_0_stmt_20801; lo_module_0_stmt_21558;
 lo_module_0_stmt_21559; lo_module_0_stmt_21560; lo_module_0_stmt_22548;
 lo_module_0_stmt_22569; lo_module_0_stmt_23215; lo_module_0_stmt_93834;
 lo_module_0_stmt_94219; lo_module_0_stmt_92982; lo_module_0_stmt_93304;
 lo_module_0_stmt_92373; lo_module_0_stmt_91718; lo_module_0_stmt_91705;
 lo_module_0_stmt_85586; lo_module_0_stmt_85787; lo_module_0_stmt_88475;
 lo_module_0_stmt_90157; lo_module_0_stmt_85584; lo_module_0_stmt_85785;
 lo_module_0_stmt_88472; lo_module_0_stmt_90154].
Definition positions := [::
 30410; 30407; 30408; 30411; 30404; 30405; 30412; 30401; 30402; 30413;
 30634; 30631; 30632; 30635; 30628; 30629; 30636; 30625; 30626; 30637;
 30892; 30889; 30890; 30893; 30886; 30887; 30894; 30883; 30884; 30895;
 31116; 31113; 31114; 31117; 31110; 31111; 31118; 31107; 31108; 31119;
 31341; 31338; 31339; 31342; 31335; 31336; 31343; 31332; 31333; 31344;
 31566; 31563; 31564; 31567; 31560; 31561; 31568; 31557; 31558; 31569;
 31791; 31788; 31789; 31792; 31785; 31786; 31793; 31782; 31783; 31794;
 32016; 32013; 32014; 32017; 32010; 32011; 32018; 32007; 32008; 32019;
 27393; 27390; 27391; 27394; 27387; 27388; 27395; 27384; 27385; 27396;
 27620; 27617; 27618; 27621; 27614; 27615; 27622; 27611; 27612; 27623;
 27878; 27875; 27876; 27879; 27872; 27873; 27880; 27869; 27870; 27881;
 28102; 28099; 28100; 28103; 28096; 28097; 28104; 28093; 28094; 28105;
 28765; 28762; 28763; 28766; 28759; 28760; 28767; 28756; 28757; 28768;
 28990; 28987; 28988; 28991; 28984; 28985; 28992; 28981; 28982; 28993;
 29215; 29212; 29213; 29216; 29209; 29210; 29217; 29206; 29207; 29218;
 29440; 29437; 29438; 29441; 29434; 29435; 29442; 29431; 29432; 29443;
 29665; 29662; 29663; 29666; 29659; 29660; 29667; 29656; 29657; 29668;
 29890; 29887; 29888; 29891; 29884; 29885; 29892; 29881; 29882; 29893;
 30115; 30112; 30113; 30116; 30109; 30110; 30117; 30106; 30107; 30118;
 52088; 52065; 52064; 52020; 52004; 51709; 51202; 51180; 51179; 51167;
 51151; 50856; 48099; 48076; 48075; 48031; 48015; 47720; 47151; 47129;
 47128; 47116; 47100; 46805; 45225; 45204; 45203; 45191; 45175; 44880;
 41732; 41711; 41710; 41698; 41682; 41387; 41379; 41358; 41357; 41345;
 41329; 41034; 41023; 41001; 41000; 40988; 40972; 40677; 41022; 51665;
 51538; 51537; 51523; 51507; 51212; 50814; 50688; 50687; 50673; 50657;
 50362; 47642; 47490; 47489; 47475; 47459; 47164; 46763; 46635; 46634;
 46620; 46604; 46309; 44839; 44715; 44714; 44700; 44684; 44389; 44348;
 44225; 44224; 44210; 44194; 43899; 40636; 40513; 40512; 40498; 40482;
 40187; 40146; 40023; 40022; 40008; 39992; 39697; 39656; 39530; 39529;
 39515; 39499; 39204; 39163; 39037; 39036; 39022; 39006; 38711; 38668;
 38541; 38540; 38525; 38509; 38201; 38667; 20738; 20801; 21558; 21559;
 21560; 22548; 22569; 23215; 93834; 94219; 92982; 93304; 92373; 91718;
 91705; 85586; 85787; 88475; 90157; 85584; 85785; 88472; 90154].
Definition selected := widths ++ tree stores 19182%num ++ tree loads 19186%num ++ endpoints.
Definition supported (st:C.stmt) := match st with
 | Snode _ _ => true | Sfcnct v _ => ~~ (v \in C.reg_ids lo_module_0_stmts)
 | _ => false end.
Lemma actual : map (nth (@Sskip VarOrder.T) lo_module_0_stmts) positions = selected.
Proof. vm_compute. reflexivity. Qed.
Lemma bounded : let n := size lo_module_0_stmts in all (fun i => i < n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma supported_all : all supported selected.
Proof. vm_compute. reflexivity. Qed.
Lemma ready : CSRTypePath.CSRTypePath.ready [::] widths.
Proof. vm_compute. reflexivity. Qed.
Lemma typed :
 let ids := CSRTypePath.CSRTypePath.outputs [::] widths in
 let te := CSRTypePath.CSRTypePath.infer (TE.empty _) widths in
 all (fun r => (aligned r \in ids) && (TE.vtyp (aligned r) te == Fuint 1)) (stores ++ loads).
Proof. vm_compute. reflexivity. Qed.
Definition wires := [::75982%num;9942%num;10103%num;10112%num].
Definition comparisons := [::10108%num;10109%num;10115%num;10116%num].
Lemma checked :
 let a := CheckerSnapshot.CheckerSnapshot.table in let b := CheckerSnapshot.CheckerSnapshot.base in
 all (fun v => CheckerRows.CheckerRows.check_wire a b v 1) wires &&
 all (fun v => CheckerSnapshot.CheckerSnapshot.lookup v a == Some true) comparisons.
Proof. vm_compute. reflexivity. Qed.
Lemma frame :
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 76610%num) nut_pending /\
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 76611%num) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. by split. Qed.
Definition drive v := @Emux VarOrder.T (ref 76030%num) bit0 (ref v).
Lemma capture : CSRRegister.CSRRegister.binding lo_module_0_stmts 76610%num 1 76031%num 21561 22864 (drive 76612%num).
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma delay : CSRRegister.CSRRegister.binding lo_module_0_stmts 76611%num 1 76031%num 21562 22865 (drive 76610%num).
Proof. vm_compute. repeat split; reflexivity. Qed.
End MemoryCertificate.
