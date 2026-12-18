From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.

From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CSRRegister CSRTypePath X0Logic MemoryLane.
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
 lo_module_0_stmt_30416; lo_module_0_stmt_30413; lo_module_0_stmt_30414;
 lo_module_0_stmt_30417; lo_module_0_stmt_30410; lo_module_0_stmt_30411;
 lo_module_0_stmt_30418; lo_module_0_stmt_30407; lo_module_0_stmt_30408;
 lo_module_0_stmt_30419; lo_module_0_stmt_30640; lo_module_0_stmt_30637;
 lo_module_0_stmt_30638; lo_module_0_stmt_30641; lo_module_0_stmt_30634;
 lo_module_0_stmt_30635; lo_module_0_stmt_30642; lo_module_0_stmt_30631;
 lo_module_0_stmt_30632; lo_module_0_stmt_30643; lo_module_0_stmt_30898;
 lo_module_0_stmt_30895; lo_module_0_stmt_30896; lo_module_0_stmt_30899;
 lo_module_0_stmt_30892; lo_module_0_stmt_30893; lo_module_0_stmt_30900;
 lo_module_0_stmt_30889; lo_module_0_stmt_30890; lo_module_0_stmt_30901;
 lo_module_0_stmt_31122; lo_module_0_stmt_31119; lo_module_0_stmt_31120;
 lo_module_0_stmt_31123; lo_module_0_stmt_31116; lo_module_0_stmt_31117;
 lo_module_0_stmt_31124; lo_module_0_stmt_31113; lo_module_0_stmt_31114;
 lo_module_0_stmt_31125; lo_module_0_stmt_31347; lo_module_0_stmt_31344;
 lo_module_0_stmt_31345; lo_module_0_stmt_31348; lo_module_0_stmt_31341;
 lo_module_0_stmt_31342; lo_module_0_stmt_31349; lo_module_0_stmt_31338;
 lo_module_0_stmt_31339; lo_module_0_stmt_31350; lo_module_0_stmt_31572;
 lo_module_0_stmt_31569; lo_module_0_stmt_31570; lo_module_0_stmt_31573;
 lo_module_0_stmt_31566; lo_module_0_stmt_31567; lo_module_0_stmt_31574;
 lo_module_0_stmt_31563; lo_module_0_stmt_31564; lo_module_0_stmt_31575;
 lo_module_0_stmt_31797; lo_module_0_stmt_31794; lo_module_0_stmt_31795;
 lo_module_0_stmt_31798; lo_module_0_stmt_31791; lo_module_0_stmt_31792;
 lo_module_0_stmt_31799; lo_module_0_stmt_31788; lo_module_0_stmt_31789;
 lo_module_0_stmt_31800; lo_module_0_stmt_32022; lo_module_0_stmt_32019;
 lo_module_0_stmt_32020; lo_module_0_stmt_32023; lo_module_0_stmt_32016;
 lo_module_0_stmt_32017; lo_module_0_stmt_32024; lo_module_0_stmt_32013;
 lo_module_0_stmt_32014; lo_module_0_stmt_32025; lo_module_0_stmt_27399;
 lo_module_0_stmt_27396; lo_module_0_stmt_27397; lo_module_0_stmt_27400;
 lo_module_0_stmt_27393; lo_module_0_stmt_27394; lo_module_0_stmt_27401;
 lo_module_0_stmt_27390; lo_module_0_stmt_27391; lo_module_0_stmt_27402;
 lo_module_0_stmt_27626; lo_module_0_stmt_27623; lo_module_0_stmt_27624;
 lo_module_0_stmt_27627; lo_module_0_stmt_27620; lo_module_0_stmt_27621;
 lo_module_0_stmt_27628; lo_module_0_stmt_27617; lo_module_0_stmt_27618;
 lo_module_0_stmt_27629; lo_module_0_stmt_27884; lo_module_0_stmt_27881;
 lo_module_0_stmt_27882; lo_module_0_stmt_27885; lo_module_0_stmt_27878;
 lo_module_0_stmt_27879; lo_module_0_stmt_27886; lo_module_0_stmt_27875;
 lo_module_0_stmt_27876; lo_module_0_stmt_27887; lo_module_0_stmt_28108;
 lo_module_0_stmt_28105; lo_module_0_stmt_28106; lo_module_0_stmt_28109;
 lo_module_0_stmt_28102; lo_module_0_stmt_28103; lo_module_0_stmt_28110;
 lo_module_0_stmt_28099; lo_module_0_stmt_28100; lo_module_0_stmt_28111;
 lo_module_0_stmt_28771; lo_module_0_stmt_28768; lo_module_0_stmt_28769;
 lo_module_0_stmt_28772; lo_module_0_stmt_28765; lo_module_0_stmt_28766;
 lo_module_0_stmt_28773; lo_module_0_stmt_28762; lo_module_0_stmt_28763;
 lo_module_0_stmt_28774; lo_module_0_stmt_28996; lo_module_0_stmt_28993;
 lo_module_0_stmt_28994; lo_module_0_stmt_28997; lo_module_0_stmt_28990;
 lo_module_0_stmt_28991; lo_module_0_stmt_28998; lo_module_0_stmt_28987;
 lo_module_0_stmt_28988; lo_module_0_stmt_28999; lo_module_0_stmt_29221;
 lo_module_0_stmt_29218; lo_module_0_stmt_29219; lo_module_0_stmt_29222;
 lo_module_0_stmt_29215; lo_module_0_stmt_29216; lo_module_0_stmt_29223;
 lo_module_0_stmt_29212; lo_module_0_stmt_29213; lo_module_0_stmt_29224;
 lo_module_0_stmt_29446; lo_module_0_stmt_29443; lo_module_0_stmt_29444;
 lo_module_0_stmt_29447; lo_module_0_stmt_29440; lo_module_0_stmt_29441;
 lo_module_0_stmt_29448; lo_module_0_stmt_29437; lo_module_0_stmt_29438;
 lo_module_0_stmt_29449; lo_module_0_stmt_29671; lo_module_0_stmt_29668;
 lo_module_0_stmt_29669; lo_module_0_stmt_29672; lo_module_0_stmt_29665;
 lo_module_0_stmt_29666; lo_module_0_stmt_29673; lo_module_0_stmt_29662;
 lo_module_0_stmt_29663; lo_module_0_stmt_29674; lo_module_0_stmt_29896;
 lo_module_0_stmt_29893; lo_module_0_stmt_29894; lo_module_0_stmt_29897;
 lo_module_0_stmt_29890; lo_module_0_stmt_29891; lo_module_0_stmt_29898;
 lo_module_0_stmt_29887; lo_module_0_stmt_29888; lo_module_0_stmt_29899;
 lo_module_0_stmt_30121; lo_module_0_stmt_30118; lo_module_0_stmt_30119;
 lo_module_0_stmt_30122; lo_module_0_stmt_30115; lo_module_0_stmt_30116;
 lo_module_0_stmt_30123; lo_module_0_stmt_30112; lo_module_0_stmt_30113;
 lo_module_0_stmt_30124].
Definition endpoints := [::
 lo_module_0_stmt_20744; lo_module_0_stmt_20807; lo_module_0_stmt_21564;
 lo_module_0_stmt_21565; lo_module_0_stmt_21566; lo_module_0_stmt_22554;
 lo_module_0_stmt_22575; lo_module_0_stmt_23221; lo_module_0_stmt_93852;
 lo_module_0_stmt_94237; lo_module_0_stmt_93000; lo_module_0_stmt_93322;
 lo_module_0_stmt_92391; lo_module_0_stmt_91736; lo_module_0_stmt_91723;
 lo_module_0_stmt_85604; lo_module_0_stmt_85805; lo_module_0_stmt_88493;
 lo_module_0_stmt_90175; lo_module_0_stmt_85602; lo_module_0_stmt_85803;
 lo_module_0_stmt_88490; lo_module_0_stmt_90172].
Definition positions := [::
 30416; 30413; 30414; 30417; 30410; 30411; 30418; 30407; 30408; 30419;
 30640; 30637; 30638; 30641; 30634; 30635; 30642; 30631; 30632; 30643;
 30898; 30895; 30896; 30899; 30892; 30893; 30900; 30889; 30890; 30901;
 31122; 31119; 31120; 31123; 31116; 31117; 31124; 31113; 31114; 31125;
 31347; 31344; 31345; 31348; 31341; 31342; 31349; 31338; 31339; 31350;
 31572; 31569; 31570; 31573; 31566; 31567; 31574; 31563; 31564; 31575;
 31797; 31794; 31795; 31798; 31791; 31792; 31799; 31788; 31789; 31800;
 32022; 32019; 32020; 32023; 32016; 32017; 32024; 32013; 32014; 32025;
 27399; 27396; 27397; 27400; 27393; 27394; 27401; 27390; 27391; 27402;
 27626; 27623; 27624; 27627; 27620; 27621; 27628; 27617; 27618; 27629;
 27884; 27881; 27882; 27885; 27878; 27879; 27886; 27875; 27876; 27887;
 28108; 28105; 28106; 28109; 28102; 28103; 28110; 28099; 28100; 28111;
 28771; 28768; 28769; 28772; 28765; 28766; 28773; 28762; 28763; 28774;
 28996; 28993; 28994; 28997; 28990; 28991; 28998; 28987; 28988; 28999;
 29221; 29218; 29219; 29222; 29215; 29216; 29223; 29212; 29213; 29224;
 29446; 29443; 29444; 29447; 29440; 29441; 29448; 29437; 29438; 29449;
 29671; 29668; 29669; 29672; 29665; 29666; 29673; 29662; 29663; 29674;
 29896; 29893; 29894; 29897; 29890; 29891; 29898; 29887; 29888; 29899;
 30121; 30118; 30119; 30122; 30115; 30116; 30123; 30112; 30113; 30124;
 52106; 52083; 52082; 52038; 52022; 51727; 51220; 51198; 51197; 51185;
 51169; 50874; 48117; 48094; 48093; 48049; 48033; 47738; 47169; 47147;
 47146; 47134; 47118; 46823; 45243; 45222; 45221; 45209; 45193; 44898;
 41750; 41729; 41728; 41716; 41700; 41405; 41397; 41376; 41375; 41363;
 41347; 41052; 41041; 41019; 41018; 41006; 40990; 40695; 41040; 51683;
 51556; 51555; 51541; 51525; 51230; 50832; 50706; 50705; 50691; 50675;
 50380; 47660; 47508; 47507; 47493; 47477; 47182; 46781; 46653; 46652;
 46638; 46622; 46327; 44857; 44733; 44732; 44718; 44702; 44407; 44366;
 44243; 44242; 44228; 44212; 43917; 40654; 40531; 40530; 40516; 40500;
 40205; 40164; 40041; 40040; 40026; 40010; 39715; 39674; 39548; 39547;
 39533; 39517; 39222; 39181; 39055; 39054; 39040; 39024; 38729; 38686;
 38559; 38558; 38543; 38527; 38219; 38685; 20744; 20807; 21564; 21565;
 21566; 22554; 22575; 23221; 93852; 94237; 93000; 93322; 92391; 91736;
 91723; 85604; 85805; 88493; 90175; 85602; 85803; 88490; 90172].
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
Definition wires := [::75994%num;9942%num;10103%num;10112%num].
Definition comparisons := [::10108%num;10109%num;10115%num;10116%num].
Lemma checked :
 let a := CheckerSnapshot.CheckerSnapshot.table in let b := CheckerSnapshot.CheckerSnapshot.base in
 all (fun v => CheckerRows.CheckerRows.check_wire a b v 1) wires &&
 all (fun v => CheckerSnapshot.CheckerSnapshot.lookup v a == Some true) comparisons.
Proof. vm_compute. reflexivity. Qed.
Lemma frame :
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 76622%num) nut_pending /\
 all (LoFormalExecutionFacts.LoFormalExecutionFacts.outside_targets 76623%num) nut_pending.
Proof. rewrite /nut_pending -indexed_pending_exact. vm_compute. by split. Qed.
Definition drive v := @Emux VarOrder.T (ref 76042%num) bit0 (ref v).
Lemma capture : CSRRegister.CSRRegister.binding lo_module_0_stmts 76622%num 1 76043%num 21567 22870 (drive 76624%num).
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma delay : CSRRegister.CSRRegister.binding lo_module_0_stmts 76623%num 1 76043%num 21568 22871 (drive 76622%num).
Proof. vm_compute. repeat split; reflexivity. Qed.
End MemoryCertificate.
