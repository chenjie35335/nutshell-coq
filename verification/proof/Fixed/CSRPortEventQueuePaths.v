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
From NutFixed Require Import PCPortQueue.
From NutFixed Require Import CSRPortEventQueueRead.
Module CSRPortEventQueuePaths.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortEventQueueRead.CSRPortEventQueueRead.
Definition inputA z:=match z with
 Flag0=>3355%num | Flag1=>3356%num | Flag2=>3357%num | Flag3=>3358%num | Flag4=>3359%num | Flag5=>3360%num | Flag6=>3361%num | Flag7=>3362%num | Flag8=>3363%num | Flag9=>3364%num | Flag10=>3365%num | Flag11=>3366%num | Flag12=>3367%num | Flag13=>3368%num | Flag14=>3369%num | Flag15=>3370%num | Flag16=>3371%num | Flag17=>3372%num | Flag18=>3373%num | Flag19=>3374%num | Flag20=>3375%num | Flag22=>3377%num | Flag24=>3379%num | Flag25=>3380%num | Flag26=>3381%num | Flag27=>3382%num end.
Definition inputB z:=match z with
 Flag0=>2933%num | Flag1=>2935%num | Flag2=>2937%num | Flag3=>2939%num | Flag4=>2941%num | Flag5=>2943%num | Flag6=>2945%num | Flag7=>2947%num | Flag8=>2949%num | Flag9=>2951%num | Flag10=>2953%num | Flag11=>2955%num | Flag12=>2957%num | Flag13=>2959%num | Flag14=>2961%num | Flag15=>2963%num | Flag16=>2965%num | Flag17=>2967%num | Flag18=>2969%num | Flag19=>2971%num | Flag20=>2973%num | Flag22=>2977%num | Flag24=>2981%num | Flag25=>2983%num | Flag26=>2985%num | Flag27=>2987%num end.
Definition input z (p:bool):=if p then inputA z else inputB z.
Definition targetA z:=match z with
 Flag0=>85380%num | Flag1=>85381%num | Flag2=>85382%num | Flag3=>85383%num | Flag4=>85384%num | Flag5=>85385%num | Flag6=>85386%num | Flag7=>85387%num | Flag8=>85388%num | Flag9=>85389%num | Flag10=>85390%num | Flag11=>85391%num | Flag12=>83951%num | Flag13=>83952%num | Flag14=>83953%num | Flag15=>83840%num | Flag16=>83955%num | Flag17=>83956%num | Flag18=>83957%num | Flag19=>83958%num | Flag20=>83959%num | Flag22=>83961%num | Flag24=>83963%num | Flag25=>85392%num | Flag26=>85393%num | Flag27=>83966%num end.
Definition targetB z:=match z with
 Flag0=>83994%num | Flag1=>83995%num | Flag2=>83996%num | Flag3=>83997%num | Flag4=>83998%num | Flag5=>83999%num | Flag6=>84000%num | Flag7=>84001%num | Flag8=>84002%num | Flag9=>84003%num | Flag10=>84004%num | Flag11=>84005%num | Flag12=>83895%num | Flag13=>83896%num | Flag14=>83897%num | Flag15=>83795%num | Flag16=>83899%num | Flag17=>83900%num | Flag18=>83901%num | Flag19=>83902%num | Flag20=>83903%num | Flag22=>83905%num | Flag24=>83907%num | Flag25=>84006%num | Flag26=>84007%num | Flag27=>83910%num end.
Definition target z (p:bool):=if p then targetA z else targetB z.
Definition pathA z:=match z with
 Flag0=>[::15743;13357;11748] | Flag1=>[::15742;13356;11747] | Flag2=>[::15741;13355;11746] | Flag3=>[::15740;13354;11745] | Flag4=>[::15739;13353;11744] | Flag5=>[::15738;13352;11743] | Flag6=>[::15737;13351;11742] | Flag7=>[::15736;13350;11741] | Flag8=>[::15735;13349;11740] | Flag9=>[::15734;13348;11739] | Flag10=>[::15733;13347;11738] | Flag11=>[::15732;13346;11737] | Flag12=>[::15731;13345] | Flag13=>[::15730;13344] | Flag14=>[::15729;13343] | Flag15=>[::15728;13342;11733] | Flag16=>[::15727;13341] | Flag17=>[::15726;13340] | Flag18=>[::15725;13339] | Flag19=>[::15724;13338] | Flag20=>[::15723;13337] | Flag22=>[::15721;13335] | Flag24=>[::15719;13333] | Flag25=>[::15718;13332;11723] | Flag26=>[::15717;13331;11722] | Flag27=>[::15716;13330] end.
Definition pathB z:=match z with
 Flag0=>[::15799;13413;13295] | Flag1=>[::15798;13412;13294] | Flag2=>[::15797;13411;13293] | Flag3=>[::15796;13410;13292] | Flag4=>[::15795;13409;13291] | Flag5=>[::15794;13408;13290] | Flag6=>[::15793;13407;13289] | Flag7=>[::15792;13406;13288] | Flag8=>[::15791;13405;13287] | Flag9=>[::15790;13404;13286] | Flag10=>[::15789;13403;13285] | Flag11=>[::15788;13402;13284] | Flag12=>[::15787;13401] | Flag13=>[::15786;13400] | Flag14=>[::15785;13399] | Flag15=>[::15784;13398;13280] | Flag16=>[::15783;13397] | Flag17=>[::15782;13396] | Flag18=>[::15781;13395] | Flag19=>[::15780;13394] | Flag20=>[::15779;13393] | Flag22=>[::15777;13391] | Flag24=>[::15775;13389] | Flag25=>[::15774;13388;13270] | Flag26=>[::15773;13387;13269] | Flag27=>[::15772;13386] end.
Definition path z (p:bool):=if p then pathA z else pathB z.
Definition fixed z:=match z with Flag0=>false | Flag1=>false | Flag2=>false | Flag3=>false | Flag4=>false | Flag5=>false | Flag6=>false | Flag7=>false | Flag8=>false | Flag9=>false | Flag10=>false | Flag11=>false | Flag12=>true | Flag13=>true | Flag14=>true | Flag15=>false | Flag16=>true | Flag17=>true | Flag18=>true | Flag19=>true | Flag20=>true | Flag22=>true | Flag24=>true | Flag25=>false | Flag26=>false | Flag27=>true end.
Definition zeros_at:seq VarOrder.T:=[::83951%num;83895%num;83952%num;83896%num;83953%num;83897%num;83955%num;83899%num;83956%num;83900%num;83957%num;83901%num;83958%num;83902%num;83959%num;83903%num;83961%num;83905%num;83963%num;83907%num;83966%num;83910%num].
Definition loc:=[::11736;13283;11735;13282;11734;13281;11732;13279;11731;13278;11730;13277;11729;13276;11728;13275;11726;13273;11724;13271;11721;13268].
Definition grounded j:=@Sfcnct VarOrder.T j (@Econst VarOrder.T (Fuint 1) [::false]).
Lemma locations:CheckerWiring.select loc=map grounded zeros_at.
Proof. vm_compute;reflexivity. Qed.
Lemma bounds:let n:=size lo_module_0_stmts in all (fun i=>i<n) loc.
Proof. vm_compute;reflexivity. Qed.
Lemma verified:all (fun i=>(~~KeyTrie.seen i regs) && check_wire S.table S.base i 1) zeros_at.
Proof. vm_compute;reflexivity. Qed.
Lemma paths z p:chain S.table S.base regs 1 (input z p) (target z p) (path z p).
Proof. destruct z,p;vm_compute;reflexivity. Qed.
Lemma included z p:fixed z=true -> target z p \in zeros_at.
Proof. destruct z,p;vm_compute;congruence. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Lemma member (a:VarOrder.T) (xs:seq VarOrder.T) : a \in xs -> List.In a xs.
Proof.
 elim:xs=>[|x xs IH];first by rewrite in_nil.
 rewrite in_cons. move/orP=>[/eqP Eq|Inc];[left;by symmetry|right;exact (IH Inc)].
Qed.
Definition data z p s:=if fixed z then [::false] else C.fit (Fuint 1) (Store.acc (target z p) s).
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma quiet n:List.In n zeros_at -> Store.acc n s=[::false].
Proof.
 move=> M. have /andP[Clean T]:=N.all_list_member _ _ _ _ verified M.
 have Member:List.In (grounded n) lo_module_0_stmts.
 { apply (selected_nth_member (@Sskip VarOrder.T) _ loc).
   - move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
   change (List.In (grounded n) (CheckerWiring.select loc)).
   rewrite locations. exact (List.in_map grounded _ _ M). }
 have [word [Ev Out]]:=S.connections snap _ _ (connection_pending _ _ Member Clean).
 change (Some [::false]=Some word) in Ev.
 by rewrite Out -(Some_inj Ev) (wire snap _ _ T).
Qed.
Theorem signal z p:Store.acc (input z p) s=data z p s.
Proof.
 rewrite (path_value snap _ _ _ _ (paths z p)) /data. case X:(fixed z);last reflexivity.
 by rewrite (quiet _ (member _ _ (included z p X))).
Qed.
End Snap.
Print Assumptions signal.
End CSRPortEventQueuePaths.
