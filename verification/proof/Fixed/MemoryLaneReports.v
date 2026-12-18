From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring ForwardNodes.
From NutProof Require Import ParameterizedRFTransitionCone TypeFlowCertificates.
From NutProof Require LoExpressionFacts.
Import CheckerRows.CheckerRows ForwardNodes.ForwardNodes.

From NutFixed Require Import RFPortJointReportBit.
From NutFixed Require Import RFPortJointReportRows.
From NutFixed Require Import RFPortJointReportStep RFPortJointReportTree.
Module MemoryLaneReports.
Import CSRRead RFJointReportRows RFJointReportBit RFJointReportStep.
Definition stores:=[::
 (Row 52573%num 52579%num 52868%num 52667%num 52685%num 52668%num 52669%num 52623%num 52622%num 52869%num 70632%num 70634%num 70678%num 70680%num 70681%num,19183%num);
 (Row 53286%num 53292%num 53545%num 53344%num 53362%num 53345%num 53346%num 53332%num 53331%num 53546%num 70633%num 70636%num 70679%num 70683%num 70684%num,52578%num);
 (Row 56287%num 56293%num 56582%num 56381%num 56399%num 56382%num 56383%num 56337%num 56336%num 56583%num 70635%num 70638%num 70682%num 70686%num 70687%num,53291%num);
 (Row 57044%num 57050%num 57302%num 57101%num 57119%num 57102%num 57103%num 57089%num 57088%num 57303%num 70637%num 70640%num 70685%num 70689%num 70690%num,56292%num);
 (Row 58815%num 58821%num 59072%num 58871%num 58889%num 58872%num 58873%num 58859%num 58858%num 59073%num 70639%num 70642%num 70688%num 70692%num 70693%num,57049%num);
 (Row 62106%num 62112%num 62363%num 62162%num 62180%num 62163%num 62164%num 62150%num 62149%num 62364%num 70641%num 70644%num 70691%num 70695%num 70696%num,58820%num);
 (Row 62369%num 62375%num 62626%num 62425%num 62443%num 62426%num 62427%num 62413%num 62412%num 62627%num 70643%num 70646%num 70694%num 70698%num 70699%num,62111%num);
 (Row 62631%num 62634%num 62885%num 62684%num 62702%num 62685%num 62686%num 62672%num 62671%num 62886%num 70645%num 70647%num 70697%num 70700%num 70701%num,62374%num)].
Definition loads:=[::
 (Row 52876%num 52948%num 53278%num 53078%num 53095%num 53079%num 53080%num 53062%num 53061%num 53279%num 70652%num 70654%num 72339%num 72341%num 72342%num,19187%num);
 (Row 53552%num 53624%num 53951%num 53751%num 53768%num 53752%num 53753%num 53736%num 53735%num 53952%num 70653%num 70656%num 72340%num 72344%num 72345%num,52947%num);
 (Row 56615%num 56687%num 57035%num 56835%num 56852%num 56836%num 56837%num 56820%num 56819%num 57036%num 70655%num 70658%num 72343%num 72347%num 72348%num,53623%num);
 (Row 57309%num 57381%num 57707%num 57507%num 57524%num 57508%num 57509%num 57492%num 57491%num 57708%num 70657%num 70660%num 72346%num 72350%num 72351%num,56686%num);
 (Row 59078%num 59150%num 59473%num 59273%num 59290%num 59274%num 59275%num 59258%num 59257%num 59474%num 70659%num 70662%num 72349%num 72353%num 72354%num,57380%num);
 (Row 59479%num 59551%num 59873%num 59673%num 59690%num 59674%num 59675%num 59658%num 59657%num 59874%num 70661%num 70664%num 72352%num 72356%num 72357%num,59149%num);
 (Row 62891%num 62963%num 63285%num 63085%num 63102%num 63086%num 63087%num 63070%num 63069%num 63286%num 70663%num 70666%num 72355%num 72359%num 72360%num,59550%num);
 (Row 63291%num 63363%num 63685%num 63485%num 63502%num 63486%num 63487%num 63470%num 63469%num 63686%num 70665%num 70668%num 72358%num 72362%num 72363%num,62962%num);
 (Row 63691%num 63763%num 64088%num 63888%num 63905%num 63889%num 63890%num 63873%num 63872%num 64089%num 70667%num 70670%num 72361%num 72365%num 72366%num,63362%num);
 (Row 64094%num 64166%num 64491%num 64291%num 64308%num 64292%num 64293%num 64276%num 64275%num 64492%num 70669%num 70672%num 72364%num 72368%num 72369%num,63762%num);
 (Row 64497%num 64566%num 64878%num 64678%num 64695%num 64679%num 64680%num 64663%num 64662%num 64879%num 70671%num 70673%num 72367%num 72370%num 72371%num,64165%num)].
Definition ranked (load:bool):=if load then loads else stores.
Definition bank load:=map fst (ranked load).
Definition mis_node (load:bool):=if load then 70649%num else 70629%num.
Definition page_node (load:bool):=if load then 72336%num else 70675%num.
Definition valid_node (load:bool):=if load then 19044%num else 19042%num.
Definition anchor (load:bool):=if load then 19186%num else 19182%num.
Definition mbase (load:bool):=if load then 70651%num else 70631%num.
Definition pbase (load:bool):=if load then 72338%num else 70677%num.
Definition mport (load:bool):=if load then 70650%num else 70630%num.
Definition pport (load:bool):=if load then 72337%num else 70676%num.
Definition top (z:id) (l:seq (row*id)):=if l is a::_ then a.2 else z.
Definition root (k:row->id) z (l:seq (row*id)):=if l is a::_ then k a.1 else z.
Fixpoint checks m p v (l:seq (row*id)):=if l is (a,b)::r then
 [&& group a (root mhead m r) (root phead p r),
     hit b (gate (ref (decode a)) (ref (permit a)) (ref (top v r))) & checks m p v r]
 else [&& hit m blank,hit p blank & hit v blank].
Definition verify load:=
 let l:=ranked load in
 [&& checks (mbase load) (pbase load) (anchor load) l,
 hit (valid_node load) (gate (ref 11610%num) (ref (top (anchor load) l)) (ref (anchor load))),
 hit (mport load) (gate (ref 11610%num) (ref (root mhead (mbase load) l)) (ref (mbase load))),
 hit (pport load) (gate (ref 11610%num) (ref (root phead (pbase load) l)) (ref (pbase load))) &
 (hit (mis_node load) (ref (mport load)) && hit (page_node load) (ref (pport load)))].
Lemma certificate load:verify load.
Proof. destruct load;vm_compute;reflexivity. Qed.
Definition mis s a:=enabled s (decode a) && enabled s (trip a).
Definition page s a:=enabled s (decode a) && (enabled s (vm a) && ~~enabled s (translated a)).
Fixpoint approved s rs:=if rs is a::r then
 if enabled s (decode a) then enabled s (permit a) else approved s r else false.
Definition clean s a:= enabled s (permit a) -> enabled s (trip a)=false /\
 (enabled s (vm a) && ~~enabled s (translated a))=false.
Lemma reduction (d b v t m p:bool):
 ((if d then if b then true else m else m) = ((d && b)||m)) /\
 ((if d then if v then if t then p else true else p else p) = ((d && (v && ~~t))||p)) /\
 (~~(if v then if t then b else true else b) -> b=false /\ (v && ~~t)=false).
Proof. destruct d,b,v,t,m,p; simpl;intuition discriminate. Qed.
Lemma onebit b : ~~is_zero [::b]=b.
Proof. by destruct b. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp dictionary loads stores.
Section Actual.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Local Notation via:=(@RFJointReportBit.via state te).
Local Notation literal:=(@RFJointReportBit.literal state te).
Lemma step a m p x y:
 group a m p -> bit te s m x -> bit te s p y ->
 bit te s (mhead a) (mis s a || x) /\
 bit te s (phead a) (page s a || y) /\
 bit te s (permit a) (enabled s (permit a)) /\ clean s a.
Proof.
 move=> G M P.
 move/andP:G=>[G PH]. move/andP:G=>[G PB]. move/andP:G=>[G PC].
 move/andP:G=>[G MH]. move/andP:G=>[G MB]. move/andP:G=>[G OK].
 move/andP:G=>[G AL]. move/andP:G=>[G RT]. move/andP:G=>[G BR].
 move/andP:G=>[TP BD].
 have [b [Trip Bad]]:=twin snap _ _ _ TP BD.
 have A:=RFJointReportBit.mux snap _ _ _ _ _ _ BR Logic.eq_refl (via _ _ Bad) literal.
 have D:=wire snap _ _ _ _ _ _ RT A Bad.
 have E:=route snap _ _ _ AL D.
 have R:=invert snap _ _ _ OK E.
 have U:=RFJointReportBit.mux snap _ _ _ _ _ _ MB Logic.eq_refl literal (via _ _ M).
 have I:=wire snap _ _ _ _ _ _ MH U M.
 have Q:=RFJointReportBit.mux snap _ _ _ _ _ _ PC Logic.eq_refl (via _ _ P) literal.
 have W:=wire snap _ _ _ _ _ _ PB Q P.
 have J:=wire snap _ _ _ _ _ _ PH W P.
 have X:enabled s (trip a)=b by rewrite /enabled (proj2 Trip) onebit.
 have Y:enabled s (permit a)=(~~(if enabled s (vm a) then if enabled s (translated a) then b else true else b)).
 { rewrite /enabled (proj2 R) onebit. reflexivity. }
 have [F [L T]]:=reduction (enabled s (decode a)) b (enabled s (vm a)) (enabled s (translated a)) x y.
 rewrite X F in I. rewrite L in J. rewrite /mis /page /clean X Y.
 exact (conj I (conj J (conj R T))).
Qed.
Lemma follow m p v l:checks m p v l ->
 bit te s m false /\ bit te s p false /\ bit te s v false /\
 bit te s (root mhead m l) (has (mis s) (map fst l)) /\
 bit te s (root phead p l) (has (page s) (map fst l)) /\
 bit te s (top v l) (approved s (map fst l)) /\
 (forall a,List.In a (map fst l) -> clean s a).
Proof.
 elim:l=>[|[a b] t IH].
 - move/and3P=>[K L R].
   have M:=source snap _ false K. have P:=source snap _ false L. have V:=source snap _ false R.
   exact (conj M (conj P (conj V (conj M (conj P (conj V (fun a (I:False)=>False_rect _ I))))))).
 move/and3P=>[G B Next]. have [M [P [V [A [D [E Tail]]]]]]:=IH Next.
 have [U [W [H Safe]]]:=step _ _ _ _ _ G A D.
 have F:=wire snap _ _ _ _ _ _ B H E.
 refine (conj M (conj P (conj V (conj U (conj W (conj F _)))))).
 move=> z [Eq|In];first by subst z.
 exact (Tail _ In).
Qed.
Lemma pick (c b:bool):(if c then b else false)=(c && b).
Proof. by destruct c. Qed.
Theorem projection load:
 enabled s (mis_node load)=(enabled s 11610%num && has (mis s) (bank load)) /\
 enabled s (page_node load)=(enabled s 11610%num && has (page s) (bank load)) /\
 Store.acc (valid_node load) s=[::enabled s 11610%num && approved s (bank load)] /\
 (forall a,List.In a (bank load) -> clean s a).
Proof.
 have /andP[Check /andP[V /andP[M /andP[P /andP[X Y]]]]]:=certificate load.
 have [MB [PB [VB [A [D [E Good]]]]]]:=follow _ _ _ _ Check.
 have R:=wire snap _ _ _ _ _ _ V E VB.
 have T:=route snap _ _ _ X (wire snap _ _ _ _ _ _ M A MB).
 have U:=route snap _ _ _ Y (wire snap _ _ _ _ _ _ P D PB).
 rewrite /enabled (proj2 T) (proj2 U) (proj2 R) !onebit !pick.
 exact (conj Logic.eq_refl (conj Logic.eq_refl (conj Logic.eq_refl Good))).
Qed.
End Actual.
Print Assumptions projection.
End MemoryLaneReports.
