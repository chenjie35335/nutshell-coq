From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualRegisterLane.
From NutProof Require ParameterizedRFTransitionCone ReferenceBranchExceptionBindings.
Module IMCExceptionReferenceOrigin.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.

Definition enabled (s:Store.t) id := ~~is_zero (Store.acc id s).
Inductive source := Read (n:VarOrder.T) | Lit (b:bool).
Definition arg (p:source) : fexpr VarOrder.T :=
 match p with Read n=> @Eref VarOrder.T n | Lit b=> @Econst VarOrder.T (Fuint 1) [::b] end.
Definition known (p:source) : bool :=
 match p with Read n=> (n,Fuint 1) \in fields | Lit _=>true end.
Lemma listed {A:eqType} (x:A) (xs:seq A) : x \in xs -> List.In x xs.
Proof.
 elim: xs=>[|a tail IH]; first by [].
 rewrite in_cons. move/orP=>[/eqP E|H]; first by subst a; left.
 right. exact (IH H).
Qed.
Lemma entry i : i<size nodes ->
 List.In (nth (@Sskip VarOrder.T) nodes i) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>Bound. apply node_pending. exact (nth_list_member _ _ _ _ Bound). Qed.
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).
Local Notation active_at := (enabled s).
Definition hot n := ~~is_zero (low 1 (Store.acc n s)).
Definition bit (p:source) := match p with Read n=>hot n | Lit b=>b end.
Lemma arg_type p : known p=true -> LoFirrtl.type_of_fexpr (arg p) te=Fuint 1.
Proof.
 destruct p as [n|b]; last by move=>_.
 unfold known. move/listed=>In. exact (field_type view _ _ In).
Qed.
Lemma bit_value p : ~~is_zero (low 1 (LoCircuit.LoCircuit.value (arg p) s te))=bit p.
Proof. destruct p as [n|b]; first by reflexivity. by destruct b. Qed.
Lemma mux i dst guard a b :
 i < size nodes ->
 nth (@Sskip VarOrder.T) nodes i = @Snode VarOrder.T dst
  (@Emux VarOrder.T (@Eref VarOrder.T guard) (arg a) (arg b)) ->
 known a=true -> known b=true ->
 hot dst = if active_at guard then bit a else bit b.
Proof.
 move=>Bound E L R.
 have In:=entry i Bound. rewrite E in In.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ In) ltac:(destruct a,b;reflexivity).
 rewrite value_mux value_ref in V. cbn[LoFirrtl.type_of_fexpr] in V.
 rewrite (arg_type a L) (arg_type b R) !zext0 fit_uint_low in V.
 rewrite /hot V (low_low _ (leqnn 1)) /enabled.
 case:(is_zero (Store.acc guard s)); cbn[negb]; exact (bit_value _).
Qed.
Lemma alias_value : Store.acc 14810%num s=low 1 (Store.acc 22226%num s).
Proof.
 have In:List.In lo_module_0_stmt_44142 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
    by exact (entry 131 Logic.eq_refl).
 unfold lo_module_0_stmt_44142 in In.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ In) Logic.eq_refl.
 have T:=arg_type (Read 22226%num) Logic.eq_refl.
 change (TE.vtyp 22226%num te=Fuint 1) in T.
 rewrite value_ref in V. cbn[LoFirrtl.type_of_fexpr] in V.
 by rewrite V T fit_uint_low.
Qed.
Lemma alias : active_at 14810%num=hot 22226%num.
Proof. by rewrite /enabled /hot alias_value. Qed.
Lemma active_word : is_zero (Store.acc 14810%num s)=false -> Store.acc 14810%num s=[::true].
Proof.
 have Size:size (Store.acc 14810%num s)= 1 by rewrite alias_value size_low.
 move:Size. case:(Store.acc 14810%num s)=>[|b [|c rest]] Len H; try discriminate Len.
 by destruct b; try discriminate H.
Qed.
Lemma form_33016 (a b:bool) : (if a then (if b then false else true) else false) = a && ~~ b.
Proof. by destruct a,b. Qed.
Lemma stage_33016 : hot 33016%num = (active_at 34920%num) && ~~ (active_at 34931%num).
Proof.
 rewrite (mux 1 33016%num 34920%num (Read 34919%num) (Lit false) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 0 34919%num 34931%num (Lit false) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_33016 (active_at 34920%num) (active_at 34931%num)).
Qed.
Lemma form_32891 (p a b:bool) : (if a then (if b then p else true) else p) = p || (a && ~~ b).
Proof. by destruct p,a,b. Qed.
Lemma stage_32891 : hot 32891%num = (hot 33016%num) || ((active_at 33018%num) && ~~ (active_at 33088%num)).
Proof.
 rewrite (mux 3 32891%num 33018%num (Read 33017%num) (Read 33016%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 2 33017%num 33088%num (Read 33016%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32891 (hot 33016%num) (active_at 33018%num) (active_at 33088%num)).
Qed.
Lemma stage_32866 : hot 32866%num = (hot 32891%num) || ((active_at 32893%num) && ~~ (active_at 32968%num)).
Proof.
 rewrite (mux 5 32866%num 32893%num (Read 32892%num) (Read 32891%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 4 32892%num 32968%num (Read 32891%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32891 (hot 32891%num) (active_at 32893%num) (active_at 32968%num)).
Qed.
Lemma form_32841 (p a b c:bool) : (if a then (if b then (if c then p else true) else p) else p) = p || (a && b && ~~ c).
Proof. by destruct p,a,b,c. Qed.
Lemma stage_32841 : hot 32841%num = (hot 32866%num) || ((active_at 32868%num) && (active_at 32880%num) && ~~ (active_at 32884%num)).
Proof.
 rewrite (mux 8 32841%num 32868%num (Read 32867%num) (Read 32866%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 7 32867%num 32880%num (Read 32879%num) (Read 32866%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 6 32879%num 32884%num (Read 32866%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32841 (hot 32866%num) (active_at 32868%num) (active_at 32880%num) (active_at 32884%num)).
Qed.
Lemma stage_32816 : hot 32816%num = (hot 32841%num) || ((active_at 32843%num) && (active_at 32855%num) && ~~ (active_at 32859%num)).
Proof.
 rewrite (mux 11 32816%num 32843%num (Read 32842%num) (Read 32841%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 10 32842%num 32855%num (Read 32854%num) (Read 32841%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 9 32854%num 32859%num (Read 32841%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32841 (hot 32841%num) (active_at 32843%num) (active_at 32855%num) (active_at 32859%num)).
Qed.
Lemma stage_32791 : hot 32791%num = (hot 32816%num) || ((active_at 32818%num) && (active_at 32830%num) && ~~ (active_at 32834%num)).
Proof.
 rewrite (mux 14 32791%num 32818%num (Read 32817%num) (Read 32816%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 13 32817%num 32830%num (Read 32829%num) (Read 32816%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 12 32829%num 32834%num (Read 32816%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32841 (hot 32816%num) (active_at 32818%num) (active_at 32830%num) (active_at 32834%num)).
Qed.
Lemma stage_32766 : hot 32766%num = (hot 32791%num) || ((active_at 32793%num) && (active_at 32805%num) && ~~ (active_at 32809%num)).
Proof.
 rewrite (mux 17 32766%num 32793%num (Read 32792%num) (Read 32791%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 16 32792%num 32805%num (Read 32804%num) (Read 32791%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 15 32804%num 32809%num (Read 32791%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32841 (hot 32791%num) (active_at 32793%num) (active_at 32805%num) (active_at 32809%num)).
Qed.
Lemma stage_32741 : hot 32741%num = (hot 32766%num) || ((active_at 32768%num) && (active_at 32780%num) && ~~ (active_at 32784%num)).
Proof.
 rewrite (mux 20 32741%num 32768%num (Read 32767%num) (Read 32766%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 19 32767%num 32780%num (Read 32779%num) (Read 32766%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 18 32779%num 32784%num (Read 32766%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32841 (hot 32766%num) (active_at 32768%num) (active_at 32780%num) (active_at 32784%num)).
Qed.
Lemma stage_32464 : hot 32464%num = (hot 32741%num) || ((active_at 32743%num) && (active_at 32755%num) && ~~ (active_at 32759%num)).
Proof.
 rewrite (mux 23 32464%num 32743%num (Read 32742%num) (Read 32741%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 22 32742%num 32755%num (Read 32754%num) (Read 32741%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 21 32754%num 32759%num (Read 32741%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32841 (hot 32741%num) (active_at 32743%num) (active_at 32755%num) (active_at 32759%num)).
Qed.
Lemma form_32106 (p a b c d:bool) : (if a then (if b then (if c then (if d then p else true) else p) else true) else p) = p || (a && (~~ b || (c && ~~ d))).
Proof. by destruct p,a,b,c,d. Qed.
Lemma stage_32106 : hot 32106%num = (hot 32464%num) || ((active_at 32400%num) && (~~ (active_at 32486%num) || ((active_at 32547%num) && ~~ (active_at 32563%num)))).
Proof.
 rewrite (mux 27 32106%num 32400%num (Read 32465%num) (Read 32464%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 26 32465%num 32486%num (Read 32518%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 25 32518%num 32547%num (Read 32546%num) (Read 32464%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 24 32546%num 32563%num (Read 32464%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32106 (hot 32464%num) (active_at 32400%num) (active_at 32486%num) (active_at 32547%num) (active_at 32563%num)).
Qed.
Lemma stage_31747 : hot 31747%num = (hot 32106%num) || ((active_at 32041%num) && (~~ (active_at 32143%num) || ((active_at 32204%num) && ~~ (active_at 32220%num)))).
Proof.
 rewrite (mux 31 31747%num 32041%num (Read 32107%num) (Read 32106%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 30 32107%num 32143%num (Read 32175%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 29 32175%num 32204%num (Read 32203%num) (Read 32106%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 28 32203%num 32220%num (Read 32106%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32106 (hot 32106%num) (active_at 32041%num) (active_at 32143%num) (active_at 32204%num) (active_at 32220%num)).
Qed.
Lemma stage_31470 : hot 31470%num = (hot 31747%num) || ((active_at 31682%num) && (~~ (active_at 31784%num) || ((active_at 31845%num) && ~~ (active_at 31861%num)))).
Proof.
 rewrite (mux 35 31470%num 31682%num (Read 31748%num) (Read 31747%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 34 31748%num 31784%num (Read 31816%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 33 31816%num 31845%num (Read 31844%num) (Read 31747%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 32 31844%num 31861%num (Read 31747%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32106 (hot 31747%num) (active_at 31682%num) (active_at 31784%num) (active_at 31845%num) (active_at 31861%num)).
Qed.
Lemma form_31086 (p a b c d:bool) : (if a then (if b then (if c then (if d then true else p) else true) else (if d then true else p)) else p) = p || (a && (d || (b && ~~ c))).
Proof. by destruct p,a,b,c,d. Qed.
Lemma stage_31086 : hot 31086%num = (hot 31470%num) || ((active_at 31377%num) && ((active_at 31677%num) || ((active_at 31485%num) && ~~ (active_at 31501%num)))).
Proof.
 rewrite (mux 39 31086%num 31377%num (Read 31471%num) (Read 31470%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 38 31471%num 31485%num (Read 31484%num) (Read 31483%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 37 31484%num 31501%num (Read 31483%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 36 31483%num 31677%num (Lit true) (Read 31470%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_31086 (hot 31470%num) (active_at 31377%num) (active_at 31485%num) (active_at 31501%num) (active_at 31677%num)).
Qed.
Lemma stage_30823 : hot 30823%num = (hot 31086%num) || ((active_at 31021%num) && (~~ (active_at 31123%num) || ((active_at 31181%num) && ~~ (active_at 31197%num)))).
Proof.
 rewrite (mux 43 30823%num 31021%num (Read 31087%num) (Read 31086%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 42 31087%num 31123%num (Read 31155%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 41 31155%num 31181%num (Read 31180%num) (Read 31086%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 40 31180%num 31197%num (Read 31086%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32106 (hot 31086%num) (active_at 31021%num) (active_at 31123%num) (active_at 31181%num) (active_at 31197%num)).
Qed.
Lemma stage_30550 : hot 30550%num = (hot 30823%num) || ((active_at 30795%num) && ((active_at 31016%num) || ((active_at 30831%num) && ~~ (active_at 30847%num)))).
Proof.
 rewrite (mux 47 30550%num 30795%num (Read 30824%num) (Read 30823%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 46 30824%num 30831%num (Read 30830%num) (Read 30829%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 45 30830%num 30847%num (Read 30829%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 44 30829%num 31016%num (Lit true) (Read 30823%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_31086 (hot 30823%num) (active_at 30795%num) (active_at 30831%num) (active_at 30847%num) (active_at 31016%num)).
Qed.
Lemma stage_30301 : hot 30301%num = (hot 30550%num) || ((active_at 30547%num) && (~~ (active_at 30587%num) || ((active_at 30607%num) && ~~ (active_at 30623%num)))).
Proof.
 rewrite (mux 51 30301%num 30547%num (Read 30551%num) (Read 30550%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 50 30551%num 30587%num (Read 30588%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 49 30588%num 30607%num (Read 30606%num) (Read 30550%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 48 30606%num 30623%num (Read 30550%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32106 (hot 30550%num) (active_at 30547%num) (active_at 30587%num) (active_at 30607%num) (active_at 30623%num)).
Qed.
Lemma stage_30288 : hot 30288%num = (hot 30301%num) || ((active_at 30298%num) && (~~ (active_at 30338%num) || ((active_at 30358%num) && ~~ (active_at 30374%num)))).
Proof.
 rewrite (mux 55 30288%num 30298%num (Read 30302%num) (Read 30301%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 54 30302%num 30338%num (Read 30339%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 53 30339%num 30358%num (Read 30357%num) (Read 30301%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 52 30357%num 30374%num (Read 30301%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32106 (hot 30301%num) (active_at 30298%num) (active_at 30338%num) (active_at 30358%num) (active_at 30374%num)).
Qed.
Lemma form_30274 (p a:bool) : (if a then true else p) = p || (a).
Proof. by destruct p,a. Qed.
Lemma stage_30274 : hot 30274%num = (hot 30288%num) || ((active_at 30289%num)).
Proof.
 rewrite (mux 56 30274%num 30289%num (Lit true) (Read 30288%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_30274 (hot 30288%num) (active_at 30289%num)).
Qed.
Lemma form_28769 (p a b c d:bool) : (if a then (if b then true else (if c then true else (if d then true else p))) else p) = p || (a && (b || c || d)).
Proof. by destruct p,a,b,c,d. Qed.
Lemma stage_28769 : hot 28769%num = (hot 30274%num) || ((active_at 30276%num) && ((active_at 30282%num) || (active_at 30284%num) || (active_at 30285%num))).
Proof.
 rewrite (mux 60 28769%num 30276%num (Read 30275%num) (Read 30274%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 59 30275%num 30282%num (Lit true) (Read 30281%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 58 30281%num 30284%num (Lit true) (Read 30283%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 57 30283%num 30285%num (Lit true) (Read 30274%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_28769 (hot 30274%num) (active_at 30276%num) (active_at 30282%num) (active_at 30284%num) (active_at 30285%num)).
Qed.
Lemma stage_28412 : hot 28412%num = (hot 28769%num) || ((active_at 28704%num) && (~~ (active_at 28806%num) || ((active_at 28864%num) && ~~ (active_at 28880%num)))).
Proof.
 rewrite (mux 64 28412%num 28704%num (Read 28770%num) (Read 28769%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 63 28770%num 28806%num (Read 28838%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 62 28838%num 28864%num (Read 28863%num) (Read 28769%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 61 28863%num 28880%num (Read 28769%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32106 (hot 28769%num) (active_at 28704%num) (active_at 28806%num) (active_at 28864%num) (active_at 28880%num)).
Qed.
Lemma stage_28101 : hot 28101%num = (hot 28412%num) || ((active_at 28347%num) && (~~ (active_at 28449%num) || ((active_at 28508%num) && ~~ (active_at 28524%num)))).
Proof.
 rewrite (mux 68 28101%num 28347%num (Read 28413%num) (Read 28412%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 67 28413%num 28449%num (Read 28481%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 66 28481%num 28508%num (Read 28507%num) (Read 28412%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 65 28507%num 28524%num (Read 28412%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32106 (hot 28412%num) (active_at 28347%num) (active_at 28449%num) (active_at 28508%num) (active_at 28524%num)).
Qed.
Lemma stage_27854 : hot 27854%num = (hot 28101%num) || ((active_at 28098%num) && (~~ (active_at 28138%num) || ((active_at 28158%num) && ~~ (active_at 28174%num)))).
Proof.
 rewrite (mux 72 27854%num 28098%num (Read 28102%num) (Read 28101%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 71 28102%num 28138%num (Read 28139%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 70 28139%num 28158%num (Read 28157%num) (Read 28101%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 69 28157%num 28174%num (Read 28101%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32106 (hot 28101%num) (active_at 28098%num) (active_at 28138%num) (active_at 28158%num) (active_at 28174%num)).
Qed.
Lemma stage_27564 : hot 27564%num = (hot 27854%num) || ((active_at 27790%num) && (active_at 27901%num) && ~~ (active_at 27917%num)).
Proof.
 rewrite (mux 75 27564%num 27790%num (Read 27855%num) (Read 27854%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 74 27855%num 27901%num (Read 27900%num) (Read 27854%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 73 27900%num 27917%num (Read 27854%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32841 (hot 27854%num) (active_at 27790%num) (active_at 27901%num) (active_at 27917%num)).
Qed.
Lemma stage_27231 : hot 27231%num = (hot 27564%num) || ((active_at 27562%num) && (active_at 27601%num) && ~~ (active_at 27617%num)).
Proof.
 rewrite (mux 78 27231%num 27562%num (Read 27565%num) (Read 27564%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 77 27565%num 27601%num (Read 27600%num) (Read 27564%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 76 27600%num 27617%num (Read 27564%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32841 (hot 27564%num) (active_at 27562%num) (active_at 27601%num) (active_at 27617%num)).
Qed.
Lemma stage_26847 : hot 26847%num = (hot 27231%num) || ((active_at 27167%num) && (active_at 27280%num) && ~~ (active_at 27296%num)).
Proof.
 rewrite (mux 81 26847%num 27167%num (Read 27232%num) (Read 27231%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 80 27232%num 27280%num (Read 27279%num) (Read 27231%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 79 27279%num 27296%num (Read 27231%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32841 (hot 27231%num) (active_at 27167%num) (active_at 27280%num) (active_at 27296%num)).
Qed.
Lemma stage_24842 : hot 24842%num = (hot 26847%num) || ((active_at 26844%num) && (active_at 26919%num) && ~~ (active_at 26935%num)).
Proof.
 rewrite (mux 84 24842%num 26844%num (Read 26848%num) (Read 26847%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 83 26848%num 26919%num (Read 26918%num) (Read 26847%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 82 26918%num 26935%num (Read 26847%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32841 (hot 26847%num) (active_at 26844%num) (active_at 26919%num) (active_at 26935%num)).
Qed.
Lemma stage_24551 : hot 24551%num = (hot 24842%num) || ((active_at 24778%num) && (active_at 24890%num) && ~~ (active_at 24906%num)).
Proof.
 rewrite (mux 87 24551%num 24778%num (Read 24843%num) (Read 24842%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 86 24843%num 24890%num (Read 24889%num) (Read 24842%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 85 24889%num 24906%num (Read 24842%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32841 (hot 24842%num) (active_at 24778%num) (active_at 24890%num) (active_at 24906%num)).
Qed.
Lemma stage_24268 : hot 24268%num = (hot 24551%num) || ((active_at 24549%num) && (active_at 24589%num) && ~~ (active_at 24605%num)).
Proof.
 rewrite (mux 90 24268%num 24549%num (Read 24552%num) (Read 24551%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 89 24552%num 24589%num (Read 24588%num) (Read 24551%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 88 24588%num 24605%num (Read 24551%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32841 (hot 24551%num) (active_at 24549%num) (active_at 24589%num) (active_at 24605%num)).
Qed.
Lemma stage_23908 : hot 23908%num = (hot 24268%num) || ((active_at 24204%num) && (active_at 24318%num) && ~~ (active_at 24334%num)).
Proof.
 rewrite (mux 93 23908%num 24204%num (Read 24269%num) (Read 24268%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 92 24269%num 24318%num (Read 24317%num) (Read 24268%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 91 24317%num 24334%num (Read 24268%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32841 (hot 24268%num) (active_at 24204%num) (active_at 24318%num) (active_at 24334%num)).
Qed.
Lemma stage_22266 : hot 22266%num = (hot 23908%num) || ((active_at 23905%num) && (active_at 23980%num) && ~~ (active_at 23996%num)).
Proof.
 rewrite (mux 96 22266%num 23905%num (Read 23909%num) (Read 23908%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 95 23909%num 23980%num (Read 23979%num) (Read 23908%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 94 23979%num 23996%num (Read 23908%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32841 (hot 23908%num) (active_at 23905%num) (active_at 23980%num) (active_at 23996%num)).
Qed.
Lemma form_22264 (p a b:bool) : (if a then (if b then true else p) else p) = p || (a && b).
Proof. by destruct p,a,b. Qed.
Lemma stage_22264 : hot 22264%num = (hot 22266%num) || ((active_at 21070%num) && (active_at 21080%num)).
Proof.
 rewrite (mux 98 22264%num 21070%num (Read 22267%num) (Read 22266%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 97 22267%num 21080%num (Lit true) (Read 22266%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_22264 (hot 22266%num) (active_at 21070%num) (active_at 21080%num)).
Qed.
Lemma stage_22259 : hot 22259%num = (hot 22264%num) || ((active_at 20870%num) && ~~ (active_at 20883%num)).
Proof.
 rewrite (mux 100 22259%num 20870%num (Read 22265%num) (Read 22264%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 99 22265%num 20883%num (Read 22264%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_32891 (hot 22264%num) (active_at 20870%num) (active_at 20883%num)).
Qed.
Lemma stage_22253 : hot 22253%num = (hot 22259%num) || ((active_at 19917%num) && ((active_at 22263%num) || ((active_at 20013%num) && ~~ (active_at 20071%num)))).
Proof.
 rewrite (mux 104 22253%num 19917%num (Read 22260%num) (Read 22259%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 103 22260%num 20013%num (Read 22262%num) (Read 22261%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 102 22262%num 20071%num (Read 22261%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 101 22261%num 22263%num (Lit true) (Read 22259%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_31086 (hot 22259%num) (active_at 19917%num) (active_at 20013%num) (active_at 20071%num) (active_at 22263%num)).
Qed.
Lemma form_22247 (p a b c d e:bool) : (if a then (if b then (if c then (if d then (if e then true else p) else true) else (if e then true else p)) else (if e then true else p)) else p) = p || (a && (e || (b && c && ~~ d))).
Proof. by destruct p,a,b,c,d,e. Qed.
Lemma stage_22247 : hot 22247%num = (hot 22253%num) || ((active_at 18992%num) && ((active_at 22258%num) || ((active_at 19110%num) && (active_at 19168%num) && ~~ (active_at 19194%num)))).
Proof.
 rewrite (mux 109 22247%num 18992%num (Read 22254%num) (Read 22253%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 108 22254%num 19110%num (Read 22256%num) (Read 22255%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 107 22256%num 19168%num (Read 22257%num) (Read 22255%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 106 22257%num 19194%num (Read 22255%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 105 22255%num 22258%num (Lit true) (Read 22253%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_22247 (hot 22253%num) (active_at 18992%num) (active_at 19110%num) (active_at 19168%num) (active_at 19194%num) (active_at 22258%num)).
Qed.
Lemma stage_22242 : hot 22242%num = (hot 22247%num) || ((active_at 18066%num) && ((active_at 22252%num) || ((active_at 18184%num) && (active_at 18242%num) && ~~ (active_at 18268%num)))).
Proof.
 rewrite (mux 114 22242%num 18066%num (Read 22248%num) (Read 22247%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 113 22248%num 18184%num (Read 22250%num) (Read 22249%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 112 22250%num 18242%num (Read 22251%num) (Read 22249%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 111 22251%num 18268%num (Read 22249%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 110 22249%num 22252%num (Lit true) (Read 22247%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_22247 (hot 22247%num) (active_at 18066%num) (active_at 18184%num) (active_at 18242%num) (active_at 18268%num) (active_at 22252%num)).
Qed.
Lemma stage_22236 : hot 22236%num = (hot 22242%num) || ((active_at 17133%num) && ((active_at 22246%num) || ((active_at 17251%num) && ~~ (active_at 17309%num)))).
Proof.
 rewrite (mux 118 22236%num 17133%num (Read 22243%num) (Read 22242%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 117 22243%num 17251%num (Read 22245%num) (Read 22244%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 116 22245%num 17309%num (Read 22244%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 115 22244%num 22246%num (Lit true) (Read 22242%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_31086 (hot 22242%num) (active_at 17133%num) (active_at 17251%num) (active_at 17309%num) (active_at 22246%num)).
Qed.
Lemma stage_22230 : hot 22230%num = (hot 22236%num) || ((active_at 16207%num) && ((active_at 22241%num) || ((active_at 16325%num) && (active_at 16383%num) && ~~ (active_at 16409%num)))).
Proof.
 rewrite (mux 123 22230%num 16207%num (Read 22237%num) (Read 22236%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 122 22237%num 16325%num (Read 22239%num) (Read 22238%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 121 22239%num 16383%num (Read 22240%num) (Read 22238%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 120 22240%num 16409%num (Read 22238%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 119 22238%num 22241%num (Lit true) (Read 22236%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_22247 (hot 22236%num) (active_at 16207%num) (active_at 16325%num) (active_at 16383%num) (active_at 16409%num) (active_at 22241%num)).
Qed.
Lemma stage_22228 : hot 22228%num = (hot 22230%num) || ((active_at 15276%num) && ((active_at 22235%num) || ((active_at 15395%num) && (active_at 15453%num) && ~~ (active_at 15479%num)))).
Proof.
 rewrite (mux 128 22228%num 15276%num (Read 22231%num) (Read 22230%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 127 22231%num 15395%num (Read 22233%num) (Read 22232%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 126 22233%num 15453%num (Read 22234%num) (Read 22232%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 125 22234%num 15479%num (Read 22232%num) (Lit true) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 rewrite (mux 124 22232%num 22235%num (Lit true) (Read 22230%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_22247 (hot 22230%num) (active_at 15276%num) (active_at 15395%num) (active_at 15453%num) (active_at 15479%num) (active_at 22235%num)).
Qed.
Lemma stage_22227 : hot 22227%num = (hot 22228%num) || ((active_at 22229%num)).
Proof.
 rewrite (mux 129 22227%num 22229%num (Lit true) (Read 22228%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_30274 (hot 22228%num) (active_at 22229%num)).
Qed.
Lemma form_22226 (p a:bool) : (if a then p else false) = a && p.
Proof. by destruct p,a. Qed.
Lemma stage_22226 : hot 22226%num = (active_at 9772%num) && (hot 22227%num).
Proof.
 rewrite (mux 130 22226%num 9772%num (Read 22227%num) (Lit false) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl). cbn[bit].
 exact (form_22226 (hot 22227%num) (active_at 9772%num)).
Qed.
Definition initial_event :=
  ((active_at 34920%num) && ~~ (active_at 34931%num)).
Definition jump_or_branch :=
  ((active_at 33018%num) && ~~ (active_at 33088%num)) ||
  ((active_at 32893%num) && ~~ (active_at 32968%num)) ||
  ((active_at 32868%num) && (active_at 32880%num) && ~~ (active_at 32884%num)) ||
  ((active_at 32843%num) && (active_at 32855%num) && ~~ (active_at 32859%num)) ||
  ((active_at 32818%num) && (active_at 32830%num) && ~~ (active_at 32834%num)) ||
  ((active_at 32793%num) && (active_at 32805%num) && ~~ (active_at 32809%num)) ||
  ((active_at 32768%num) && (active_at 32780%num) && ~~ (active_at 32784%num)) ||
  ((active_at 32743%num) && (active_at 32755%num) && ~~ (active_at 32759%num)).
Definition memory_before_system :=
  ((active_at 32400%num) && (~~ (active_at 32486%num) || ((active_at 32547%num) && ~~ (active_at 32563%num)))) ||
  ((active_at 32041%num) && (~~ (active_at 32143%num) || ((active_at 32204%num) && ~~ (active_at 32220%num)))) ||
  ((active_at 31682%num) && (~~ (active_at 31784%num) || ((active_at 31845%num) && ~~ (active_at 31861%num)))) ||
  ((active_at 31377%num) && ((active_at 31677%num) || ((active_at 31485%num) && ~~ (active_at 31501%num)))) ||
  ((active_at 31021%num) && (~~ (active_at 31123%num) || ((active_at 31181%num) && ~~ (active_at 31197%num)))) ||
  ((active_at 30795%num) && ((active_at 31016%num) || ((active_at 30831%num) && ~~ (active_at 30847%num)))) ||
  ((active_at 30547%num) && (~~ (active_at 30587%num) || ((active_at 30607%num) && ~~ (active_at 30623%num)))) ||
  ((active_at 30298%num) && (~~ (active_at 30338%num) || ((active_at 30358%num) && ~~ (active_at 30374%num)))).
Definition system_event :=
  ((active_at 30289%num)) ||
  ((active_at 30276%num) && ((active_at 30282%num) || (active_at 30284%num) || (active_at 30285%num))).
Definition memory_after_system :=
  ((active_at 28704%num) && (~~ (active_at 28806%num) || ((active_at 28864%num) && ~~ (active_at 28880%num)))) ||
  ((active_at 28347%num) && (~~ (active_at 28449%num) || ((active_at 28508%num) && ~~ (active_at 28524%num)))) ||
  ((active_at 28098%num) && (~~ (active_at 28138%num) || ((active_at 28158%num) && ~~ (active_at 28174%num)))).
Definition compressed_memory :=
  ((active_at 27790%num) && (active_at 27901%num) && ~~ (active_at 27917%num)) ||
  ((active_at 27562%num) && (active_at 27601%num) && ~~ (active_at 27617%num)) ||
  ((active_at 27167%num) && (active_at 27280%num) && ~~ (active_at 27296%num)) ||
  ((active_at 26844%num) && (active_at 26919%num) && ~~ (active_at 26935%num)) ||
  ((active_at 24778%num) && (active_at 24890%num) && ~~ (active_at 24906%num)) ||
  ((active_at 24549%num) && (active_at 24589%num) && ~~ (active_at 24605%num)) ||
  ((active_at 24204%num) && (active_at 24318%num) && ~~ (active_at 24334%num)) ||
  ((active_at 23905%num) && (active_at 23980%num) && ~~ (active_at 23996%num)).
Definition return_event :=
  ((active_at 21070%num) && (active_at 21080%num)) ||
  ((active_at 20870%num) && ~~ (active_at 20883%num)).
Definition csr_event :=
  ((active_at 19917%num) && ((active_at 22263%num) || ((active_at 20013%num) && ~~ (active_at 20071%num)))) ||
  ((active_at 18992%num) && ((active_at 22258%num) || ((active_at 19110%num) && (active_at 19168%num) && ~~ (active_at 19194%num)))) ||
  ((active_at 18066%num) && ((active_at 22252%num) || ((active_at 18184%num) && (active_at 18242%num) && ~~ (active_at 18268%num)))) ||
  ((active_at 17133%num) && ((active_at 22246%num) || ((active_at 17251%num) && ~~ (active_at 17309%num)))) ||
  ((active_at 16207%num) && ((active_at 22241%num) || ((active_at 16325%num) && (active_at 16383%num) && ~~ (active_at 16409%num)))) ||
  ((active_at 15276%num) && ((active_at 22235%num) || ((active_at 15395%num) && (active_at 15453%num) && ~~ (active_at 15479%num)))).
Definition default_event :=
  ((active_at 22229%num)).
Definition sources :=
  initial_event || jump_or_branch || memory_before_system || system_event ||
  memory_after_system || compressed_memory || return_event || csr_event || default_event.
Theorem event_origin :
 active_at 14810%num = (active_at 9772%num && sources).
Proof.
 rewrite alias
    stage_22226 stage_22227 stage_22228 stage_22230 stage_22236
    stage_22242 stage_22247 stage_22253 stage_22259 stage_22264
    stage_22266 stage_23908 stage_24268 stage_24551 stage_24842
    stage_26847 stage_27231 stage_27564 stage_27854 stage_28101
    stage_28412 stage_28769 stage_30274 stage_30288 stage_30301
    stage_30550 stage_30823 stage_31086 stage_31470 stage_31747
    stage_32106 stage_32464 stage_32741 stage_32766 stage_32791
    stage_32816 stage_32841 stage_32866 stage_32891 stage_33016
    /sources /initial_event /jump_or_branch /memory_before_system /system_event
    /memory_after_system /compressed_memory /return_event /csr_event /default_event.
 by rewrite !orbA.
Qed.
Theorem valid_and_origin :
 is_zero (Store.acc 14810%num s)=false <->
 is_zero (Store.acc 9772%num s)=false /\ sources=true.
Proof.
 have E:=event_origin. unfold enabled in E.
 case A:(is_zero (Store.acc 14810%num s)) in E|-*;
 case V:(is_zero (Store.acc 9772%num s)) in E|-*;
 case B:sources in E|-*; cbn[negb andb] in E; try discriminate E; intuition discriminate.
Qed.
End Actual.
Print Assumptions event_origin.
Print Assumptions valid_and_origin.
End IMCExceptionReferenceOrigin.
