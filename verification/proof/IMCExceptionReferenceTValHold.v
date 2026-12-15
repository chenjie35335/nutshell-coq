From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualRegisterLane.
From NutProof Require ParameterizedRFTransitionCone.
From NutProof Require ReferenceBranchExceptionBindings.
From NutProof Require IMCExceptionReferenceTVal.
Module IMCExceptionReferenceTValHold.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionReferenceTVal.IMCExceptionReferenceTVal.
Import ReferenceBranchExceptionBindings.ReferenceBranchExceptionBindings.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending TE.vtyp Store.acc.

(* None denotes the literal one, the failure arm of each jump/branch check. *)
Definition arg (p:option VarOrder.T) : fexpr VarOrder.T :=
 match p with Some n=> @Eref VarOrder.T n | None=> @Econst VarOrder.T (Fuint 1) [::true] end.
Definition known (p:option VarOrder.T) : bool :=
 match p with Some n=> (n,Fuint 1) \in fields | None=>true end.
Lemma entry i : i<size nodes ->
 List.In (nth (@Sskip VarOrder.T) nodes i) (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. move=>Bound. apply node_pending. exact (nth_list_member _ _ _ _ Bound). Qed.
Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).
Definition high (p:option VarOrder.T) : Prop :=
 match p with Some n=>Store.acc n s=[::true] | None=>True end.
Lemma arg_type p : known p=true -> LoFirrtl.type_of_fexpr (arg p) te=Fuint 1.
Proof.
 destruct p as [n|]; last by move=>_.
 unfold known. move/seq_In=>In. exact (field_type view _ _ In).
Qed.
Lemma arg_high p : high p -> LoCircuit.LoCircuit.value (arg p) s te=[::true].
Proof. destruct p as [n|]; first by move=>H; exact H. by move=>_.  Qed.

(* Lifting a high selected input is enough, independently of the other arm. *)
Lemma step i dst guard a b :
 i < size nodes ->
 nth (@Sskip VarOrder.T) nodes i = @Snode VarOrder.T dst
  (@Emux VarOrder.T (@Eref VarOrder.T guard) (arg a) (arg b)) ->
 known a=true -> known b=true ->
 (if is_zero (Store.acc guard s) then high b else high a) -> high (Some dst).
Proof.
 move=>Bound E L R H.
 have In:=entry i Bound. rewrite E in In.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ In) ltac:(destruct a,b;reflexivity).
 rewrite value_mux value_ref in V. cbn[LoFirrtl.type_of_fexpr] in V.
 rewrite (arg_type a L) (arg_type b R) !zext0 in V.
 change (Store.acc dst s=[::true]).
 case G:(is_zero (Store.acc guard s)) in H.
 - by rewrite V G (arg_high _ H).
 - by rewrite V G (arg_high _ H).
Qed.
Lemma both g a b d :
 ((if is_zero (Store.acc g s) then high b else high a) -> high (Some d)) ->
 high a -> high b -> high (Some d).
Proof. move=>L A B. apply L. by case:(is_zero _). Qed.

(* The 77 later non-CSR event muxes can add an event but cannot erase one. *)
Lemma propagate : high (Some 32464%num) -> high (Some 22259%num).
Proof.
 move=>F32464.
 have F32546:=both _ _ _ _ (step 24 32546%num 32563%num (Some 32464%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F32464 I.
 have F32518:=both _ _ _ _ (step 25 32518%num 32547%num (Some 32546%num) (Some 32464%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F32546 F32464.
 have F32465:=both _ _ _ _ (step 26 32465%num 32486%num (Some 32518%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F32518 I.
 have F32106:=both _ _ _ _ (step 27 32106%num 32400%num (Some 32465%num) (Some 32464%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F32465 F32464.
 have F32203:=both _ _ _ _ (step 28 32203%num 32220%num (Some 32106%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F32106 I.
 have F32175:=both _ _ _ _ (step 29 32175%num 32204%num (Some 32203%num) (Some 32106%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F32203 F32106.
 have F32107:=both _ _ _ _ (step 30 32107%num 32143%num (Some 32175%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F32175 I.
 have F31747:=both _ _ _ _ (step 31 31747%num 32041%num (Some 32107%num) (Some 32106%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F32107 F32106.
 have F31844:=both _ _ _ _ (step 32 31844%num 31861%num (Some 31747%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F31747 I.
 have F31816:=both _ _ _ _ (step 33 31816%num 31845%num (Some 31844%num) (Some 31747%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F31844 F31747.
 have F31748:=both _ _ _ _ (step 34 31748%num 31784%num (Some 31816%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F31816 I.
 have F31470:=both _ _ _ _ (step 35 31470%num 31682%num (Some 31748%num) (Some 31747%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F31748 F31747.
 have F31483:=both _ _ _ _ (step 36 31483%num 31677%num None (Some 31470%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) I F31470.
 have F31484:=both _ _ _ _ (step 37 31484%num 31501%num (Some 31483%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F31483 I.
 have F31471:=both _ _ _ _ (step 38 31471%num 31485%num (Some 31484%num) (Some 31483%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F31484 F31483.
 have F31086:=both _ _ _ _ (step 39 31086%num 31377%num (Some 31471%num) (Some 31470%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F31471 F31470.
 have F31180:=both _ _ _ _ (step 40 31180%num 31197%num (Some 31086%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F31086 I.
 have F31155:=both _ _ _ _ (step 41 31155%num 31181%num (Some 31180%num) (Some 31086%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F31180 F31086.
 have F31087:=both _ _ _ _ (step 42 31087%num 31123%num (Some 31155%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F31155 I.
 have F30823:=both _ _ _ _ (step 43 30823%num 31021%num (Some 31087%num) (Some 31086%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F31087 F31086.
 have F30829:=both _ _ _ _ (step 44 30829%num 31016%num None (Some 30823%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) I F30823.
 have F30830:=both _ _ _ _ (step 45 30830%num 30847%num (Some 30829%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F30829 I.
 have F30824:=both _ _ _ _ (step 46 30824%num 30831%num (Some 30830%num) (Some 30829%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F30830 F30829.
 have F30550:=both _ _ _ _ (step 47 30550%num 30795%num (Some 30824%num) (Some 30823%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F30824 F30823.
 have F30606:=both _ _ _ _ (step 48 30606%num 30623%num (Some 30550%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F30550 I.
 have F30588:=both _ _ _ _ (step 49 30588%num 30607%num (Some 30606%num) (Some 30550%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F30606 F30550.
 have F30551:=both _ _ _ _ (step 50 30551%num 30587%num (Some 30588%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F30588 I.
 have F30301:=both _ _ _ _ (step 51 30301%num 30547%num (Some 30551%num) (Some 30550%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F30551 F30550.
 have F30357:=both _ _ _ _ (step 52 30357%num 30374%num (Some 30301%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F30301 I.
 have F30339:=both _ _ _ _ (step 53 30339%num 30358%num (Some 30357%num) (Some 30301%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F30357 F30301.
 have F30302:=both _ _ _ _ (step 54 30302%num 30338%num (Some 30339%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F30339 I.
 have F30288:=both _ _ _ _ (step 55 30288%num 30298%num (Some 30302%num) (Some 30301%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F30302 F30301.
 have F30274:=both _ _ _ _ (step 56 30274%num 30289%num None (Some 30288%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) I F30288.
 have F30283:=both _ _ _ _ (step 57 30283%num 30285%num None (Some 30274%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) I F30274.
 have F30281:=both _ _ _ _ (step 58 30281%num 30284%num None (Some 30283%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) I F30283.
 have F30275:=both _ _ _ _ (step 59 30275%num 30282%num None (Some 30281%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) I F30281.
 have F28769:=both _ _ _ _ (step 60 28769%num 30276%num (Some 30275%num) (Some 30274%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F30275 F30274.
 have F28863:=both _ _ _ _ (step 61 28863%num 28880%num (Some 28769%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F28769 I.
 have F28838:=both _ _ _ _ (step 62 28838%num 28864%num (Some 28863%num) (Some 28769%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F28863 F28769.
 have F28770:=both _ _ _ _ (step 63 28770%num 28806%num (Some 28838%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F28838 I.
 have F28412:=both _ _ _ _ (step 64 28412%num 28704%num (Some 28770%num) (Some 28769%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F28770 F28769.
 have F28507:=both _ _ _ _ (step 65 28507%num 28524%num (Some 28412%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F28412 I.
 have F28481:=both _ _ _ _ (step 66 28481%num 28508%num (Some 28507%num) (Some 28412%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F28507 F28412.
 have F28413:=both _ _ _ _ (step 67 28413%num 28449%num (Some 28481%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F28481 I.
 have F28101:=both _ _ _ _ (step 68 28101%num 28347%num (Some 28413%num) (Some 28412%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F28413 F28412.
 have F28157:=both _ _ _ _ (step 69 28157%num 28174%num (Some 28101%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F28101 I.
 have F28139:=both _ _ _ _ (step 70 28139%num 28158%num (Some 28157%num) (Some 28101%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F28157 F28101.
 have F28102:=both _ _ _ _ (step 71 28102%num 28138%num (Some 28139%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F28139 I.
 have F27854:=both _ _ _ _ (step 72 27854%num 28098%num (Some 28102%num) (Some 28101%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F28102 F28101.
 have F27900:=both _ _ _ _ (step 73 27900%num 27917%num (Some 27854%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F27854 I.
 have F27855:=both _ _ _ _ (step 74 27855%num 27901%num (Some 27900%num) (Some 27854%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F27900 F27854.
 have F27564:=both _ _ _ _ (step 75 27564%num 27790%num (Some 27855%num) (Some 27854%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F27855 F27854.
 have F27600:=both _ _ _ _ (step 76 27600%num 27617%num (Some 27564%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F27564 I.
 have F27565:=both _ _ _ _ (step 77 27565%num 27601%num (Some 27600%num) (Some 27564%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F27600 F27564.
 have F27231:=both _ _ _ _ (step 78 27231%num 27562%num (Some 27565%num) (Some 27564%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F27565 F27564.
 have F27279:=both _ _ _ _ (step 79 27279%num 27296%num (Some 27231%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F27231 I.
 have F27232:=both _ _ _ _ (step 80 27232%num 27280%num (Some 27279%num) (Some 27231%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F27279 F27231.
 have F26847:=both _ _ _ _ (step 81 26847%num 27167%num (Some 27232%num) (Some 27231%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F27232 F27231.
 have F26918:=both _ _ _ _ (step 82 26918%num 26935%num (Some 26847%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F26847 I.
 have F26848:=both _ _ _ _ (step 83 26848%num 26919%num (Some 26918%num) (Some 26847%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F26918 F26847.
 have F24842:=both _ _ _ _ (step 84 24842%num 26844%num (Some 26848%num) (Some 26847%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F26848 F26847.
 have F24889:=both _ _ _ _ (step 85 24889%num 24906%num (Some 24842%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F24842 I.
 have F24843:=both _ _ _ _ (step 86 24843%num 24890%num (Some 24889%num) (Some 24842%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F24889 F24842.
 have F24551:=both _ _ _ _ (step 87 24551%num 24778%num (Some 24843%num) (Some 24842%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F24843 F24842.
 have F24588:=both _ _ _ _ (step 88 24588%num 24605%num (Some 24551%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F24551 I.
 have F24552:=both _ _ _ _ (step 89 24552%num 24589%num (Some 24588%num) (Some 24551%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F24588 F24551.
 have F24268:=both _ _ _ _ (step 90 24268%num 24549%num (Some 24552%num) (Some 24551%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F24552 F24551.
 have F24317:=both _ _ _ _ (step 91 24317%num 24334%num (Some 24268%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F24268 I.
 have F24269:=both _ _ _ _ (step 92 24269%num 24318%num (Some 24317%num) (Some 24268%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F24317 F24268.
 have F23908:=both _ _ _ _ (step 93 23908%num 24204%num (Some 24269%num) (Some 24268%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F24269 F24268.
 have F23979:=both _ _ _ _ (step 94 23979%num 23996%num (Some 23908%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F23908 I.
 have F23909:=both _ _ _ _ (step 95 23909%num 23980%num (Some 23979%num) (Some 23908%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F23979 F23908.
 have F22266:=both _ _ _ _ (step 96 22266%num 23905%num (Some 23909%num) (Some 23908%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F23909 F23908.
 have F22267:=both _ _ _ _ (step 97 22267%num 21080%num None (Some 22266%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) I F22266.
 have F22264:=both _ _ _ _ (step 98 22264%num 21070%num (Some 22267%num) (Some 22266%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F22267 F22266.
 have F22265:=both _ _ _ _ (step 99 22265%num 20883%num (Some 22264%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F22264 I.
 have F22259:=both _ _ _ _ (step 100 22259%num 20870%num (Some 22265%num) (Some 22264%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) F22265 F22264.
 exact F22259.
Qed.
Lemma valid_event :
 is_zero (Store.acc 9772%num s)=false -> no_csr_instruction s ->
 high (Some 32464%num) -> Store.acc 14810%num s=[::true].
Proof.
 move=>Valid [A [B [C [D [E F]]]]] H.
 have F22259:=propagate H.
 have F22253:high (Some 22253%num) by apply (step 104 22253%num 19917%num (Some 22260%num) (Some 22259%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl); rewrite A; exact F22259.
 have F22247:high (Some 22247%num) by apply (step 109 22247%num 18992%num (Some 22254%num) (Some 22253%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl); rewrite B; exact F22253.
 have F22242:high (Some 22242%num) by apply (step 114 22242%num 18066%num (Some 22248%num) (Some 22247%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl); rewrite C; exact F22247.
 have F22236:high (Some 22236%num) by apply (step 118 22236%num 17133%num (Some 22243%num) (Some 22242%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl); rewrite D; exact F22242.
 have F22230:high (Some 22230%num) by apply (step 123 22230%num 16207%num (Some 22237%num) (Some 22236%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl); rewrite E; exact F22236.
 have F22228:high (Some 22228%num) by apply (step 128 22228%num 15276%num (Some 22231%num) (Some 22230%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl); rewrite F; exact F22230.
 have F22227:=both _ _ _ _ (step 129 22227%num 22229%num None (Some 22228%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) I F22228.
 have N22226:List.In lo_module_0_stmt_44141 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
    by exact (entry 130 Logic.eq_refl).
 unfold lo_module_0_stmt_44141 in N22226.
 have [_ V22226]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ N22226) Logic.eq_refl.
 have N14810:List.In lo_module_0_stmt_44142 (LoCircuit.LoCircuit.pending lo_module_0_stmts)
    by exact (entry 131 Logic.eq_refl).
 unfold lo_module_0_stmt_44142 in N14810.
 have [_ V14810]:=node_legacy _ _ _ _ _ _ _ (view_nodes view _ _ N14810) Logic.eq_refl.
 have T:=arg_type (Some 22227%num) Logic.eq_refl.
 have U:=arg_type (Some 22226%num) Logic.eq_refl.
 change (TE.vtyp 22227%num te=Fuint 1) in T.
 change (TE.vtyp 22226%num te=Fuint 1) in U.
 change (Store.acc 22227%num s=[::true]) in F22227.
 rewrite value_mux !value_ref in V22226. cbn[LoFirrtl.type_of_fexpr] in V22226.
 rewrite T Valid F22227 in V22226.
 rewrite value_ref in V14810. cbn[LoFirrtl.type_of_fexpr] in V14810.
 by rewrite V14810 U V22226.
Qed.

(* Each MTVAL update and its event update share the very same guard.
   A failure records the target and raises the event in the paired mux. *)
Definition paired p t := high p \/ Store.acc t s=low 64 (Store.acc 14716%num s).
Lemma failure t : paired None t.
Proof. by left. Qed.
Lemma transfer g a b d x y t :
 ((if is_zero (Store.acc g s) then high b else high a) -> high (Some d)) ->
 Store.acc t s=low 64 (if is_zero (Store.acc g s) then Store.acc y s else Store.acc x s) ->
 paired a x -> paired b y -> paired (Some d) t.
Proof.
 move=>Flag Word L R.
 case:(is_zero (Store.acc g s)) in Flag Word.
 - case:R=>[H|H]; first by left; apply Flag.
   right. by rewrite Word H (low_low _ (leqnn 64)).
 - case:L=>[H|H]; first by left; apply Flag.
   right. by rewrite Word H (low_low _ (leqnn 64)).
Qed.
Lemma branch_effect : paired (Some 32464%num) 19933%num.
Proof.
 have P14716:paired (Some 33016%num) 14716%num.
 { right. by rewrite (proj2 (old_values view)) (low_low _ (leqnn 64)). }
 have P33019:=transfer _ _ _ _ _ _ _ (step 2 33017%num 33088%num (Some 33016%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 1 33019%num 33088%num 14716%num 33089%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P14716 (failure 33089%num).
 have P32894:=transfer _ _ _ _ _ _ _ (step 3 32891%num 33018%num (Some 33017%num) (Some 33016%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 2 32894%num 33018%num 33019%num 14716%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P33019 P14716.
 have P32895:=transfer _ _ _ _ _ _ _ (step 4 32892%num 32968%num (Some 32891%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 3 32895%num 32968%num 32894%num 32969%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32894 (failure 32969%num).
 have P32869:=transfer _ _ _ _ _ _ _ (step 5 32866%num 32893%num (Some 32892%num) (Some 32891%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 4 32869%num 32893%num 32895%num 32894%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32895 P32894.
 have P32881:=transfer _ _ _ _ _ _ _ (step 6 32879%num 32884%num (Some 32866%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 5 32881%num 32884%num 32869%num 32885%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32869 (failure 32885%num).
 have P32870:=transfer _ _ _ _ _ _ _ (step 7 32867%num 32880%num (Some 32879%num) (Some 32866%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 6 32870%num 32880%num 32881%num 32869%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32881 P32869.
 have P32844:=transfer _ _ _ _ _ _ _ (step 8 32841%num 32868%num (Some 32867%num) (Some 32866%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 7 32844%num 32868%num 32870%num 32869%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32870 P32869.
 have P32856:=transfer _ _ _ _ _ _ _ (step 9 32854%num 32859%num (Some 32841%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 8 32856%num 32859%num 32844%num 32860%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32844 (failure 32860%num).
 have P32845:=transfer _ _ _ _ _ _ _ (step 10 32842%num 32855%num (Some 32854%num) (Some 32841%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 9 32845%num 32855%num 32856%num 32844%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32856 P32844.
 have P32819:=transfer _ _ _ _ _ _ _ (step 11 32816%num 32843%num (Some 32842%num) (Some 32841%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 10 32819%num 32843%num 32845%num 32844%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32845 P32844.
 have P32831:=transfer _ _ _ _ _ _ _ (step 12 32829%num 32834%num (Some 32816%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 11 32831%num 32834%num 32819%num 32835%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32819 (failure 32835%num).
 have P32820:=transfer _ _ _ _ _ _ _ (step 13 32817%num 32830%num (Some 32829%num) (Some 32816%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 12 32820%num 32830%num 32831%num 32819%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32831 P32819.
 have P32794:=transfer _ _ _ _ _ _ _ (step 14 32791%num 32818%num (Some 32817%num) (Some 32816%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 13 32794%num 32818%num 32820%num 32819%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32820 P32819.
 have P32806:=transfer _ _ _ _ _ _ _ (step 15 32804%num 32809%num (Some 32791%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 14 32806%num 32809%num 32794%num 32810%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32794 (failure 32810%num).
 have P32795:=transfer _ _ _ _ _ _ _ (step 16 32792%num 32805%num (Some 32804%num) (Some 32791%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 15 32795%num 32805%num 32806%num 32794%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32806 P32794.
 have P32769:=transfer _ _ _ _ _ _ _ (step 17 32766%num 32793%num (Some 32792%num) (Some 32791%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 16 32769%num 32793%num 32795%num 32794%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32795 P32794.
 have P32781:=transfer _ _ _ _ _ _ _ (step 18 32779%num 32784%num (Some 32766%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 17 32781%num 32784%num 32769%num 32785%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32769 (failure 32785%num).
 have P32770:=transfer _ _ _ _ _ _ _ (step 19 32767%num 32780%num (Some 32779%num) (Some 32766%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 18 32770%num 32780%num 32781%num 32769%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32781 P32769.
 have P32744:=transfer _ _ _ _ _ _ _ (step 20 32741%num 32768%num (Some 32767%num) (Some 32766%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 19 32744%num 32768%num 32770%num 32769%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32770 P32769.
 have P32756:=transfer _ _ _ _ _ _ _ (step 21 32754%num 32759%num (Some 32741%num) None Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 20 32756%num 32759%num 32744%num 32760%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32744 (failure 32760%num).
 have P32745:=transfer _ _ _ _ _ _ _ (step 22 32742%num 32755%num (Some 32754%num) (Some 32741%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 21 32745%num 32755%num 32756%num 32744%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32756 P32744.
 have P19933:=transfer _ _ _ _ _ _ _ (step 23 32464%num 32743%num (Some 32742%num) (Some 32741%num) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl)
    (mux view 22 19933%num 32743%num 32745%num 32744%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) P32745 P32744.
 exact P19933.
Qed.
Theorem output_hold :
 ordinary s ->
 Store.acc 8960%num s=low 64 (Store.acc 9653%num s) /\
 Store.acc 8981%num s=low 64 (Store.acc 9665%num s).
Proof.
 move=>Ord. apply (ordinary_ports view Ord). move=>Valid.
 have [NoEvent NoCSR]:=Ord Valid.
 case:branch_effect=>[H|H]; last exact H.
 by rewrite (valid_event Valid NoCSR H) in NoEvent.
Qed.
Theorem next_hold :
 is_zero (Store.acc 8902%num s)=true -> ordinary s ->
 Store.acc 9653%num (LoCircuit.LoCircuit.next_registers (view_state view))=low 64 (Store.acc 9653%num s) /\
 Store.acc 9665%num (LoCircuit.LoCircuit.next_registers (view_state view))=low 64 (Store.acc 9665%num s).
Proof.
 move=>R Ord.
 have [S M]:=IMCExceptionReferenceTVal.IMCExceptionReferenceTValNext.reset_clear view R.
 rewrite S M. exact (output_hold Ord).
Qed.
End Actual.
Print Assumptions propagate.
Print Assumptions branch_effect.
Print Assumptions output_hold.
Print Assumptions next_hold.
End IMCExceptionReferenceTValHold.
