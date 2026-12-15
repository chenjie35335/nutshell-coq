From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers LoExpressionFacts.
From NutProof Require ReferenceImmediateMuxSemantics.
From NutProof Require IMCExceptionReferenceOriginIllegal IMCExceptionReferenceOriginRows.
Module IMCExceptionReferenceOriginWinning.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Import IMCExceptionReferenceOrigin.IMCExceptionReferenceOrigin.
Import IMCExceptionReferenceOriginDefault.IMCExceptionReferenceOriginDefault.
Import IMCExceptionReferenceOriginRows.IMCExceptionReferenceOriginRows.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Local Opaque TE.vtyp Store.acc lo_module_0_stmts LoCircuit.LoCircuit.pending.
Local Notation valid_position := ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.valid_position.

Definition reference_guards : seq VarOrder.T :=
 [::41366%num;41364%num;37986%num;36494%num;36324%num;36300%num;36292%num;
   36285%num;36279%num;36074%num;35029%num;35026%num;35020%num;35015%num].
Definition priority_index (i:instruction) :=
 match i with EBREAK=>13 | ECALL=>8 | SH|SW|SD=>5 | _=>4 end.
Definition reference_guard i := nth 0%num reference_guards (priority_index i).

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation s := (lane_store view).
Local Notation te := (view_types view).
Local Notation equation := (ReferenceImmediateMuxSemantics.ReferenceImmediateMuxSemantics.equation view).
Definition reference_clear (index:nat) : Prop :=
 forall k, index<k -> k<14 -> (is_zero (Store.acc (nth 0%num reference_guards k) s))=true.

(* Carry the actual one-bit type and zero test of both mux arms.
   Every mux guard stays a circuit observation. *)
Definition bit_off p b :=
 LoFirrtl.type_of_fexpr (arg p) te=Fuint 1 /\
 LoCircuit.LoCircuit.value (arg p) s te=[::~~ b].
Lemma literal_on : bit_off (Lit true) false.
Proof. by split. Qed.
Lemma low_source pos id :
 reference_type_position_statement pos=@Snode VarOrder.T id (@Econst VarOrder.T (Fuint 1) [::false]) ->
 valid_position pos=true -> bit_off (Read id) true.
Proof.
 move=>Shape Ok. have [T V]:=node_legacy _ _ _ _ _ _ _ (equation pos id _ Shape Ok) Logic.eq_refl.
 split; [exact T|exact V].
Qed.
Lemma select_bit pos id g p q a b :
 reference_type_position_statement pos=@Snode VarOrder.T id
   (@Emux VarOrder.T (@Eref VarOrder.T g) (arg p) (arg q)) ->
 valid_position pos=true -> bit_off p a -> bit_off q b ->
 bit_off (Read id) (if (is_zero (Store.acc g s)) then b else a).
Proof.
 move=>Shape Ok [A V] [B W].
 have [T E]:=node_legacy _ _ _ _ _ _ _ (equation pos id _ Shape Ok) ltac:(destruct p,q;reflexivity).
 rewrite value_mux value_ref in E. cbn[LoFirrtl.type_of_fexpr] in T,E.
 rewrite A B in T. rewrite A B V W in E.
 split; first exact T.
 change (Store.acc id s=[::~~ (if (is_zero (Store.acc g s)) then b else a)]).
 rewrite E. by case:((is_zero (Store.acc g s))); destruct a,b.
Qed.
Lemma read_bit pos id n b :
 reference_type_position_statement pos=@Snode VarOrder.T id (@Eref VarOrder.T n) ->
 valid_position pos=true -> bit_off (Read n) b -> (is_zero (Store.acc id s))=b.
Proof.
 move=>Shape Ok [T E]. change (TE.vtyp n te=Fuint 1) in T.
 change (Store.acc n s=[::~~ b]) in E.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (equation pos id _ Shape Ok) Logic.eq_refl.
 rewrite value_ref in V. cbn[LoFirrtl.type_of_fexpr] in V.
 rewrite V T E. by destruct b.
Qed.
Lemma inactive_other i id :
 (is_zero (Store.acc (key i) s))=false -> id \in map class_id all_rows -> id!=key i -> (is_zero (Store.acc id s))=true.
Proof.
 move=>K Map Ne. have In:=listed _ _ Map. apply List.in_map_iff in In as [r [E H]].
 subst id. exact (other_class_zero view i r K H Ne).
Qed.
Lemma inactive_default i :
 (is_zero (Store.acc 9772%num s))=false -> (is_zero (Store.acc (key i) s))=false -> (is_zero (Store.acc 22229%num s))=true.
Proof.
 move=>V K. case E:((is_zero (Store.acc 22229%num s))); first reflexivity.
 have Member:key i \in guards by destruct i; vm_compute; reflexivity.
 have Z:=proj1 (active_default view V) E _ (listed _ _ Member).
 by rewrite K in Z.
Qed.
Lemma machine_call_mode :
 Store.acc 9626%num s=[::true;true] -> (is_zero (Store.acc 30282%num s))=false.
Proof.
 move=>M.
 have T:=IMCExceptionReferenceTarget.IMCExceptionReferenceTarget.field_type view 9626%num (Fuint 2) ltac:(by left).
 have [TP P]:=node_legacy _ _ _ _ _ _ _ (equation (178,12) 14667%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 cbn[LoFirrtl.type_of_fexpr] in TP,P. rewrite T in TP. rewrite T value_ref M in P.
 have [_ E]:=node_legacy _ _ _ _ _ _ _ (equation (224,9) 30282%num _ Logic.eq_refl Logic.eq_refl) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in E. cbn[LoFirrtl.type_of_fexpr] in E.
 rewrite E. by rewrite TP P.
Qed.
Lemma guard_35015 :
 (is_zero (Store.acc 9772%num s))=false -> (is_zero (Store.acc 35015%num s))=(is_zero (Store.acc 30289%num s)).
Proof.
 move=>V.
 have B35017:=low_source (234,62) 35017%num Logic.eq_refl Logic.eq_refl.
 have B35018:=select_bit (234,63) 35018%num 30289%num (Lit true) (Read 35017%num) _ _ Logic.eq_refl Logic.eq_refl literal_on B35017.
 have B35016:=select_bit (234,64) 35016%num 9772%num (Read 35018%num) (Read 35017%num) _ _ Logic.eq_refl Logic.eq_refl B35018 B35017.
 rewrite V in B35016.
 have Result:=(read_bit (234,65) 35015%num 35016%num _ Logic.eq_refl Logic.eq_refl B35016).
 move:Result. by case:((is_zero (Store.acc 30289%num s))).
Qed.
Lemma guard_35020 :
 Store.acc 9626%num s=[::true;true] ->
 (is_zero (Store.acc 9772%num s))=false -> (is_zero (Store.acc 35020%num s))=true.
Proof.
 move=>M V.
 have P:=IMCExceptionReferenceOriginIllegal.IMCExceptionReferenceOriginIllegal.no_fetch_page_fault view M.
 have B35022:=low_source (234,56) 35022%num Logic.eq_refl Logic.eq_refl.
 have B35024:=select_bit (234,57) 35024%num 34931%num (Read 35022%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B35022 literal_on.
 have B35023:=select_bit (234,58) 35023%num 34920%num (Read 35024%num) (Read 35022%num) _ _ Logic.eq_refl Logic.eq_refl B35024 B35022.
 rewrite P in B35023.
 have B35021:=select_bit (234,59) 35021%num 9772%num (Read 35023%num) (Read 35022%num) _ _ Logic.eq_refl Logic.eq_refl B35023 B35022.
 rewrite V in B35021.
 exact (read_bit (234,60) 35020%num 35021%num _ Logic.eq_refl Logic.eq_refl B35021).
Qed.
Lemma guard_35026 :
 (is_zero (Store.acc 9772%num s))=false -> (is_zero (Store.acc 35026%num s))=true.
Proof.
 move=>V.
 have B35027:=low_source (234,53) 35027%num Logic.eq_refl Logic.eq_refl.
 exact (read_bit (234,54) 35026%num 35027%num _ Logic.eq_refl Logic.eq_refl B35027).
Qed.
Lemma guard_35029 i :
 (is_zero (Store.acc 9772%num s))=false -> (is_zero (Store.acc (key i) s))=false -> (is_zero (Store.acc 35029%num s))=true.
Proof.
 move=>V K.
 have D:=inactive_default i V K.
 have B35031:=low_source (234,16) 35031%num Logic.eq_refl Logic.eq_refl.
 have B35064:=select_bit (234,17) 35064%num 21080%num (Lit true) (Read 35031%num) _ _ Logic.eq_refl Logic.eq_refl literal_on B35031.
 have B35062:=select_bit (234,18) 35062%num 21070%num (Read 35064%num) (Read 35031%num) _ _ Logic.eq_refl Logic.eq_refl B35064 B35031.
 rewrite (inactive_other i 21070%num K Logic.eq_refl ltac:(destruct i;reflexivity)) in B35062.
 change (bit_off (Read 35062%num) true) in B35062.
 have B35063:=select_bit (234,19) 35063%num 20883%num (Read 35062%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B35062 literal_on.
 have B35058:=select_bit (234,20) 35058%num 20870%num (Read 35063%num) (Read 35062%num) _ _ Logic.eq_refl Logic.eq_refl B35063 B35062.
 rewrite (inactive_other i 20870%num K Logic.eq_refl ltac:(destruct i;reflexivity)) in B35058.
 change (bit_off (Read 35058%num) true) in B35058.
 have B35060:=select_bit (234,21) 35060%num 22263%num (Lit true) (Read 35058%num) _ _ Logic.eq_refl Logic.eq_refl literal_on B35058.
 have B35061:=select_bit (234,22) 35061%num 20071%num (Read 35060%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B35060 literal_on.
 have B35059:=select_bit (234,23) 35059%num 20013%num (Read 35061%num) (Read 35060%num) _ _ Logic.eq_refl Logic.eq_refl B35061 B35060.
 have B35053:=select_bit (234,24) 35053%num 19917%num (Read 35059%num) (Read 35058%num) _ _ Logic.eq_refl Logic.eq_refl B35059 B35058.
 rewrite (inactive_other i 19917%num K Logic.eq_refl ltac:(destruct i;reflexivity)) in B35053.
 change (bit_off (Read 35053%num) true) in B35053.
 have B35055:=select_bit (234,25) 35055%num 22258%num (Lit true) (Read 35053%num) _ _ Logic.eq_refl Logic.eq_refl literal_on B35053.
 have B35057:=select_bit (234,26) 35057%num 19194%num (Read 35055%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B35055 literal_on.
 have B35056:=select_bit (234,27) 35056%num 19168%num (Read 35057%num) (Read 35055%num) _ _ Logic.eq_refl Logic.eq_refl B35057 B35055.
 have B35054:=select_bit (234,28) 35054%num 19110%num (Read 35056%num) (Read 35055%num) _ _ Logic.eq_refl Logic.eq_refl B35056 B35055.
 have B35048:=select_bit (234,29) 35048%num 18992%num (Read 35054%num) (Read 35053%num) _ _ Logic.eq_refl Logic.eq_refl B35054 B35053.
 rewrite (inactive_other i 18992%num K Logic.eq_refl ltac:(destruct i;reflexivity)) in B35048.
 change (bit_off (Read 35048%num) true) in B35048.
 have B35050:=select_bit (234,30) 35050%num 22252%num (Lit true) (Read 35048%num) _ _ Logic.eq_refl Logic.eq_refl literal_on B35048.
 have B35052:=select_bit (234,31) 35052%num 18268%num (Read 35050%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B35050 literal_on.
 have B35051:=select_bit (234,32) 35051%num 18242%num (Read 35052%num) (Read 35050%num) _ _ Logic.eq_refl Logic.eq_refl B35052 B35050.
 have B35049:=select_bit (234,33) 35049%num 18184%num (Read 35051%num) (Read 35050%num) _ _ Logic.eq_refl Logic.eq_refl B35051 B35050.
 have B35044:=select_bit (234,34) 35044%num 18066%num (Read 35049%num) (Read 35048%num) _ _ Logic.eq_refl Logic.eq_refl B35049 B35048.
 rewrite (inactive_other i 18066%num K Logic.eq_refl ltac:(destruct i;reflexivity)) in B35044.
 change (bit_off (Read 35044%num) true) in B35044.
 have B35046:=select_bit (234,35) 35046%num 22246%num (Lit true) (Read 35044%num) _ _ Logic.eq_refl Logic.eq_refl literal_on B35044.
 have B35047:=select_bit (234,36) 35047%num 17309%num (Read 35046%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B35046 literal_on.
 have B35045:=select_bit (234,37) 35045%num 17251%num (Read 35047%num) (Read 35046%num) _ _ Logic.eq_refl Logic.eq_refl B35047 B35046.
 have B35039:=select_bit (234,38) 35039%num 17133%num (Read 35045%num) (Read 35044%num) _ _ Logic.eq_refl Logic.eq_refl B35045 B35044.
 rewrite (inactive_other i 17133%num K Logic.eq_refl ltac:(destruct i;reflexivity)) in B35039.
 change (bit_off (Read 35039%num) true) in B35039.
 have B35041:=select_bit (234,39) 35041%num 22241%num (Lit true) (Read 35039%num) _ _ Logic.eq_refl Logic.eq_refl literal_on B35039.
 have B35043:=select_bit (234,40) 35043%num 16409%num (Read 35041%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B35041 literal_on.
 have B35042:=select_bit (234,41) 35042%num 16383%num (Read 35043%num) (Read 35041%num) _ _ Logic.eq_refl Logic.eq_refl B35043 B35041.
 have B35040:=select_bit (234,42) 35040%num 16325%num (Read 35042%num) (Read 35041%num) _ _ Logic.eq_refl Logic.eq_refl B35042 B35041.
 have B35034:=select_bit (234,43) 35034%num 16207%num (Read 35040%num) (Read 35039%num) _ _ Logic.eq_refl Logic.eq_refl B35040 B35039.
 rewrite (inactive_other i 16207%num K Logic.eq_refl ltac:(destruct i;reflexivity)) in B35034.
 change (bit_off (Read 35034%num) true) in B35034.
 have B35036:=select_bit (234,44) 35036%num 22235%num (Lit true) (Read 35034%num) _ _ Logic.eq_refl Logic.eq_refl literal_on B35034.
 have B35038:=select_bit (234,45) 35038%num 15479%num (Read 35036%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B35036 literal_on.
 have B35037:=select_bit (234,46) 35037%num 15453%num (Read 35038%num) (Read 35036%num) _ _ Logic.eq_refl Logic.eq_refl B35038 B35036.
 have B35035:=select_bit (234,47) 35035%num 15395%num (Read 35037%num) (Read 35036%num) _ _ Logic.eq_refl Logic.eq_refl B35037 B35036.
 have B35033:=select_bit (234,48) 35033%num 15276%num (Read 35035%num) (Read 35034%num) _ _ Logic.eq_refl Logic.eq_refl B35035 B35034.
 rewrite (inactive_other i 15276%num K Logic.eq_refl ltac:(destruct i;reflexivity)) in B35033.
 change (bit_off (Read 35033%num) true) in B35033.
 have B35032:=select_bit (234,49) 35032%num 22229%num (Lit true) (Read 35033%num) _ _ Logic.eq_refl Logic.eq_refl literal_on B35033.
 rewrite D in B35032.
 have B35030:=select_bit (234,50) 35030%num 9772%num (Read 35032%num) (Read 35031%num) _ _ Logic.eq_refl Logic.eq_refl B35032 B35031.
 rewrite V in B35030.
 exact (read_bit (234,51) 35029%num 35030%num _ Logic.eq_refl Logic.eq_refl B35030).
Qed.
Lemma guard_36074 i :
 (is_zero (Store.acc 9772%num s))=false -> (is_zero (Store.acc (key i) s))=false -> (is_zero (Store.acc 36074%num s))=true.
Proof.
 move=>V K.
 have B36076:=low_source (225,100) 36076%num Logic.eq_refl Logic.eq_refl.
 have B36098:=select_bit (225,101) 36098%num 33088%num (Read 36076%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B36076 literal_on.
 have B36096:=select_bit (225,102) 36096%num 33018%num (Read 36098%num) (Read 36076%num) _ _ Logic.eq_refl Logic.eq_refl B36098 B36076.
 rewrite (inactive_other i 33018%num K Logic.eq_refl ltac:(destruct i;reflexivity)) in B36096.
 change (bit_off (Read 36096%num) true) in B36096.
 have B36097:=select_bit (225,103) 36097%num 32968%num (Read 36096%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B36096 literal_on.
 have B36093:=select_bit (225,104) 36093%num 32893%num (Read 36097%num) (Read 36096%num) _ _ Logic.eq_refl Logic.eq_refl B36097 B36096.
 rewrite (inactive_other i 32893%num K Logic.eq_refl ltac:(destruct i;reflexivity)) in B36093.
 change (bit_off (Read 36093%num) true) in B36093.
 have B36095:=select_bit (225,105) 36095%num 32884%num (Read 36093%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B36093 literal_on.
 have B36094:=select_bit (225,106) 36094%num 32880%num (Read 36095%num) (Read 36093%num) _ _ Logic.eq_refl Logic.eq_refl B36095 B36093.
 have B36090:=select_bit (225,107) 36090%num 32868%num (Read 36094%num) (Read 36093%num) _ _ Logic.eq_refl Logic.eq_refl B36094 B36093.
 rewrite (inactive_other i 32868%num K Logic.eq_refl ltac:(destruct i;reflexivity)) in B36090.
 change (bit_off (Read 36090%num) true) in B36090.
 have B36092:=select_bit (225,108) 36092%num 32859%num (Read 36090%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B36090 literal_on.
 have B36091:=select_bit (225,109) 36091%num 32855%num (Read 36092%num) (Read 36090%num) _ _ Logic.eq_refl Logic.eq_refl B36092 B36090.
 have B36087:=select_bit (225,110) 36087%num 32843%num (Read 36091%num) (Read 36090%num) _ _ Logic.eq_refl Logic.eq_refl B36091 B36090.
 rewrite (inactive_other i 32843%num K Logic.eq_refl ltac:(destruct i;reflexivity)) in B36087.
 change (bit_off (Read 36087%num) true) in B36087.
 have B36089:=select_bit (225,111) 36089%num 32834%num (Read 36087%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B36087 literal_on.
 have B36088:=select_bit (225,112) 36088%num 32830%num (Read 36089%num) (Read 36087%num) _ _ Logic.eq_refl Logic.eq_refl B36089 B36087.
 have B36084:=select_bit (225,113) 36084%num 32818%num (Read 36088%num) (Read 36087%num) _ _ Logic.eq_refl Logic.eq_refl B36088 B36087.
 rewrite (inactive_other i 32818%num K Logic.eq_refl ltac:(destruct i;reflexivity)) in B36084.
 change (bit_off (Read 36084%num) true) in B36084.
 have B36086:=select_bit (225,114) 36086%num 32809%num (Read 36084%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B36084 literal_on.
 have B36085:=select_bit (225,115) 36085%num 32805%num (Read 36086%num) (Read 36084%num) _ _ Logic.eq_refl Logic.eq_refl B36086 B36084.
 have B36081:=select_bit (225,116) 36081%num 32793%num (Read 36085%num) (Read 36084%num) _ _ Logic.eq_refl Logic.eq_refl B36085 B36084.
 rewrite (inactive_other i 32793%num K Logic.eq_refl ltac:(destruct i;reflexivity)) in B36081.
 change (bit_off (Read 36081%num) true) in B36081.
 have B36083:=select_bit (225,117) 36083%num 32784%num (Read 36081%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B36081 literal_on.
 have B36082:=select_bit (225,118) 36082%num 32780%num (Read 36083%num) (Read 36081%num) _ _ Logic.eq_refl Logic.eq_refl B36083 B36081.
 have B36078:=select_bit (225,119) 36078%num 32768%num (Read 36082%num) (Read 36081%num) _ _ Logic.eq_refl Logic.eq_refl B36082 B36081.
 rewrite (inactive_other i 32768%num K Logic.eq_refl ltac:(destruct i;reflexivity)) in B36078.
 change (bit_off (Read 36078%num) true) in B36078.
 have B36080:=select_bit (225,120) 36080%num 32759%num (Read 36078%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B36078 literal_on.
 have B36079:=select_bit (225,121) 36079%num 32755%num (Read 36080%num) (Read 36078%num) _ _ Logic.eq_refl Logic.eq_refl B36080 B36078.
 have B36077:=select_bit (225,122) 36077%num 32743%num (Read 36079%num) (Read 36078%num) _ _ Logic.eq_refl Logic.eq_refl B36079 B36078.
 rewrite (inactive_other i 32743%num K Logic.eq_refl ltac:(destruct i;reflexivity)) in B36077.
 change (bit_off (Read 36077%num) true) in B36077.
 have B36075:=select_bit (225,123) 36075%num 9772%num (Read 36077%num) (Read 36076%num) _ _ Logic.eq_refl Logic.eq_refl B36077 B36076.
 rewrite V in B36075.
 exact (read_bit (225,124) 36074%num 36075%num _ Logic.eq_refl Logic.eq_refl B36075).
Qed.
Lemma guard_36279 :
 Store.acc 9626%num s=[::true;true] ->
 (is_zero (Store.acc 9772%num s))=false -> (is_zero (Store.acc 36279%num s))=(is_zero (Store.acc 30276%num s)).
Proof.
 move=>M V.
 have P:=machine_call_mode M.
 have B36281:=low_source (224,27) 36281%num Logic.eq_refl Logic.eq_refl.
 have B36283:=select_bit (224,28) 36283%num 30282%num (Lit true) (Read 36281%num) _ _ Logic.eq_refl Logic.eq_refl literal_on B36281.
 rewrite P in B36283.
 have B36282:=select_bit (224,29) 36282%num 30276%num (Read 36283%num) (Read 36281%num) _ _ Logic.eq_refl Logic.eq_refl B36283 B36281.
 have B36280:=select_bit (224,30) 36280%num 9772%num (Read 36282%num) (Read 36281%num) _ _ Logic.eq_refl Logic.eq_refl B36282 B36281.
 rewrite V in B36280.
 have Result:=(read_bit (224,31) 36279%num 36280%num _ Logic.eq_refl Logic.eq_refl B36280).
 move:Result. by case:((is_zero (Store.acc 30276%num s))).
Qed.
Lemma guard_36285 :
 Store.acc 9626%num s=[::true;true] ->
 (is_zero (Store.acc 9772%num s))=false -> (is_zero (Store.acc 36285%num s))=true.
Proof.
 move=>M V.
 have P:=machine_call_mode M.
 have B36287:=low_source (224,20) 36287%num Logic.eq_refl Logic.eq_refl.
 have B36290:=select_bit (224,21) 36290%num 30284%num (Lit true) (Read 36287%num) _ _ Logic.eq_refl Logic.eq_refl literal_on B36287.
 have B36289:=select_bit (224,22) 36289%num 30282%num (Read 36287%num) (Read 36290%num) _ _ Logic.eq_refl Logic.eq_refl B36287 B36290.
 rewrite P in B36289.
 have B36288:=select_bit (224,23) 36288%num 30276%num (Read 36289%num) (Read 36287%num) _ _ Logic.eq_refl Logic.eq_refl B36289 B36287.
 have B36286:=select_bit (224,24) 36286%num 9772%num (Read 36288%num) (Read 36287%num) _ _ Logic.eq_refl Logic.eq_refl B36288 B36287.
 rewrite V in B36286.
 have Result:=(read_bit (224,25) 36285%num 36286%num _ Logic.eq_refl Logic.eq_refl B36286).
 move:Result. by case:((is_zero (Store.acc 30276%num s))).
Qed.
Lemma guard_36292 :
 Store.acc 9626%num s=[::true;true] ->
 (is_zero (Store.acc 9772%num s))=false -> (is_zero (Store.acc 36292%num s))=true.
Proof.
 move=>M V.
 have P:=machine_call_mode M.
 have B36294:=low_source (224,10) 36294%num Logic.eq_refl Logic.eq_refl.
 have B36298:=select_bit (224,13) 36298%num 30285%num (Lit true) (Read 36294%num) _ _ Logic.eq_refl Logic.eq_refl literal_on B36294.
 have B36297:=select_bit (224,14) 36297%num 30284%num (Read 36294%num) (Read 36298%num) _ _ Logic.eq_refl Logic.eq_refl B36294 B36298.
 have B36296:=select_bit (224,15) 36296%num 30282%num (Read 36294%num) (Read 36297%num) _ _ Logic.eq_refl Logic.eq_refl B36294 B36297.
 rewrite P in B36296.
 have B36295:=select_bit (224,16) 36295%num 30276%num (Read 36296%num) (Read 36294%num) _ _ Logic.eq_refl Logic.eq_refl B36296 B36294.
 have B36293:=select_bit (224,17) 36293%num 9772%num (Read 36295%num) (Read 36294%num) _ _ Logic.eq_refl Logic.eq_refl B36295 B36294.
 rewrite V in B36293.
 have Result:=(read_bit (224,18) 36292%num 36293%num _ Logic.eq_refl Logic.eq_refl B36293).
 move:Result. by case:((is_zero (Store.acc 30276%num s))).
Qed.
Lemma guard_36300 :
 (is_zero (Store.acc 9772%num s))=false -> (is_zero (Store.acc 36300%num s))=
  let r0:=if (is_zero (Store.acc 30795%num s)) then true else if (is_zero (Store.acc 31016%num s)) then true else false in
  let r1:=if (is_zero (Store.acc 30547%num s)) then r0 else if (is_zero (Store.acc 30587%num s)) then false else r0 in
  let r2:=if (is_zero (Store.acc 30298%num s)) then r1 else if (is_zero (Store.acc 30338%num s)) then false else r1 in
  let r3:=if (is_zero (Store.acc 28098%num s)) then r2 else if (is_zero (Store.acc 28138%num s)) then false else r2 in
  r3.
Proof.
 move=>V.
 have B36302:=low_source (223,125) 36302%num Logic.eq_refl Logic.eq_refl.
 have B36310:=select_bit (223,126) 36310%num 31016%num (Lit true) (Read 36302%num) _ _ Logic.eq_refl Logic.eq_refl literal_on B36302.
 have B36308:=select_bit (223,127) 36308%num 30795%num (Read 36310%num) (Read 36302%num) _ _ Logic.eq_refl Logic.eq_refl B36310 B36302.
 have B36309:=select_bit (224,0) 36309%num 30587%num (Read 36308%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B36308 literal_on.
 have B36306:=select_bit (224,1) 36306%num 30547%num (Read 36309%num) (Read 36308%num) _ _ Logic.eq_refl Logic.eq_refl B36309 B36308.
 have B36307:=select_bit (224,2) 36307%num 30338%num (Read 36306%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B36306 literal_on.
 have B36304:=select_bit (224,3) 36304%num 30298%num (Read 36307%num) (Read 36306%num) _ _ Logic.eq_refl Logic.eq_refl B36307 B36306.
 have B36305:=select_bit (224,4) 36305%num 28138%num (Read 36304%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B36304 literal_on.
 have B36303:=select_bit (224,5) 36303%num 28098%num (Read 36305%num) (Read 36304%num) _ _ Logic.eq_refl Logic.eq_refl B36305 B36304.
 have B36301:=select_bit (224,6) 36301%num 9772%num (Read 36303%num) (Read 36302%num) _ _ Logic.eq_refl Logic.eq_refl B36303 B36302.
 rewrite V in B36301.
 exact (read_bit (224,7) 36300%num 36301%num _ Logic.eq_refl Logic.eq_refl B36301).
Qed.
Lemma guard_36324 :
 (is_zero (Store.acc 9772%num s))=false -> (is_zero (Store.acc 36324%num s))=
  let r0:=if (is_zero (Store.acc 32400%num s)) then true else if (is_zero (Store.acc 32486%num s)) then false else true in
  let r1:=if (is_zero (Store.acc 32041%num s)) then r0 else if (is_zero (Store.acc 32143%num s)) then false else r0 in
  let r2:=if (is_zero (Store.acc 31682%num s)) then r1 else if (is_zero (Store.acc 31784%num s)) then false else r1 in
  let r3:=if (is_zero (Store.acc 31377%num s)) then r2 else if (is_zero (Store.acc 31677%num s)) then r2 else false in
  let r4:=if (is_zero (Store.acc 31021%num s)) then r3 else if (is_zero (Store.acc 31123%num s)) then false else r3 in
  let r5:=if (is_zero (Store.acc 28704%num s)) then r4 else if (is_zero (Store.acc 28806%num s)) then false else r4 in
  let r6:=if (is_zero (Store.acc 28347%num s)) then r5 else if (is_zero (Store.acc 28449%num s)) then false else r5 in
  r6.
Proof.
 move=>V.
 have B36326:=low_source (223,94) 36326%num Logic.eq_refl Logic.eq_refl.
 have B36340:=select_bit (223,95) 36340%num 32486%num (Read 36326%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B36326 literal_on.
 have B36338:=select_bit (223,96) 36338%num 32400%num (Read 36340%num) (Read 36326%num) _ _ Logic.eq_refl Logic.eq_refl B36340 B36326.
 have B36339:=select_bit (223,97) 36339%num 32143%num (Read 36338%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B36338 literal_on.
 have B36336:=select_bit (223,98) 36336%num 32041%num (Read 36339%num) (Read 36338%num) _ _ Logic.eq_refl Logic.eq_refl B36339 B36338.
 have B36337:=select_bit (223,99) 36337%num 31784%num (Read 36336%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B36336 literal_on.
 have B36334:=select_bit (223,100) 36334%num 31682%num (Read 36337%num) (Read 36336%num) _ _ Logic.eq_refl Logic.eq_refl B36337 B36336.
 have B36335:=select_bit (223,101) 36335%num 31677%num (Lit true) (Read 36334%num) _ _ Logic.eq_refl Logic.eq_refl literal_on B36334.
 have B36332:=select_bit (223,102) 36332%num 31377%num (Read 36335%num) (Read 36334%num) _ _ Logic.eq_refl Logic.eq_refl B36335 B36334.
 have B36333:=select_bit (223,103) 36333%num 31123%num (Read 36332%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B36332 literal_on.
 have B36330:=select_bit (223,104) 36330%num 31021%num (Read 36333%num) (Read 36332%num) _ _ Logic.eq_refl Logic.eq_refl B36333 B36332.
 have B36331:=select_bit (223,105) 36331%num 28806%num (Read 36330%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B36330 literal_on.
 have B36328:=select_bit (223,106) 36328%num 28704%num (Read 36331%num) (Read 36330%num) _ _ Logic.eq_refl Logic.eq_refl B36331 B36330.
 have B36329:=select_bit (223,107) 36329%num 28449%num (Read 36328%num) (Lit true) _ _ Logic.eq_refl Logic.eq_refl B36328 literal_on.
 have B36327:=select_bit (223,108) 36327%num 28347%num (Read 36329%num) (Read 36328%num) _ _ Logic.eq_refl Logic.eq_refl B36329 B36328.
 have B36325:=select_bit (223,109) 36325%num 9772%num (Read 36327%num) (Read 36326%num) _ _ Logic.eq_refl Logic.eq_refl B36327 B36326.
 rewrite V in B36325.
 exact (read_bit (223,110) 36324%num 36325%num _ Logic.eq_refl Logic.eq_refl B36325).
Qed.

(* The upper five selectors do not depend on the failing address.
   The ECALL comparison is the only additional instruction test before
   the memory priorities. *)
Lemma prefix_8 i :
 Store.acc 9626%num s=[::true;true] ->
 (is_zero (Store.acc 9772%num s))=false -> (is_zero (Store.acc (key i) s))=false -> i<>EBREAK ->
 reference_clear 8.
Proof.
 move=>M V K Ne k A B. destruct k as [|[|[|[|[|[|[|[|[|[|[|[|[|[|k]]]]]]]]]]]]]]; try discriminate A; try discriminate B.
 - exact (guard_36074 i V K).
 - exact (guard_35029 i V K).
 - exact (guard_35026 V).
 - exact (guard_35020 M V).
 - change ((is_zero (Store.acc 35015%num s))=true). rewrite (guard_35015 V).
   apply (inactive_other i 30289%num K Logic.eq_refl). destruct i; try reflexivity. by exfalso; apply Ne.
Qed.
Lemma prefix_5 i :
 Store.acc 9626%num s=[::true;true] ->
 (is_zero (Store.acc 9772%num s))=false -> (is_zero (Store.acc (key i) s))=false -> i<>EBREAK -> i<>ECALL ->
 reference_clear 5.
Proof.
 move=>M V K E C k A B. case H:(8<k).
 - exact (prefix_8 i M V K E k H B).
 destruct k as [|[|[|[|[|[|[|[|[|k]]]]]]]]]; try discriminate A; try discriminate H.
 - exact (guard_36292 M V).
 - exact (guard_36285 M V).
 - change ((is_zero (Store.acc 36279%num s))=true). rewrite (guard_36279 M V).
   apply (inactive_other i 30276%num K Logic.eq_refl). destruct i; try reflexivity. by exfalso; apply C.
Qed.
Lemma prefix_4 i :
 Store.acc 9626%num s=[::true;true] ->
 (is_zero (Store.acc 9772%num s))=false -> (is_zero (Store.acc (key i) s))=false -> priority_index i= 4 ->
 reference_clear 4.
Proof.
 move=>M V K Load k A B. case H:(5<k).
 - exact (prefix_5 i M V K ltac:(move=>Eq; subst i; discriminate Load) ltac:(move=>Eq; subst i; discriminate Load) k H B).
 destruct k as [|[|[|[|[|[|k]]]]]]; try discriminate A; try discriminate H.
 change ((is_zero (Store.acc 36300%num s))=true). rewrite (guard_36300 V).
 rewrite (inactive_other i 28098%num K Logic.eq_refl ltac:(destruct i;try discriminate Load;reflexivity)).
 rewrite (inactive_other i 30298%num K Logic.eq_refl ltac:(destruct i;try discriminate Load;reflexivity)).
 rewrite (inactive_other i 30547%num K Logic.eq_refl ltac:(destruct i;try discriminate Load;reflexivity)).
 rewrite (inactive_other i 30795%num K Logic.eq_refl ltac:(destruct i;try discriminate Load;reflexivity)).
 reflexivity.
Qed.
Theorem reference_selected i :
 Store.acc 9626%num s=[::true;true] ->
 (is_zero (Store.acc 9772%num s))=false -> (is_zero (Store.acc (key i) s))=false -> event_condition i s ->
 (is_zero (Store.acc (reference_guard i) s))=false /\ reference_clear (priority_index i).
Proof.
 move=>M V K Cond.
 split.
 - destruct i.
   + change ((is_zero (Store.acc 36279%num s))=false). rewrite (guard_36279 M V). exact K.
   + change ((is_zero (Store.acc 35015%num s))=false). rewrite (guard_35015 V). exact K.
   + change ((is_zero (Store.acc 36324%num s))=false). rewrite (guard_36324 V).
     have Fail:=proj2 (exact_alignment view LH ltac:(discriminate)) Cond.
     change ((is_zero (Store.acc 32143%num s))=true) in Fail.
     change ((is_zero (Store.acc 32041%num s))=false) in K.
     rewrite (inactive_other LH 28347%num K Logic.eq_refl Logic.eq_refl).
     rewrite (inactive_other LH 28704%num K Logic.eq_refl Logic.eq_refl).
     rewrite (inactive_other LH 31021%num K Logic.eq_refl Logic.eq_refl).
     rewrite (inactive_other LH 31377%num K Logic.eq_refl Logic.eq_refl).
     rewrite (inactive_other LH 31682%num K Logic.eq_refl Logic.eq_refl).
     by rewrite K Fail.
   + change ((is_zero (Store.acc 36324%num s))=false). rewrite (guard_36324 V).
     have Fail:=proj2 (exact_alignment view LW ltac:(discriminate)) Cond.
     change ((is_zero (Store.acc 31784%num s))=true) in Fail.
     change ((is_zero (Store.acc 31682%num s))=false) in K.
     rewrite (inactive_other LW 28347%num K Logic.eq_refl Logic.eq_refl).
     rewrite (inactive_other LW 28704%num K Logic.eq_refl Logic.eq_refl).
     rewrite (inactive_other LW 31021%num K Logic.eq_refl Logic.eq_refl).
     rewrite (inactive_other LW 31377%num K Logic.eq_refl Logic.eq_refl).
     by rewrite K Fail.
   + change ((is_zero (Store.acc 36324%num s))=false). rewrite (guard_36324 V).
     have Fail:=proj2 (exact_alignment view LHU ltac:(discriminate)) Cond.
     change ((is_zero (Store.acc 31123%num s))=true) in Fail.
     change ((is_zero (Store.acc 31021%num s))=false) in K.
     rewrite (inactive_other LHU 28347%num K Logic.eq_refl Logic.eq_refl).
     rewrite (inactive_other LHU 28704%num K Logic.eq_refl Logic.eq_refl).
     by rewrite K Fail.
   + change ((is_zero (Store.acc 36324%num s))=false). rewrite (guard_36324 V).
     have Fail:=proj2 (exact_alignment view LWU ltac:(discriminate)) Cond.
     change ((is_zero (Store.acc 28806%num s))=true) in Fail.
     change ((is_zero (Store.acc 28704%num s))=false) in K.
     rewrite (inactive_other LWU 28347%num K Logic.eq_refl Logic.eq_refl).
     by rewrite K Fail.
   + change ((is_zero (Store.acc 36324%num s))=false). rewrite (guard_36324 V).
     have Fail:=proj2 (exact_alignment view LD ltac:(discriminate)) Cond.
     change ((is_zero (Store.acc 28449%num s))=true) in Fail.
     change ((is_zero (Store.acc 28347%num s))=false) in K.
     by rewrite K Fail.
   + change ((is_zero (Store.acc 36300%num s))=false). rewrite (guard_36300 V).
     have Fail:=proj2 (exact_alignment view SH ltac:(discriminate)) Cond.
     change ((is_zero (Store.acc 30587%num s))=true) in Fail.
     change ((is_zero (Store.acc 30547%num s))=false) in K.
     rewrite (inactive_other SH 28098%num K Logic.eq_refl Logic.eq_refl).
     rewrite (inactive_other SH 30298%num K Logic.eq_refl Logic.eq_refl).
     by rewrite K Fail.
   + change ((is_zero (Store.acc 36300%num s))=false). rewrite (guard_36300 V).
     have Fail:=proj2 (exact_alignment view SW ltac:(discriminate)) Cond.
     change ((is_zero (Store.acc 30338%num s))=true) in Fail.
     change ((is_zero (Store.acc 30298%num s))=false) in K.
     rewrite (inactive_other SW 28098%num K Logic.eq_refl Logic.eq_refl).
     by rewrite K Fail.
   + change ((is_zero (Store.acc 36300%num s))=false). rewrite (guard_36300 V).
     have Fail:=proj2 (exact_alignment view SD ltac:(discriminate)) Cond.
     change ((is_zero (Store.acc 28138%num s))=true) in Fail.
     change ((is_zero (Store.acc 28098%num s))=false) in K.
     by rewrite K Fail.
 - destruct i.
   + exact (prefix_8 ECALL M V K ltac:(discriminate)).
   + move=>k A B. change (is_true (13<k)) in A.
     destruct k as [|[|[|[|[|[|[|[|[|[|[|[|[|[|k]]]]]]]]]]]]]]; try discriminate A; discriminate B.
   + exact (prefix_4 LH M V K Logic.eq_refl).
   + exact (prefix_4 LW M V K Logic.eq_refl).
   + exact (prefix_4 LHU M V K Logic.eq_refl).
   + exact (prefix_4 LWU M V K Logic.eq_refl).
   + exact (prefix_4 LD M V K Logic.eq_refl).
   + exact (prefix_5 SH M V K ltac:(discriminate) ltac:(discriminate)).
   + exact (prefix_5 SW M V K ltac:(discriminate) ltac:(discriminate)).
   + exact (prefix_5 SD M V K ltac:(discriminate) ltac:(discriminate)).
Qed.
End Actual.
Print Assumptions guard_35015.
Print Assumptions guard_36279.
Print Assumptions guard_36300.
Print Assumptions guard_36324.
Print Assumptions reference_selected.
End IMCExceptionReferenceOriginWinning.
