From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ParameterizedRFTransitionCone LoExpressionFacts ReferenceMemoryForwardValidAlignmentNodes.
Module ReferenceMemoryAlignmentExact.




Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env firrtl.LoCircuit.LoCircuit.reg_ids.
Section Edge.
Context {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Let store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
Let te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view.
Let T39339 : TE.vtyp (39339%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39339 view.
Let T39348 : TE.vtyp (39348%num) te=Fuint 3 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39348 view.
Let T39338 : TE.vtyp (39338%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39338 view.
Let T39342 : TE.vtyp (39342%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39342 view.
Let T39347 : TE.vtyp (39347%num) te=Fuint 2 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39347 view.
Let T39341 : TE.vtyp (39341%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39341 view.
Let T39344 : TE.vtyp (39344%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39344 view.
Let T39345 : TE.vtyp (39345%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39345 view.
Let T39343 : TE.vtyp (39343%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39343 view.
Let T39340 : TE.vtyp (39340%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39340 view.
Let T39337 : TE.vtyp (39337%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39337 view.
Let T28449 : TE.vtyp (28449%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_28449 view.
Let T39148 : TE.vtyp (39148%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39148 view.
Let T39157 : TE.vtyp (39157%num) te=Fuint 3 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39157 view.
Let T39147 : TE.vtyp (39147%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39147 view.
Let T39151 : TE.vtyp (39151%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39151 view.
Let T39156 : TE.vtyp (39156%num) te=Fuint 2 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39156 view.
Let T39150 : TE.vtyp (39150%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39150 view.
Let T39153 : TE.vtyp (39153%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39153 view.
Let T39154 : TE.vtyp (39154%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39154 view.
Let T39152 : TE.vtyp (39152%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39152 view.
Let T39149 : TE.vtyp (39149%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39149 view.
Let T39146 : TE.vtyp (39146%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_39146 view.
Let T28806 : TE.vtyp (28806%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_28806 view.
Let T38957 : TE.vtyp (38957%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38957 view.
Let T38966 : TE.vtyp (38966%num) te=Fuint 3 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38966 view.
Let T38956 : TE.vtyp (38956%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38956 view.
Let T38960 : TE.vtyp (38960%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38960 view.
Let T38965 : TE.vtyp (38965%num) te=Fuint 2 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38965 view.
Let T38959 : TE.vtyp (38959%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38959 view.
Let T38962 : TE.vtyp (38962%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38962 view.
Let T38963 : TE.vtyp (38963%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38963 view.
Let T38961 : TE.vtyp (38961%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38961 view.
Let T38958 : TE.vtyp (38958%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38958 view.
Let T38955 : TE.vtyp (38955%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38955 view.
Let T31123 : TE.vtyp (31123%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_31123 view.
Let T38589 : TE.vtyp (38589%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38589 view.
Let T38598 : TE.vtyp (38598%num) te=Fuint 3 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38598 view.
Let T38588 : TE.vtyp (38588%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38588 view.
Let T38592 : TE.vtyp (38592%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38592 view.
Let T38597 : TE.vtyp (38597%num) te=Fuint 2 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38597 view.
Let T38591 : TE.vtyp (38591%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38591 view.
Let T38594 : TE.vtyp (38594%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38594 view.
Let T38595 : TE.vtyp (38595%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38595 view.
Let T38593 : TE.vtyp (38593%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38593 view.
Let T38590 : TE.vtyp (38590%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38590 view.
Let T38587 : TE.vtyp (38587%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38587 view.
Let T31784 : TE.vtyp (31784%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_31784 view.
Let T38398 : TE.vtyp (38398%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38398 view.
Let T38407 : TE.vtyp (38407%num) te=Fuint 3 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38407 view.
Let T38397 : TE.vtyp (38397%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38397 view.
Let T38401 : TE.vtyp (38401%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38401 view.
Let T38406 : TE.vtyp (38406%num) te=Fuint 2 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38406 view.
Let T38400 : TE.vtyp (38400%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38400 view.
Let T38403 : TE.vtyp (38403%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38403 view.
Let T38404 : TE.vtyp (38404%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38404 view.
Let T38402 : TE.vtyp (38402%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38402 view.
Let T38399 : TE.vtyp (38399%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38399 view.
Let T38396 : TE.vtyp (38396%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38396 view.
Let T32143 : TE.vtyp (32143%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_32143 view.
Let T38207 : TE.vtyp (38207%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38207 view.
Let T38216 : TE.vtyp (38216%num) te=Fuint 3 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38216 view.
Let T38206 : TE.vtyp (38206%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38206 view.
Let T38210 : TE.vtyp (38210%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38210 view.
Let T38215 : TE.vtyp (38215%num) te=Fuint 2 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38215 view.
Let T38209 : TE.vtyp (38209%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38209 view.
Let T38212 : TE.vtyp (38212%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38212 view.
Let T38213 : TE.vtyp (38213%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38213 view.
Let T38211 : TE.vtyp (38211%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38211 view.
Let T38208 : TE.vtyp (38208%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38208 view.
Let T38205 : TE.vtyp (38205%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_38205 view.
Let T32486 : TE.vtyp (32486%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_32486 view.
Let T37265 : TE.vtyp (37265%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37265 view.
Let T37274 : TE.vtyp (37274%num) te=Fuint 3 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37274 view.
Let T37264 : TE.vtyp (37264%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37264 view.
Let T37268 : TE.vtyp (37268%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37268 view.
Let T37273 : TE.vtyp (37273%num) te=Fuint 2 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37273 view.
Let T37267 : TE.vtyp (37267%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37267 view.
Let T37270 : TE.vtyp (37270%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37270 view.
Let T37271 : TE.vtyp (37271%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37271 view.
Let T37269 : TE.vtyp (37269%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37269 view.
Let T37266 : TE.vtyp (37266%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37266 view.
Let T37263 : TE.vtyp (37263%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37263 view.
Let T28138 : TE.vtyp (28138%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_28138 view.
Let T37074 : TE.vtyp (37074%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37074 view.
Let T37083 : TE.vtyp (37083%num) te=Fuint 3 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37083 view.
Let T37073 : TE.vtyp (37073%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37073 view.
Let T37077 : TE.vtyp (37077%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37077 view.
Let T37082 : TE.vtyp (37082%num) te=Fuint 2 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37082 view.
Let T37076 : TE.vtyp (37076%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37076 view.
Let T37079 : TE.vtyp (37079%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37079 view.
Let T37080 : TE.vtyp (37080%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37080 view.
Let T37078 : TE.vtyp (37078%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37078 view.
Let T37075 : TE.vtyp (37075%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37075 view.
Let T37072 : TE.vtyp (37072%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_37072 view.
Let T30338 : TE.vtyp (30338%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_30338 view.
Let T36883 : TE.vtyp (36883%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_36883 view.
Let T36892 : TE.vtyp (36892%num) te=Fuint 3 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_36892 view.
Let T36882 : TE.vtyp (36882%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_36882 view.
Let T36886 : TE.vtyp (36886%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_36886 view.
Let T36891 : TE.vtyp (36891%num) te=Fuint 2 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_36891 view.
Let T36885 : TE.vtyp (36885%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_36885 view.
Let T36888 : TE.vtyp (36888%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_36888 view.
Let T36889 : TE.vtyp (36889%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_36889 view.
Let T36887 : TE.vtyp (36887%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_36887 view.
Let T36884 : TE.vtyp (36884%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_36884 view.
Let T36881 : TE.vtyp (36881%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_36881 view.
Let T30587 : TE.vtyp (30587%num) te=Fuint 1 := NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.type_30587 view.
Lemma eq_zero_1 word:size word = 1 ->
 LoFirrtl.binop_bcmp Beq word[::false]=[::is_zero word].
Proof.
 move=>Width. cbn[LoFirrtl.binop_bcmp]. rewrite Width /= ?subnn ?zext0.
 change([::word==zeros 1]=[::is_zero word]).
 have Zero:=is_zero_eq_zeros word. rewrite Width in Zero. by rewrite -Zero.
Qed.
Lemma eq_zero_2 word:size word = 2 ->
 LoFirrtl.binop_bcmp Beq word[::false]=[::is_zero word].
Proof.
 move=>Width. cbn[LoFirrtl.binop_bcmp]. rewrite Width /= ?subnn ?zext0.
 change([::word==zeros 2]=[::is_zero word]).
 have Zero:=is_zero_eq_zeros word. rewrite Width in Zero. by rewrite -Zero.
Qed.
Lemma eq_zero_3 word:size word = 3 ->
 LoFirrtl.binop_bcmp Beq word[::false]=[::is_zero word].
Proof.
 move=>Width. cbn[LoFirrtl.binop_bcmp]. rewrite Width /= ?subnn ?zext0.
 change([::word==zeros 3]=[::is_zero word]).
 have Zero:=is_zero_eq_zeros word. rewrite Width in Zero. by rewrite -Zero.
Qed.
Lemma exact_32143 : Store.acc (32143%num) store=[::is_zero(extract 0 0(Store.acc (38405%num) store))].
Proof.
 have N38404:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38404%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 55 right;left;reflexivity).
 have [_ E38404]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38404%num) _ N38404 Logic.eq_refl.
 change (Store.acc (38404%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 0 0 (Store.acc (38405%num) store))) in E38404.
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_extract 0 0 _)) in E38404.
 have N38402:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38402%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 56 right;left;reflexivity).
 have [_ E38402]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38402%num) _ N38402 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E38402.
 cbn [LoFirrtl.type_of_fexpr] in E38402. rewrite T38404 in E38402.
 change (Store.acc (38402%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (Store.acc (38404%num) store) [::false])) in E38402.
 rewrite E38404 in E38402.
 rewrite (eq_zero_1 _ (size_extract 0 0 _)) in E38402.
 change (Store.acc (38402%num) store=[::is_zero(extract 0 0(Store.acc (38405%num) store))]) in E38402.
 have N38403:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38403%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 54 right;left;reflexivity).
 have [_ E38403]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38403%num) _ N38403 Logic.eq_refl.
 change (Store.acc (38403%num) store=[::true]) in E38403.
 have N38399:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38399%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 57 right;left;reflexivity).
 have [_ E38399]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38399%num) _ N38399 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E38399.
 cbn [LoFirrtl.type_of_fexpr] in E38399.
 rewrite T38402 in E38399.
 rewrite E38403 in E38399.
 rewrite E38402 in E38399.
 change (Store.acc (38399%num) store=[::is_zero(extract 0 0(Store.acc (38405%num) store))]) in E38399.
 have N38401:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38401%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 51 right;left;reflexivity).
 have [_ E38401]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38401%num) _ N38401 Logic.eq_refl.
 change (Store.acc (38401%num) store=[::false]) in E38401.
 have N38396:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38396%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 58 right;left;reflexivity).
 have [_ E38396]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38396%num) _ N38396 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E38396.
 cbn [LoFirrtl.type_of_fexpr] in E38396.
 rewrite T38400 in E38396.
 rewrite T38399 in E38396.
 rewrite E38401 in E38396.
 rewrite E38399 in E38396.
 change (Store.acc (38396%num) store=[::is_zero(extract 0 0(Store.acc (38405%num) store))]) in E38396.
 have N38398:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38398%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 48 right;left;reflexivity).
 have [_ E38398]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38398%num) _ N38398 Logic.eq_refl.
 change (Store.acc (38398%num) store=[::false]) in E38398.
 have N32143:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (32143%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 59 right;left;reflexivity).
 have [_ E32143]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (32143%num) _ N32143 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E32143.
 cbn [LoFirrtl.type_of_fexpr] in E32143.
 rewrite T38397 in E32143.
 rewrite T38396 in E32143.
 rewrite E38398 in E32143.
 rewrite E38396 in E32143.
 change (Store.acc (32143%num) store=[::is_zero(extract 0 0(Store.acc (38405%num) store))]) in E32143.
 exact E32143.
Qed.
Lemma exact_31784 : Store.acc (31784%num) store=[::is_zero(extract 1 0(Store.acc (38596%num) store))].
Proof.
 have N38597:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38597%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 40 right;left;reflexivity).
 have [_ E38597]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38597%num) _ N38597 Logic.eq_refl.
 change (Store.acc (38597%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 2) (extract 1 0 (Store.acc (38596%num) store))) in E38597.
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_extract 1 0 _)) in E38597.
 have N38591:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38591%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 41 right;left;reflexivity).
 have [_ E38591]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38591%num) _ N38591 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E38591.
 cbn [LoFirrtl.type_of_fexpr] in E38591. rewrite T38597 in E38591.
 change (Store.acc (38591%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (Store.acc (38597%num) store) [::false])) in E38591.
 rewrite E38597 in E38591.
 rewrite (eq_zero_2 _ (size_extract 1 0 _)) in E38591.
 change (Store.acc (38591%num) store=[::is_zero(extract 1 0(Store.acc (38596%num) store))]) in E38591.
 have N38592:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38592%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 39 right;left;reflexivity).
 have [_ E38592]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38592%num) _ N38592 Logic.eq_refl.
 change (Store.acc (38592%num) store=[::true]) in E38592.
 have N38587:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38587%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 46 right;left;reflexivity).
 have [_ E38587]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38587%num) _ N38587 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E38587.
 cbn [LoFirrtl.type_of_fexpr] in E38587.
 rewrite T38591 in E38587.
 rewrite T38590 in E38587.
 rewrite E38592 in E38587.
 rewrite E38591 in E38587.
 change (Store.acc (38587%num) store=[::is_zero(extract 1 0(Store.acc (38596%num) store))]) in E38587.
 have N38589:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38589%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 36 right;left;reflexivity).
 have [_ E38589]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38589%num) _ N38589 Logic.eq_refl.
 change (Store.acc (38589%num) store=[::false]) in E38589.
 have N31784:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (31784%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 47 right;left;reflexivity).
 have [_ E31784]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (31784%num) _ N31784 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E31784.
 cbn [LoFirrtl.type_of_fexpr] in E31784.
 rewrite T38588 in E31784.
 rewrite T38587 in E31784.
 rewrite E38589 in E31784.
 rewrite E38587 in E31784.
 change (Store.acc (31784%num) store=[::is_zero(extract 1 0(Store.acc (38596%num) store))]) in E31784.
 exact E31784.
Qed.
Lemma exact_31123 : Store.acc (31123%num) store=[::is_zero(extract 0 0(Store.acc (38964%num) store))].
Proof.
 have N38963:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38963%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 31 right;left;reflexivity).
 have [_ E38963]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38963%num) _ N38963 Logic.eq_refl.
 change (Store.acc (38963%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 0 0 (Store.acc (38964%num) store))) in E38963.
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_extract 0 0 _)) in E38963.
 have N38961:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38961%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 32 right;left;reflexivity).
 have [_ E38961]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38961%num) _ N38961 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E38961.
 cbn [LoFirrtl.type_of_fexpr] in E38961. rewrite T38963 in E38961.
 change (Store.acc (38961%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (Store.acc (38963%num) store) [::false])) in E38961.
 rewrite E38963 in E38961.
 rewrite (eq_zero_1 _ (size_extract 0 0 _)) in E38961.
 change (Store.acc (38961%num) store=[::is_zero(extract 0 0(Store.acc (38964%num) store))]) in E38961.
 have N38962:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38962%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 30 right;left;reflexivity).
 have [_ E38962]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38962%num) _ N38962 Logic.eq_refl.
 change (Store.acc (38962%num) store=[::true]) in E38962.
 have N38958:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38958%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 33 right;left;reflexivity).
 have [_ E38958]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38958%num) _ N38958 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E38958.
 cbn [LoFirrtl.type_of_fexpr] in E38958.
 rewrite T38961 in E38958.
 rewrite E38962 in E38958.
 rewrite E38961 in E38958.
 change (Store.acc (38958%num) store=[::is_zero(extract 0 0(Store.acc (38964%num) store))]) in E38958.
 have N38960:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38960%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 27 right;left;reflexivity).
 have [_ E38960]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38960%num) _ N38960 Logic.eq_refl.
 change (Store.acc (38960%num) store=[::false]) in E38960.
 have N38955:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38955%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 34 right;left;reflexivity).
 have [_ E38955]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38955%num) _ N38955 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E38955.
 cbn [LoFirrtl.type_of_fexpr] in E38955.
 rewrite T38959 in E38955.
 rewrite T38958 in E38955.
 rewrite E38960 in E38955.
 rewrite E38958 in E38955.
 change (Store.acc (38955%num) store=[::is_zero(extract 0 0(Store.acc (38964%num) store))]) in E38955.
 have N38957:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (38957%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 24 right;left;reflexivity).
 have [_ E38957]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (38957%num) _ N38957 Logic.eq_refl.
 change (Store.acc (38957%num) store=[::false]) in E38957.
 have N31123:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (31123%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 35 right;left;reflexivity).
 have [_ E31123]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (31123%num) _ N31123 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E31123.
 cbn [LoFirrtl.type_of_fexpr] in E31123.
 rewrite T38956 in E31123.
 rewrite T38955 in E31123.
 rewrite E38957 in E31123.
 rewrite E38955 in E31123.
 change (Store.acc (31123%num) store=[::is_zero(extract 0 0(Store.acc (38964%num) store))]) in E31123.
 exact E31123.
Qed.
Lemma exact_28806 : Store.acc (28806%num) store=[::is_zero(extract 1 0(Store.acc (39155%num) store))].
Proof.
 have N39156:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (39156%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 16 right;left;reflexivity).
 have [_ E39156]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (39156%num) _ N39156 Logic.eq_refl.
 change (Store.acc (39156%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 2) (extract 1 0 (Store.acc (39155%num) store))) in E39156.
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_extract 1 0 _)) in E39156.
 have N39150:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (39150%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 17 right;left;reflexivity).
 have [_ E39150]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (39150%num) _ N39150 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E39150.
 cbn [LoFirrtl.type_of_fexpr] in E39150. rewrite T39156 in E39150.
 change (Store.acc (39150%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (Store.acc (39156%num) store) [::false])) in E39150.
 rewrite E39156 in E39150.
 rewrite (eq_zero_2 _ (size_extract 1 0 _)) in E39150.
 change (Store.acc (39150%num) store=[::is_zero(extract 1 0(Store.acc (39155%num) store))]) in E39150.
 have N39151:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (39151%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 15 right;left;reflexivity).
 have [_ E39151]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (39151%num) _ N39151 Logic.eq_refl.
 change (Store.acc (39151%num) store=[::true]) in E39151.
 have N39146:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (39146%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 22 right;left;reflexivity).
 have [_ E39146]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (39146%num) _ N39146 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E39146.
 cbn [LoFirrtl.type_of_fexpr] in E39146.
 rewrite T39150 in E39146.
 rewrite T39149 in E39146.
 rewrite E39151 in E39146.
 rewrite E39150 in E39146.
 change (Store.acc (39146%num) store=[::is_zero(extract 1 0(Store.acc (39155%num) store))]) in E39146.
 have N39148:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (39148%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 12 right;left;reflexivity).
 have [_ E39148]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (39148%num) _ N39148 Logic.eq_refl.
 change (Store.acc (39148%num) store=[::false]) in E39148.
 have N28806:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (28806%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 23 right;left;reflexivity).
 have [_ E28806]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (28806%num) _ N28806 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E28806.
 cbn [LoFirrtl.type_of_fexpr] in E28806.
 rewrite T39147 in E28806.
 rewrite T39146 in E28806.
 rewrite E39148 in E28806.
 rewrite E39146 in E28806.
 change (Store.acc (28806%num) store=[::is_zero(extract 1 0(Store.acc (39155%num) store))]) in E28806.
 exact E28806.
Qed.
Lemma exact_28449 : Store.acc (28449%num) store=[::is_zero(extract 2 0(Store.acc (39346%num) store))].
Proof.
 have N39348:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (39348%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 1 right;left;reflexivity).
 have [_ E39348]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (39348%num) _ N39348 Logic.eq_refl.
 change (Store.acc (39348%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 3) (extract 2 0 (Store.acc (39346%num) store))) in E39348.
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_extract 2 0 _)) in E39348.
 have N39338:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (39338%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 2 right;left;reflexivity).
 have [_ E39338]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (39338%num) _ N39338 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E39338.
 cbn [LoFirrtl.type_of_fexpr] in E39338. rewrite T39348 in E39338.
 change (Store.acc (39338%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (Store.acc (39348%num) store) [::false])) in E39338.
 rewrite E39348 in E39338.
 rewrite (eq_zero_3 _ (size_extract 2 0 _)) in E39338.
 change (Store.acc (39338%num) store=[::is_zero(extract 2 0(Store.acc (39346%num) store))]) in E39338.
 have N39339:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (39339%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 0 right;left;reflexivity).
 have [_ E39339]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (39339%num) _ N39339 Logic.eq_refl.
 change (Store.acc (39339%num) store=[::true]) in E39339.
 have N28449:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (28449%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 11 right;left;reflexivity).
 have [_ E28449]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (28449%num) _ N28449 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E28449.
 cbn [LoFirrtl.type_of_fexpr] in E28449.
 rewrite T39338 in E28449.
 rewrite T39337 in E28449.
 rewrite E39339 in E28449.
 rewrite E39338 in E28449.
 change (Store.acc (28449%num) store=[::is_zero(extract 2 0(Store.acc (39346%num) store))]) in E28449.
 exact E28449.
Qed.
Lemma exact_30587 : Store.acc (30587%num) store=[::is_zero(extract 0 0(Store.acc (36890%num) store))].
Proof.
 have N36889:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (36889%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 103 right;left;reflexivity).
 have [_ E36889]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (36889%num) _ N36889 Logic.eq_refl.
 change (Store.acc (36889%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 0 0 (Store.acc (36890%num) store))) in E36889.
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_extract 0 0 _)) in E36889.
 have N36887:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (36887%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 104 right;left;reflexivity).
 have [_ E36887]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (36887%num) _ N36887 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E36887.
 cbn [LoFirrtl.type_of_fexpr] in E36887. rewrite T36889 in E36887.
 change (Store.acc (36887%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (Store.acc (36889%num) store) [::false])) in E36887.
 rewrite E36889 in E36887.
 rewrite (eq_zero_1 _ (size_extract 0 0 _)) in E36887.
 change (Store.acc (36887%num) store=[::is_zero(extract 0 0(Store.acc (36890%num) store))]) in E36887.
 have N36888:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (36888%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 102 right;left;reflexivity).
 have [_ E36888]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (36888%num) _ N36888 Logic.eq_refl.
 change (Store.acc (36888%num) store=[::true]) in E36888.
 have N36884:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (36884%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 105 right;left;reflexivity).
 have [_ E36884]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (36884%num) _ N36884 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E36884.
 cbn [LoFirrtl.type_of_fexpr] in E36884.
 rewrite T36887 in E36884.
 rewrite E36888 in E36884.
 rewrite E36887 in E36884.
 change (Store.acc (36884%num) store=[::is_zero(extract 0 0(Store.acc (36890%num) store))]) in E36884.
 have N36886:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (36886%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 99 right;left;reflexivity).
 have [_ E36886]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (36886%num) _ N36886 Logic.eq_refl.
 change (Store.acc (36886%num) store=[::false]) in E36886.
 have N36881:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (36881%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 106 right;left;reflexivity).
 have [_ E36881]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (36881%num) _ N36881 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E36881.
 cbn [LoFirrtl.type_of_fexpr] in E36881.
 rewrite T36885 in E36881.
 rewrite T36884 in E36881.
 rewrite E36886 in E36881.
 rewrite E36884 in E36881.
 change (Store.acc (36881%num) store=[::is_zero(extract 0 0(Store.acc (36890%num) store))]) in E36881.
 have N36883:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (36883%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 96 right;left;reflexivity).
 have [_ E36883]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (36883%num) _ N36883 Logic.eq_refl.
 change (Store.acc (36883%num) store=[::false]) in E36883.
 have N30587:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (30587%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 107 right;left;reflexivity).
 have [_ E30587]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (30587%num) _ N30587 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E30587.
 cbn [LoFirrtl.type_of_fexpr] in E30587.
 rewrite T36882 in E30587.
 rewrite T36881 in E30587.
 rewrite E36883 in E30587.
 rewrite E36881 in E30587.
 change (Store.acc (30587%num) store=[::is_zero(extract 0 0(Store.acc (36890%num) store))]) in E30587.
 exact E30587.
Qed.
Lemma exact_30338 : Store.acc (30338%num) store=[::is_zero(extract 1 0(Store.acc (37081%num) store))].
Proof.
 have N37082:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (37082%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 88 right;left;reflexivity).
 have [_ E37082]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (37082%num) _ N37082 Logic.eq_refl.
 change (Store.acc (37082%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 2) (extract 1 0 (Store.acc (37081%num) store))) in E37082.
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_extract 1 0 _)) in E37082.
 have N37076:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (37076%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 89 right;left;reflexivity).
 have [_ E37076]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (37076%num) _ N37076 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E37076.
 cbn [LoFirrtl.type_of_fexpr] in E37076. rewrite T37082 in E37076.
 change (Store.acc (37076%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (Store.acc (37082%num) store) [::false])) in E37076.
 rewrite E37082 in E37076.
 rewrite (eq_zero_2 _ (size_extract 1 0 _)) in E37076.
 change (Store.acc (37076%num) store=[::is_zero(extract 1 0(Store.acc (37081%num) store))]) in E37076.
 have N37077:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (37077%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 87 right;left;reflexivity).
 have [_ E37077]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (37077%num) _ N37077 Logic.eq_refl.
 change (Store.acc (37077%num) store=[::true]) in E37077.
 have N37072:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (37072%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 94 right;left;reflexivity).
 have [_ E37072]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (37072%num) _ N37072 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E37072.
 cbn [LoFirrtl.type_of_fexpr] in E37072.
 rewrite T37076 in E37072.
 rewrite T37075 in E37072.
 rewrite E37077 in E37072.
 rewrite E37076 in E37072.
 change (Store.acc (37072%num) store=[::is_zero(extract 1 0(Store.acc (37081%num) store))]) in E37072.
 have N37074:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (37074%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 84 right;left;reflexivity).
 have [_ E37074]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (37074%num) _ N37074 Logic.eq_refl.
 change (Store.acc (37074%num) store=[::false]) in E37074.
 have N30338:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (30338%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 95 right;left;reflexivity).
 have [_ E30338]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (30338%num) _ N30338 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E30338.
 cbn [LoFirrtl.type_of_fexpr] in E30338.
 rewrite T37073 in E30338.
 rewrite T37072 in E30338.
 rewrite E37074 in E30338.
 rewrite E37072 in E30338.
 change (Store.acc (30338%num) store=[::is_zero(extract 1 0(Store.acc (37081%num) store))]) in E30338.
 exact E30338.
Qed.
Lemma exact_28138 : Store.acc (28138%num) store=[::is_zero(extract 2 0(Store.acc (37272%num) store))].
Proof.
 have N37274:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (37274%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 73 right;left;reflexivity).
 have [_ E37274]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (37274%num) _ N37274 Logic.eq_refl.
 change (Store.acc (37274%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 3) (extract 2 0 (Store.acc (37272%num) store))) in E37274.
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_extract 2 0 _)) in E37274.
 have N37264:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (37264%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 74 right;left;reflexivity).
 have [_ E37264]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (37264%num) _ N37264 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E37264.
 cbn [LoFirrtl.type_of_fexpr] in E37264. rewrite T37274 in E37264.
 change (Store.acc (37264%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (LoFirrtl.binop_bcmp Beq (Store.acc (37274%num) store) [::false])) in E37264.
 rewrite E37274 in E37264.
 rewrite (eq_zero_3 _ (size_extract 2 0 _)) in E37264.
 change (Store.acc (37264%num) store=[::is_zero(extract 2 0(Store.acc (37272%num) store))]) in E37264.
 have N37265:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (37265%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 72 right;left;reflexivity).
 have [_ E37265]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (37265%num) _ N37265 Logic.eq_refl.
 change (Store.acc (37265%num) store=[::true]) in E37265.
 have N28138:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (28138%num) _ ltac:(apply NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.pending;unfold NutProof.ReferenceMemoryForwardValidAlignmentNodes.ReferenceMemoryForwardValidAlignmentNodes.statements;do 83 right;left;reflexivity).
 have [_ E28138]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (28138%num) _ N28138 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E28138.
 cbn [LoFirrtl.type_of_fexpr] in E28138.
 rewrite T37264 in E28138.
 rewrite T37263 in E28138.
 rewrite E37265 in E28138.
 rewrite E37264 in E28138.
 change (Store.acc (28138%num) store=[::is_zero(extract 2 0(Store.acc (37272%num) store))]) in E28138.
 exact E28138.
Qed.
Lemma aligned_from_flag_32143:
 is_zero(Store.acc (32143%num) store)=false ->
 extract 0 0(Store.acc (38405%num) store)=zeros 1.
Proof.
 move=>Active. rewrite exact_32143 in Active.
 have Clear:is_zero(extract 0 0(Store.acc (38405%num) store))=true.
 { case Zero:(is_zero(extract 0 0(Store.acc (38405%num) store)))in Active|-*;first reflexivity. discriminate Active. }
 have Same:=is_zero_zeros Clear. rewrite size_extract in Same. exact Same.
Qed.
Lemma aligned_from_flag_31784:
 is_zero(Store.acc (31784%num) store)=false ->
 extract 1 0(Store.acc (38596%num) store)=zeros 2.
Proof.
 move=>Active. rewrite exact_31784 in Active.
 have Clear:is_zero(extract 1 0(Store.acc (38596%num) store))=true.
 { case Zero:(is_zero(extract 1 0(Store.acc (38596%num) store)))in Active|-*;first reflexivity. discriminate Active. }
 have Same:=is_zero_zeros Clear. rewrite size_extract in Same. exact Same.
Qed.
Lemma aligned_from_flag_31123:
 is_zero(Store.acc (31123%num) store)=false ->
 extract 0 0(Store.acc (38964%num) store)=zeros 1.
Proof.
 move=>Active. rewrite exact_31123 in Active.
 have Clear:is_zero(extract 0 0(Store.acc (38964%num) store))=true.
 { case Zero:(is_zero(extract 0 0(Store.acc (38964%num) store)))in Active|-*;first reflexivity. discriminate Active. }
 have Same:=is_zero_zeros Clear. rewrite size_extract in Same. exact Same.
Qed.
Lemma aligned_from_flag_28806:
 is_zero(Store.acc (28806%num) store)=false ->
 extract 1 0(Store.acc (39155%num) store)=zeros 2.
Proof.
 move=>Active. rewrite exact_28806 in Active.
 have Clear:is_zero(extract 1 0(Store.acc (39155%num) store))=true.
 { case Zero:(is_zero(extract 1 0(Store.acc (39155%num) store)))in Active|-*;first reflexivity. discriminate Active. }
 have Same:=is_zero_zeros Clear. rewrite size_extract in Same. exact Same.
Qed.
Lemma aligned_from_flag_28449:
 is_zero(Store.acc (28449%num) store)=false ->
 extract 2 0(Store.acc (39346%num) store)=zeros 3.
Proof.
 move=>Active. rewrite exact_28449 in Active.
 have Clear:is_zero(extract 2 0(Store.acc (39346%num) store))=true.
 { case Zero:(is_zero(extract 2 0(Store.acc (39346%num) store)))in Active|-*;first reflexivity. discriminate Active. }
 have Same:=is_zero_zeros Clear. rewrite size_extract in Same. exact Same.
Qed.
Lemma aligned_from_flag_30587:
 is_zero(Store.acc (30587%num) store)=false ->
 extract 0 0(Store.acc (36890%num) store)=zeros 1.
Proof.
 move=>Active. rewrite exact_30587 in Active.
 have Clear:is_zero(extract 0 0(Store.acc (36890%num) store))=true.
 { case Zero:(is_zero(extract 0 0(Store.acc (36890%num) store)))in Active|-*;first reflexivity. discriminate Active. }
 have Same:=is_zero_zeros Clear. rewrite size_extract in Same. exact Same.
Qed.
Lemma aligned_from_flag_30338:
 is_zero(Store.acc (30338%num) store)=false ->
 extract 1 0(Store.acc (37081%num) store)=zeros 2.
Proof.
 move=>Active. rewrite exact_30338 in Active.
 have Clear:is_zero(extract 1 0(Store.acc (37081%num) store))=true.
 { case Zero:(is_zero(extract 1 0(Store.acc (37081%num) store)))in Active|-*;first reflexivity. discriminate Active. }
 have Same:=is_zero_zeros Clear. rewrite size_extract in Same. exact Same.
Qed.
Lemma aligned_from_flag_28138:
 is_zero(Store.acc (28138%num) store)=false ->
 extract 2 0(Store.acc (37272%num) store)=zeros 3.
Proof.
 move=>Active. rewrite exact_28138 in Active.
 have Clear:is_zero(extract 2 0(Store.acc (37272%num) store))=true.
 { case Zero:(is_zero(extract 2 0(Store.acc (37272%num) store)))in Active|-*;first reflexivity. discriminate Active. }
 have Same:=is_zero_zeros Clear. rewrite size_extract in Same. exact Same.
Qed.
End Edge.
End ReferenceMemoryAlignmentExact.
Print Assumptions ReferenceMemoryAlignmentExact.exact_32143.
Print Assumptions ReferenceMemoryAlignmentExact.exact_31784.
Print Assumptions ReferenceMemoryAlignmentExact.exact_31123.
Print Assumptions ReferenceMemoryAlignmentExact.exact_28806.
Print Assumptions ReferenceMemoryAlignmentExact.exact_28449.
Print Assumptions ReferenceMemoryAlignmentExact.exact_30587.
Print Assumptions ReferenceMemoryAlignmentExact.exact_30338.
Print Assumptions ReferenceMemoryAlignmentExact.exact_28138.
