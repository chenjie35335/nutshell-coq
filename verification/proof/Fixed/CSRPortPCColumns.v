From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoVerification LoFormalExpr LoFormalCircuit LoFormalVerification LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone DecoderMaskSemantics.
From NutFixed Require Import FixedNutCoreModel.
From NutFixed Require Import FixedCSRCommon.
Import FixedCSRCommon.FixedCSRCommon ParameterizedRFTransitionCone.ParameterizedRFTransitionCone DecoderMaskSemantics.DecoderMaskSemantics.
From NutFixed Require Import CheckerSnapshot.
From NutFixed Require Import RFPortLoadReference.
From NutProof Require DecoderMaskProjection.
From NutFixed Require Import RFPortJointSignature RFPortJointSignatureTypes RFPortJointReadWord.
From NutFixed Require Import ForwardNodes.
Module CSRPortPCColumns.
Import RFJointSignature.
Definition columns:=[::
Row 74842%num 19546%num 19546%num 75647%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;true;true;false;false;false;false;false;false;false;false;true];
Row 74844%num 19553%num 19553%num 75646%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;true;true;true;false;false;false;false;false;true;true;true];
Row 74846%num 21887%num 21887%num 75645%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;true;true;true;false;false;false;false;false;false;true;true];
Row 74848%num 24051%num 24051%num 75644%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;true;true;true;false;false;false;false;false;true;false;true];
Row 74850%num 26247%num 26247%num 75643%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;true;true;true;false;false;false;false;false;true;true];
Row 74852%num 28418%num 28418%num 75642%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;true;true;true;false;false;false;false;false;false;true];
Row 74854%num 30588%num 30588%num 75641%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;true;true;true;false;false;false;false;false;true];
Row 74856%num 45101%num 45101%num 75640%num Direct [::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;false;false;false;false;false;false;false;false;false;false;true;true;true;true;true;true;true] [::true;true;false;false;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;true];
Row 74858%num 45108%num 45108%num 75639%num Direct [::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true] [::true;true;false;false;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;true;false;false;false;false;false;true];
Row 74860%num 45115%num 45115%num 75638%num Direct [::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true] [::true;true;false;false;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;true;true];
Row 74862%num 45344%num 45344%num 75637%num Direct [::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true] [::true;true;false;false;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;false;false;false;false;false;false;true];
Row 74864%num 52447%num 75506%num 75508%num (Other 75505%num) [::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true] [::true;false;false;false;false;false;false;false;false;false;false;false;false;true];
Row 74866%num 52573%num 52573%num 75724%num Direct [::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true] [::false;false;false;false;false;false;false;false;false;false;false;false;false;true;true;true];
Row 74868%num 52876%num 52876%num 75727%num Direct [::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true] [::false;false;false;false;false;false;false;false;false;false;false;false;false;true;true];
Row 74870%num 53286%num 53286%num 75470%num Direct [::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true] [::false;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true];
Row 74872%num 53552%num 75455%num 75457%num (Other 75454%num) [::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true] [::false;true;false;false;false;false;false;false;false;false;false;false;false;true;true];
Row 74874%num 54947%num 54947%num 75719%num Direct [::true;true;false;false;false;false;false;false;false;false;true;true;false;true;true;true] [::true;false;false;false;false;false;false;false;false;false;false;true;false;false;false;true];
Row 74876%num 55099%num 75717%num 75718%num (Boolean true) [::true;true;false;false;false;false;false;false;false;false;true;true;false;true;true;true] [::true;false;false;false;false;false;false;false;false;false;true;false;false;false;false;true];
Row 74878%num 55254%num 75715%num 75716%num (Boolean true) [::true;true;false;false;false;false;false;false;false;false;true;true;false;true;true;true] [::true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true];
Row 74880%num 55407%num 75406%num 75407%num (Boolean true) [::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true] [::false;true];
Row 74882%num 55992%num 55992%num 75395%num Direct [::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true] [::true;false;false;false;false;false;false;false;false;false;false;false;false;false;true];
Row 74884%num 56106%num 56106%num 75714%num Direct [::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true] [::true;false;false;false;false;false;false;false;false;false;false;false;false;true;true;true];
Row 74886%num 56163%num 56163%num 75713%num Direct [::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true] [::true;false;false;false;false;false;false;false;false;false;false;false;false;false;true;true];
Row 74888%num 56254%num 75341%num 75342%num (Boolean false) [::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true] [::true;false;false;false;false;false;false;false;false;false;false;false;false;true];
Row 74890%num 56275%num 56275%num 75315%num Direct [::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true] [::true;false;false;false;false;false;false;false;false;false;false;false;false;true;false;true];
Row 74892%num 56287%num 56287%num 75712%num Direct [::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true] [::false;false;false;false;false;false;false;false;false;false;false;false;false;false;true;true];
Row 74894%num 56615%num 56615%num 75711%num Direct [::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true] [::false;false;false;false;false;false;false;false;false;false;false;false;false;false;true];
Row 74896%num 57044%num 57044%num 75269%num Direct [::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true] [::false;true;false;false;false;false;false;false;false;false;false;false;false;false;true;true];
Row 74898%num 57309%num 75254%num 75256%num (Other 75253%num) [::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true] [::false;true;false;false;false;false;false;false;false;false;false;false;false;false;true];
Row 74900%num 58338%num 58338%num 75636%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;false;false;true;true;true;true;true;true;true] [::true;true;false;true;true;false;false;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true];
Row 74902%num 58458%num 58458%num 75635%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;false;false;true;true;true;true;true;true;true] [::true;true;false;true;true;false;false;false;false;false;false;false;true;false;true];
Row 74904%num 58577%num 58577%num 75634%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;false;false;true;true;true;true;true;true;true] [::true;true;false;true;true;false;false;false;false;false;false;false;true];
Row 74906%num 58696%num 58696%num 75633%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;true;true];
Row 74908%num 58815%num 58815%num 75228%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;false;true;false;false;false;false;false;false;true;true];
Row 74910%num 59078%num 59078%num 75632%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;false;false;false;false;false;false;false;false;true;true];
Row 74912%num 59479%num 59479%num 75631%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;false;false;false;false;false;false;false;false;false;true;true];
Row 74914%num 59878%num 59878%num 75630%num Direct [::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true] [::true;true;false;false;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;false;true];
Row 74916%num 59887%num 59887%num 75629%num Direct [::true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true;true] [::true;true;false;false;true;true;true];
Row 74918%num 59901%num 59901%num 75628%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;true;true];
Row 74920%num 61088%num 61088%num 75627%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true;true;true;true] [::true;true;false;false;true;false;false;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;true];
Row 74922%num 61203%num 61203%num 75626%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true;true;true;true] [::true;true;false;false;true;false;false;false;false;false;false;false;true;false;true];
Row 74924%num 61316%num 61316%num 75625%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;false;false;false;true;true;true;true;true;true] [::true;true;false;false;true;false;false;false;false;false;false;false;true];
Row 74926%num 61429%num 61429%num 75624%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;true;false;false;false;false;false;false;false;true;true;true];
Row 74928%num 61541%num 61541%num 75623%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;true;false;false;false;false;false;false;false;false;true;true];
Row 74930%num 61653%num 61653%num 75622%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;true;false;false;false;false;false;false;false;false;false;true];
Row 74932%num 61765%num 61765%num 75621%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;true;false;false;false;false;false;false;false;true;true];
Row 74934%num 61878%num 61878%num 75620%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;true;false;false;false;false;false;false;false;false;true];
Row 74936%num 61993%num 61993%num 75619%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;true];
Row 74938%num 62106%num 62106%num 75227%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;false;true;false;false;false;false;false;false;false;true];
Row 74940%num 62369%num 62369%num 75226%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;false;true;false;false;false;false;false;false;true];
Row 74942%num 62631%num 62631%num 75225%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;false;true];
Row 74944%num 62891%num 62891%num 75618%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;false;false;false;false;false;false;false;false;true;false;true];
Row 74946%num 63291%num 63291%num 75617%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;false;false;false;false;false;false;false;false;false;false;true];
Row 74948%num 63691%num 63691%num 75616%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;false;false;false;false;false;false;false;false;false;true];
Row 74950%num 64094%num 64094%num 75615%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;false;false;false;false;false;false;false;false;true];
Row 74952%num 64497%num 64497%num 75614%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true];
Row 74954%num 64884%num 64884%num 75131%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;false;true;true;false;false;false;false;false;true;true;true];
Row 74956%num 64910%num 64910%num 75130%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;false;true;true;false;false;false;false;false;false;true;true];
Row 74958%num 64936%num 64936%num 75129%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;false;true;true;false;false;false;false;false;true;false;true];
Row 74960%num 64962%num 64962%num 75128%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;false;true;true;false;false;false;false;false;false;false;true];
Row 74962%num 64988%num 64988%num 75127%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;false;true;true;false;false;false;false;false;true];
Row 74964%num 65014%num 65014%num 75126%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;false;false;false;true;true];
Row 74966%num 65038%num 65038%num 75613%num Direct [::true;true;true;true;true;true;true;false;false;false;false;false;true;true;true] [::true;true;true;false;false;true;true];
Row 74968%num 65191%num 65191%num 75112%num Direct [::true;true;true;true;true;true;true] [::true;true;true;true;false;true;true];
Row 74970%num 65339%num 65339%num 74987%num Direct [::true;true;true;true;true;true;true] [::true;true;true;false;true]].
Lemma checks:all valid columns.
Proof. vm_compute;reflexivity. Qed.
Lemma certificates:all (fun k=>all (ForwardNodes.ForwardNodes.check_node ForwardNodes.ForwardNodes.dictionary) (gates k)) columns.
Proof. vm_compute;reflexivity. Qed.
Lemma member k:List.In k columns ->forall st,List.In st (gates k) ->List.In st lo_module_0_stmts.
Proof.
 move=> K st M. exact (ForwardNodes.ForwardNodes.find_member _ (N.all_list_member _ _ _ _ (N.all_list_member _ _ _ _ certificates K) M)).
Qed.
Local Notation nodes:=CheckerSnapshot.CheckerSnapshot.nodes.
Definition padded (bs:bits):=zext (32-size bs) bs.
Definition pattern k word:=(padded (literal k)==low 32 (andB word (padded (pattern_bits k)))).
Lemma parts k : List.In k columns ->
 (size (pattern_bits k)<=32 /\ size (literal k)<=32) /\
 is_true (match extra k with Direct=>gate k==cmp k|Boolean _=>true|Other flag=>flag \in flags end).
Proof.
 move=> K. have /and3P [A B C]:=N.all_list_member _ _ _ _ checks K.
 exact (conj (conj A B) C).
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Section Actual.
Context {choices phase states state te} (snap:CheckerSnapshot.CheckerSnapshot.snapshot choices phase states state te).
Local Notation s:=(C.current_values state).
Lemma compare k (K:List.In k columns) : Store.acc (cmp k) s=[::pattern k (Store.acc 19145%num s)].
Proof.
 have Em:=nodes snap _ _ (member k K (node (mask k) (@Eprim_binop VarOrder.T Band (ref 19145%num) (lit (pattern_bits k)))) ltac:(by left)).
 have Ec:=nodes snap _ _ (member k K (node (cmp k) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit (literal k)) (ref (mask k)))) ltac:(right;by left)).
 have [T V]:=band_literal_node _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 (parts k K))) Logic.eq_refl (RFJointReadWord.typed snap) Em.
 have Size:size (Store.acc (mask k) s) = 32 by rewrite V fit_uint_low size_low.
 have Eq:=equal_literal_node _ _ _ _ _ _ _ _ _ _ (proj2 (proj1 (parts k K))) Logic.eq_refl Size T Ec.
 by rewrite Eq V fit_uint_low.
Qed.
Lemma from_gate k (K:List.In k columns) :
 is_zero (Store.acc (gate k) s)=false -> pattern k (Store.acc 19145%num s).
Proof.
 move=> On. have Eq:=compare k K.
 case Match:(pattern k (Store.acc 19145%num s)) in Eq |- *;first reflexivity.
 have Link:=proj2 (parts k K).
 have N3:=nodes snap _ _ (member k K (node (cmp k) (@Eprim_binop VarOrder.T (Bcomp Beq) (lit (literal k)) (ref (mask k)))) ltac:(right;by left)).
 have T3:TE.vtyp (cmp k) te=Fuint 1:=proj1 N3.
 case E:(extra k)=>[|b|flag] in Link.
 - by rewrite (eqP Link) Eq in On.
 - have N2:=nodes snap _ _ (member k K (node (gate k) (@Eprim_binop VarOrder.T Band (ref (cmp k)) (lit [::b])))
     ltac:(rewrite /gates E;right;right;by left)).
   have [_ V]:=node_legacy _ _ _ _ _ _ _ N2 Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary in V.
   cbn [L.type_of_fexpr ref lit] in V. rewrite T3 in V.
   change (Store.acc (gate k) s=C.fit (Fuint 1) (andB (zext 0 (Store.acc (cmp k) s)) (zext 0 [::b]))) in V.
   rewrite V Eq in On. by destruct b.
 - have N2:=nodes snap _ _ (member k K (node (gate k) (@Eprim_binop VarOrder.T Band (ref (cmp k)) (ref flag)))
     ltac:(rewrite /gates E;right;right;by left)).
   have T1:=RFJointSignatureTypes.typed snap flag (N.mem_to_list_in _ _ Link).
   have [_ V]:=node_legacy _ _ _ _ _ _ _ N2 Logic.eq_refl.
   rewrite LoExpressionFacts.value_binary in V.
   cbn [L.type_of_fexpr ref] in V. rewrite T3 T1 in V.
   change (Store.acc (gate k) s=C.fit (Fuint 1) (andB (zext 0 (Store.acc (cmp k) s)) (zext 0 (Store.acc flag s)))) in V.
   rewrite V Eq !zext0 fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB in On.
   have Sz:=size_low 1 (Store.acc flag s).
   move:On Sz. by case:(low 1 (Store.acc flag s))=>[|[] [|x xs]].
Qed.
End Actual.
Print Assumptions from_gate.
End CSRPortPCColumns.
