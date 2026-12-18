From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import CSRPortData PCPortTypes RFPortJointImmWidths RFPortJointImmValue.
From NutFixed Require Import CSRPortOffsetTypes RFPortJointFormatRef.
From NutFixed Require Import CSRPortOffsetLow CSRPortOffsetDecode FixedCSRForeignBindings RFPortJointImmRoutes ForwardNodes CSRPortData.
Module CSRPortOffsetSelect.
Import CheckerRows.CheckerRows CSRPortOffsetDecode.CSRPortOffsetDecode FixedCSRForeignBindings.FixedCSRForeignBindings.
Module I:=RFJointImmediate.
Definition arms:seq VarOrder.T:=[::74884%num;74886%num;74888%num;74890%num;74954%num;74956%num;74958%num;74960%num;74962%num;74964%num;74968%num].
Lemma member (a:VarOrder.T) (xs:seq VarOrder.T) : a \in xs -> List.In a xs.
Proof.
 elim:xs=>[|x xs IH];first by rewrite in_nil.
 rewrite in_cons. move/orP=>[/eqP Eq|Inc];[left;by symmetry|right;exact (IH Inc)].
Qed.
Definition first64:=take 64 I.wide.
Definition last1:=drop 64 I.wide.
Lemma all_rows:I.wide=first64++last1.
Proof. by rewrite /first64 /last1 cat_take_drop. Qed.
Lemma same:map I.test first64=map gate extras.
Proof. reflexivity. Qed.
Lemma present:all (fun c=>c \in map I.test first64) keys.
Proof. vm_compute;reflexivity. Qed.
Lemma catalog:all (fun a=> (I.test a \in keys) ==> ((I.width a==64) && (I.payload a \in arms))) first64.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp keys I.wide first64 last1 extras arms.
Lemma witness s c a : List.In c (map I.test a) -> CSRRead.enabled s c=true ->
 exists r,List.In r a /\ CSRRead.enabled s (I.test r)=true /\ I.selected s (a++last1)=Some (I.width r,I.payload r).
Proof.
 elim:a=>[|x xs IH];first by [].
 cbn [I.selected map List.In cat]. move=> Mem H. case Eq:(CSRRead.enabled s (I.test x)).
 - exists x. split;first by left. exact (conj Eq Logic.eq_refl).
 case:Mem=>[E|R];first by rewrite E H in Eq.
 have [r [In [L X]]]:=IH R H. exists r. split;first by right. exact (conj L X).
Qed.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem actual c: c \in keys -> CSRPortData.CSRPortData.active s 11610%num=true ->
 CSRPortData.CSRPortData.active s c=true -> lsb (Store.acc 52564%num s)=false.
Proof.
 move=> Key Run Active.
 have In:=member _ _ (N.all_list_member _ _ _ _ present (member _ _ Key)).
 have [r [R [On Value]]]:=witness s c _ In Active.
 have X:List.In (I.test r) (map I.test first64):=List.in_map I.test _ _ R.
 rewrite same in In X.
 apply List.in_map_iff in In as [a [A U]]. apply List.in_map_iff in X as [b [B V]].
 have Equal:gate a=gate b.
 { apply (exclusive snap a b U V);[by rewrite A|by rewrite /live A|by rewrite /live B]. }
 rewrite A B in Equal.
 have /implyP Info:=N.all_list_member _ _ _ _ catalog R.
 rewrite Equal in Key. have /andP[/eqP Size OK]:=Info Key.
 apply (CSRPortOffsetLow.CSRPortOffsetLow.aligned snap).
 exists (I.payload r). split;first exact (member _ _ OK).
 split;first exact Run. by rewrite /RFJointFormatRef.source all_rows Value Size.
Qed.
End Snap.
Print Assumptions actual.
End CSRPortOffsetSelect.
