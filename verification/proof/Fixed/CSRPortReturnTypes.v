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
From NutFixed Require Import CheckerSnapshot FixedCSRTypePath.
Module CSRPortReturnTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::(76038%num);(76037%num);(75992%num);(76041%num)].
Definition positions : seq nat := [::19773;20381;20382;20383;20384;20385;20857;20376;20377;20378;20379;20380;20859;20371;20372;20373;20374;20375;20861].
Definition ss : seq C.stmt := [::lo_module_0_stmt_19773;lo_module_0_stmt_20381;lo_module_0_stmt_20382;lo_module_0_stmt_20383;lo_module_0_stmt_20384;lo_module_0_stmt_20385;lo_module_0_stmt_20857;lo_module_0_stmt_20376;lo_module_0_stmt_20377;lo_module_0_stmt_20378;lo_module_0_stmt_20379;lo_module_0_stmt_20380;lo_module_0_stmt_20859;lo_module_0_stmt_20371;lo_module_0_stmt_20372;lo_module_0_stmt_20373;lo_module_0_stmt_20374;lo_module_0_stmt_20375;lo_module_0_stmt_20861].
Definition required : seq (VarOrder.T * nat) := [::((76038%num),64);((76037%num),7);((75992%num),1);((76041%num),1);((78898%num),12);((78897%num),1);((78896%num),1);((78895%num),1);((78894%num),1);((78332%num),1);((78033%num),1);((78902%num),1);((78901%num),1);((78900%num),1);((78899%num),1);((78334%num),1);((78131%num),1);((78906%num),1);((78905%num),1);((78904%num),1);((78903%num),1);((78335%num),1);((78233%num),1)].
Lemma locations : select positions = ss.
Proof. vm_compute. reflexivity. Qed.
Lemma bounds : let n:=size lo_module_0_stmts in all (fun i=>i<n) positions.
Proof. vm_compute. reflexivity. Qed.
Lemma no_nodes : all (fun v=>S.lookup v S.table == None) leaves.
Proof. vm_compute. reflexivity. Qed.
Lemma ready : T.ready leaves ss = true.
Proof. vm_compute. reflexivity. Qed.
Lemma verified : let te := T.infer S.base ss in
 all (fun kv => TE.vtyp kv.1 te == Fuint kv.2) required = true.
Proof. vm_compute. reflexivity. Qed.
Lemma available : let ids := T.outputs leaves ss in
 all (fun kv => kv.1 \in ids) required = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp T.infer T.outputs ss leaves positions required.
Lemma member st : List.In st ss -> List.In st lo_module_0_stmts.
Proof.
 rewrite -locations. apply (selected_nth_member (@Sskip VarOrder.T) _ positions).
 move=> i H. exact (N.all_list_member _ _ _ _ bounds H).
Qed.
Lemma widths {choices phase states state te} (snap:S.snapshot choices phase states state te) i w :
 (i,w) \in required -> TE.vtyp i te = Fuint w.
Proof.
 move=> H. have M : List.In (i,w) required.
 { move: H. generalize required. elim=> [|p ps IH] //=. rewrite inE.
   move/orP=> [/eqP ->|H]; [by left|right; exact (IH H)]. }
 have Nodes v e : List.In (@Snode VarOrder.T v e) ss -> TE.vtyp v te = L.type_of_fexpr e te.
 { move=> Incl. exact (proj1 (S.nodes snap _ _ (member _ Incl))). }
 have Base : T.agrees leaves te S.base.
 { move=> v H0. exact (S.frame snap v (eqP (N.all_list_member _ _ _ _ no_nodes H0))). }
 have Ag := T.infer_sound te ss leaves S.base Nodes ready Base.
 have Av := N.all_list_member _ _ _ _ available M.
 have Verified := N.all_list_member _ _ _ _ verified M.
 rewrite (Ag i (T.available _ _ Av)). exact (eqP Verified).
Qed.
Print Assumptions widths.
Local Transparent required.
Lemma t76038 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76038%num te = Fuint 64.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76037 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76037%num te = Fuint 7.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t75992 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 75992%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t76041 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 76041%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78898 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78898%num te = Fuint 12.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78897 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78897%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78896 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78896%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78895 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78895%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78894 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78894%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78332 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78332%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78033 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78033%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78902 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78902%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78901 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78901%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78900 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78900%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78899 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78899%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78334 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78334%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78131 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78131%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78906 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78906%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78905 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78905%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78904 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78904%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78903 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78903%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78335 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78335%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
Lemma t78233 {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 TE.vtyp 78233%num te = Fuint 1.
Proof. apply (widths snap);vm_compute;reflexivity. Qed.
End CSRPortReturnTypes.
