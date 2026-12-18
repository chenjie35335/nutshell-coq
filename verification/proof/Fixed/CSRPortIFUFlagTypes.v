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
Module CSRPortIFUFlagTypes.
Module S := CheckerSnapshot.CheckerSnapshot.
Module T := FixedCSRTypePath.FixedCSRTypePath.
Definition leaves : seq VarOrder.T := [::160%num;162%num;168%num;5842%num;75992%num;76037%num;76039%num;76041%num;76042%num;76565%num;76658%num].
Definition ss : seq C.stmt := [::lo_module_0_stmt_19962;lo_module_0_stmt_19963;lo_module_0_stmt_19773;lo_module_0_stmt_19964;lo_module_0_stmt_19952;lo_module_0_stmt_19953;lo_module_0_stmt_19954;lo_module_0_stmt_19958;lo_module_0_stmt_19959;lo_module_0_stmt_19960;lo_module_0_stmt_19961;lo_module_0_stmt_19965;lo_module_0_stmt_19966;lo_module_0_stmt_19967;lo_module_0_stmt_19968;lo_module_0_stmt_19969;lo_module_0_stmt_19970;lo_module_0_stmt_19976;lo_module_0_stmt_19977;lo_module_0_stmt_19978;lo_module_0_stmt_19971;lo_module_0_stmt_19972;lo_module_0_stmt_19973;lo_module_0_stmt_19974;lo_module_0_stmt_19975;lo_module_0_stmt_19979;lo_module_0_stmt_19980;lo_module_0_stmt_19981;lo_module_0_stmt_19982;lo_module_0_stmt_19983;lo_module_0_stmt_19984;lo_module_0_stmt_19985;lo_module_0_stmt_20335;lo_module_0_stmt_20336;lo_module_0_stmt_20381;lo_module_0_stmt_20382;lo_module_0_stmt_20383;lo_module_0_stmt_20384;lo_module_0_stmt_20385;lo_module_0_stmt_20857;lo_module_0_stmt_20376;lo_module_0_stmt_20377;lo_module_0_stmt_20378;lo_module_0_stmt_20379;lo_module_0_stmt_20380;lo_module_0_stmt_20859;lo_module_0_stmt_20371;lo_module_0_stmt_20372;lo_module_0_stmt_20373;lo_module_0_stmt_20374;lo_module_0_stmt_20375;lo_module_0_stmt_20861;lo_module_0_stmt_20842;lo_module_0_stmt_20843;lo_module_0_stmt_20852;lo_module_0_stmt_20851;lo_module_0_stmt_20853;lo_module_0_stmt_96639;lo_module_0_stmt_96640;lo_module_0_stmt_96641;lo_module_0_stmt_96642;lo_module_0_stmt_96643;lo_module_0_stmt_96678;lo_module_0_stmt_96679;lo_module_0_stmt_96634;lo_module_0_stmt_96635].
Definition positions : seq nat := [::19962;19963;19773;19964;19952;19953;19954;19958;19959;19960;19961;19965;19966;19967;19968;19969;19970;19976;19977;19978;19971;19972;19973;19974;19975;19979;19980;19981;19982;19983;19984;19985;20335;20336;20381;20382;20383;20384;20385;20857;20376;20377;20378;20379;20380;20859;20371;20372;20373;20374;20375;20861;20842;20843;20852;20851;20853;96639;96640;96641;96642;96643;96678;96679;96634;96635].
Definition required : seq (VarOrder.T * nat) := [::(79235%num,1);(79019%num,1);(79240%num,1);(78529%num,1);(79241%num,1);(79255%num,1);(79254%num,1);(79257%num,1);(79256%num,1);(76041%num,1);(79260%num,1);(78938%num,1);(78351%num,1);(78033%num,1);(78131%num,1);(78233%num,1);(78332%num,1);(78334%num,1);(78335%num,1);(78895%num,1);(78894%num,1);(78900%num,1);(78899%num,1);(78904%num,1);(78903%num,1);(78897%num,1);(78896%num,1);(78902%num,1);(78901%num,1);(78906%num,1);(78905%num,1);(78460%num,1);(78459%num,1);(78452%num,1);(78453%num,1);(77999%num,1);(5845%num,1);(5866%num,1);(5867%num,1);(5843%num,1);(76042%num,1);(76658%num,2);(168%num,2);(76565%num,64);(5870%num,64);(5868%num,4);(5869%num,4)].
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
End CSRPortIFUFlagTypes.
