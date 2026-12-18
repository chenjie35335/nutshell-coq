From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import CSRZero.

Module CSRPortCones.

Lemma quiet choices phase path te s v c x y :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te s v
 (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T x) (@Eref VarOrder.T y)) ->
 TE.vtyp x te = Fuint 64 -> CSRZero.CSRZero.z te s y 64 -> is_zero (Store.acc c s) = true -> CSRZero.CSRZero.z te s v 64.
Proof.
 move=> Eq Tx [Ty Zy] Gate. have [T A] := CSRZero.CSRZero.node choices phase path te s _ _ Eq Logic.eq_refl.
 have E : LoCircuit.LoCircuit.value (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T x)
   (@Eref VarOrder.T y)) s te =
   (if ~~ is_zero (Store.acc c s)
    then zext (Nat.max 64 64 - 64) (Store.acc x s)
    else zext (Nat.max 64 64 - 64) (Store.acc y s)).
 { unfold LoCircuit.LoCircuit.value. simpl. by rewrite Tx Ty. }
 rewrite E Gate Zy in A. cbn [LoFirrtl.type_of_fexpr] in T,A.
 rewrite Tx Ty in T,A. split; first exact T.
 exact A.
Qed.

(* A cone carries only the local settlement equations and widths.
   Its conclusions include both the predicate bit and the sync/reset
   candidates that feed the reference register on the next edge. *)
Fixpoint equations choices phase te s (ss:seq LoCircuit.LoCircuit.stmt) : Prop :=
 match ss with
 | [::] => True
 | h :: t => CSRZero.CSRZero.equation choices phase [::] te s h /\ equations choices phase te s t
 end.
Fixpoint widths (te:TE.env) (ws:seq (VarOrder.T * nat)) : Prop :=
 match ws with
 | [::] => True
 | (v,w) :: t => TE.vtyp v te = Fuint w /\ widths te t
 end.

Definition mscratch_quiet (s:Store.t) := is_zero (Store.acc (30588%num) s) = true /\ is_zero (Store.acc (28418%num) s) = true /\ is_zero (Store.acc (26247%num) s) = true /\ is_zero (Store.acc (24051%num) s) = true /\ is_zero (Store.acc (21887%num) s) = true /\ is_zero (Store.acc (19553%num) s) = true /\ is_zero (Store.acc (79037%num) s) = true.
Definition mscratch_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22063;
 lo_module_0_stmt_22589;
 lo_module_0_stmt_23235;
 lo_module_0_stmt_93612;
 lo_module_0_stmt_94239;
 lo_module_0_stmt_92761;
 lo_module_0_stmt_93082;
 lo_module_0_stmt_92425;
 lo_module_0_stmt_91057;
 lo_module_0_stmt_55100;
 lo_module_0_stmt_63556;
 lo_module_0_stmt_63561;
 lo_module_0_stmt_63566;
 lo_module_0_stmt_63570;
 lo_module_0_stmt_63575;
 lo_module_0_stmt_63580;
 lo_module_0_stmt_63581;
 lo_module_0_stmt_63582;
 lo_module_0_stmt_88557;
 lo_module_0_stmt_90508;
 lo_module_0_stmt_91921;
 lo_module_0_stmt_89452;
 lo_module_0_stmt_89453;
 lo_module_0_stmt_89454;
 lo_module_0_stmt_92114;
 lo_module_0_stmt_89155;
 lo_module_0_stmt_20219].
Definition mscratch_widths : seq (VarOrder.T * nat) := [::
 ((76332%num), 64);
 ((8838%num), 64);
 ((8142%num), 64);
 ((9508%num), 64);
 ((9890%num), 64);
 ((11506%num), 64);
 ((41452%num), 64);
 ((41447%num), 64);
 ((41441%num), 64);
 ((41436%num), 64);
 ((41430%num), 64);
 ((41424%num), 64);
 ((12573%num), 64);
 ((10542%num), 64);
 ((10380%num), 64);
 ((79036%num), 64)].
Lemma mscratch_predicate_and_feedback choices phase te s :
 equations choices phase te s mscratch_slice -> widths te mscratch_widths ->
 mscratch_quiet s -> CSRZero.CSRZero.z te s (76585%num) 64 -> CSRZero.CSRZero.z te s (76586%num) 64 -> CSRZero.CSRZero.z te s (11505%num) 64 ->
 Store.acc (10012%num) s = [::true] /\ CSRZero.CSRZero.z te s (12055%num) 64 /\ CSRZero.CSRZero.z te s (12054%num) 64 /\ CSRZero.CSRZero.z te s (76667%num) 64.
Proof.
 move=> E T Guards H76585 H76586 H11505.
 destruct Guards as [G30588 Guards].
 destruct Guards as [G28418 Guards].
 destruct Guards as [G26247 Guards].
 destruct Guards as [G24051 Guards].
 destruct Guards as [G21887 Guards].
 destruct Guards as [G19553 Guards].
 have G79037 := Guards.
 destruct T as [T76332 T].
 destruct T as [T8838 T].
 destruct T as [T8142 T].
 destruct T as [T9508 T].
 destruct T as [T9890 T].
 destruct T as [T11506 T].
 destruct T as [T41452 T].
 destruct T as [T41447 T].
 destruct T as [T41441 T].
 destruct T as [T41436 T].
 destruct T as [T41430 T].
 destruct T as [T41424 T].
 destruct T as [T12573 T].
 destruct T as [T10542 T].
 destruct T as [T10380 T].
 destruct T as [T79036 T].
 destruct E as [E76903 E].
 destruct E as [E76332 E].
 destruct E as [E8838 E].
 destruct E as [E8141 E].
 destruct E as [E8142 E].
 destruct E as [E9507 E].
 destruct E as [E9508 E].
 destruct E as [E9890 E].
 destruct E as [E11506 E].
 destruct E as [E21510 E].
 destruct E as [E41446 E].
 destruct E as [E41440 E].
 destruct E as [E41435 E].
 destruct E as [E41429 E].
 destruct E as [E41423 E].
 destruct E as [E41422 E].
 destruct E as [E41421 E].
 destruct E as [E13756 E].
 destruct E as [E12573 E].
 destruct E as [E10542 E].
 destruct E as [E10012 E].
 destruct E as [E13470 E].
 destruct E as [E13469 E].
 destruct E as [E12055 E].
 destruct E as [E10380 E].
 destruct E as [E12054 E].
 destruct E as [E76667 E].
 have H76903 : CSRZero.CSRZero.z te s (76903%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (76903%num) (76586%num) 64 E76903 H76586.
 have H76332 : CSRZero.CSRZero.z te s (76332%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (76332%num) (76903%num) 64 64 E76332 T76332 H76903.
 have H8838 : CSRZero.CSRZero.z te s (8838%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (8838%num) (76332%num) 64 64 E8838 T8838 H76332.
 have H8141 : CSRZero.CSRZero.z te s (8141%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (8141%num) (8838%num) 64 E8141 H8838.
 have H8142 : CSRZero.CSRZero.z te s (8142%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (8142%num) (8141%num) 64 64 E8142 T8142 H8141.
 have H9507 : CSRZero.CSRZero.z te s (9507%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (9507%num) (8142%num) 64 E9507 H8142.
 have H9508 : CSRZero.CSRZero.z te s (9508%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (9508%num) (9507%num) 64 64 E9508 T9508 H9507.
 have H9890 : CSRZero.CSRZero.z te s (9890%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (9890%num) (9508%num) 64 64 E9890 T9890 H9508.
 have H11506 : CSRZero.CSRZero.z te s (11506%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (11506%num) (11505%num) 64 64 E11506 T11506 H11505.
 have H21510 : CSRZero.CSRZero.z te s (21510%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (21510%num) (11506%num) 64 E21510 H11506.
 have H41446 : CSRZero.CSRZero.z te s (41446%num) 64 := quiet choices phase [::] te s (41446%num) (30588%num) (41452%num) (21510%num) E41446 T41452 H21510 G30588.
 have H41440 : CSRZero.CSRZero.z te s (41440%num) 64 := quiet choices phase [::] te s (41440%num) (28418%num) (41447%num) (41446%num) E41440 T41447 H41446 G28418.
 have H41435 : CSRZero.CSRZero.z te s (41435%num) 64 := quiet choices phase [::] te s (41435%num) (26247%num) (41441%num) (41440%num) E41435 T41441 H41440 G26247.
 have H41429 : CSRZero.CSRZero.z te s (41429%num) 64 := quiet choices phase [::] te s (41429%num) (24051%num) (41436%num) (41435%num) E41429 T41436 H41435 G24051.
 have H41423 : CSRZero.CSRZero.z te s (41423%num) 64 := quiet choices phase [::] te s (41423%num) (21887%num) (41430%num) (41429%num) E41423 T41430 H41429 G21887.
 have H41422 : CSRZero.CSRZero.z te s (41422%num) 64 := quiet choices phase [::] te s (41422%num) (19553%num) (41424%num) (41423%num) E41422 T41424 H41423 G19553.
 have H41421 : CSRZero.CSRZero.z te s (41421%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (41421%num) (11610%num) (41422%num) (21510%num) 64 64 E41421 H41422 H21510.
 have H13756 : CSRZero.CSRZero.z te s (13756%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (13756%num) (41421%num) 64 E13756 H41421.
 have H12573 : CSRZero.CSRZero.z te s (12573%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (12573%num) (13756%num) 64 64 E12573 T12573 H13756.
 have H10542 : CSRZero.CSRZero.z te s (10542%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (10542%num) (12573%num) 64 64 E10542 T10542 H12573.
 have H10012 := CSRZero.CSRZero.compare choices phase [::] te s (10012%num) (9890%num) (10542%num) 64 E10012 H9890 H10542 (or_intror Logic.eq_refl).
 have H13470 : CSRZero.CSRZero.z te s (13470%num) 64.
 { exact (CSRZero.CSRZero.node choices phase [::] te s (13470%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13470 Logic.eq_refl). }
 have H13469 : CSRZero.CSRZero.z te s (13469%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (13469%num) (13470%num) 64 E13469 H13470.
 have H12055 : CSRZero.CSRZero.z te s (12055%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (12055%num) (13469%num) 64 E12055 H13469.
 have H10380 : CSRZero.CSRZero.z te s (10380%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (10380%num) (9890%num) 64 64 E10380 T10380 H9890.
 have H12054 : CSRZero.CSRZero.z te s (12054%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (12054%num) (10430%num) (10380%num) (12573%num) 64 64 E12054 H10380 H12573.
 have H76667 : CSRZero.CSRZero.z te s (76667%num) 64 := quiet choices phase [::] te s (76667%num) (79037%num) (79036%num) (76585%num) E76667 T79036 H76585 G79037.
 exact (conj H10012 (conj H12055 (conj H12054 H76667))).
Qed.
Print Assumptions mscratch_predicate_and_feedback.

Definition sscratch_quiet (s:Store.t) := is_zero (Store.acc (30588%num) s) = true /\ is_zero (Store.acc (28418%num) s) = true /\ is_zero (Store.acc (26247%num) s) = true /\ is_zero (Store.acc (24051%num) s) = true /\ is_zero (Store.acc (21887%num) s) = true /\ is_zero (Store.acc (19553%num) s) = true /\ is_zero (Store.acc (79202%num) s) = true.
Definition sscratch_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22476;
 lo_module_0_stmt_22803;
 lo_module_0_stmt_23449;
 lo_module_0_stmt_93826;
 lo_module_0_stmt_94453;
 lo_module_0_stmt_92975;
 lo_module_0_stmt_93296;
 lo_module_0_stmt_92639;
 lo_module_0_stmt_91271;
 lo_module_0_stmt_54792;
 lo_module_0_stmt_74705;
 lo_module_0_stmt_74710;
 lo_module_0_stmt_74715;
 lo_module_0_stmt_74719;
 lo_module_0_stmt_74724;
 lo_module_0_stmt_74729;
 lo_module_0_stmt_74730;
 lo_module_0_stmt_74731;
 lo_module_0_stmt_88771;
 lo_module_0_stmt_90722;
 lo_module_0_stmt_91993;
 lo_module_0_stmt_90094;
 lo_module_0_stmt_90095;
 lo_module_0_stmt_90096;
 lo_module_0_stmt_92328;
 lo_module_0_stmt_89369;
 lo_module_0_stmt_20005].
Definition sscratch_widths : seq (VarOrder.T * nat) := [::
 ((76118%num), 64);
 ((8624%num), 64);
 ((7714%num), 64);
 ((9080%num), 64);
 ((9676%num), 64);
 ((11078%num), 64);
 ((31225%num), 64);
 ((31220%num), 64);
 ((31214%num), 64);
 ((31209%num), 64);
 ((31203%num), 64);
 ((31197%num), 64);
 ((12160%num), 64);
 ((10490%num), 64);
 ((10166%num), 64);
 ((79201%num), 64)].
Lemma sscratch_predicate_and_feedback choices phase te s :
 equations choices phase te s sscratch_slice -> widths te sscratch_widths ->
 sscratch_quiet s -> CSRZero.CSRZero.z te s (76555%num) 64 -> CSRZero.CSRZero.z te s (76556%num) 64 -> CSRZero.CSRZero.z te s (11077%num) 64 ->
 Store.acc (9976%num) s = [::true] /\ CSRZero.CSRZero.z te s (11627%num) 64 /\ CSRZero.CSRZero.z te s (11626%num) 64 /\ CSRZero.CSRZero.z te s (76653%num) 64.
Proof.
 move=> E T Guards H76555 H76556 H11077.
 destruct Guards as [G30588 Guards].
 destruct Guards as [G28418 Guards].
 destruct Guards as [G26247 Guards].
 destruct Guards as [G24051 Guards].
 destruct Guards as [G21887 Guards].
 destruct Guards as [G19553 Guards].
 have G79202 := Guards.
 destruct T as [T76118 T].
 destruct T as [T8624 T].
 destruct T as [T7714 T].
 destruct T as [T9080 T].
 destruct T as [T9676 T].
 destruct T as [T11078 T].
 destruct T as [T31225 T].
 destruct T as [T31220 T].
 destruct T as [T31214 T].
 destruct T as [T31209 T].
 destruct T as [T31203 T].
 destruct T as [T31197 T].
 destruct T as [T12160 T].
 destruct T as [T10490 T].
 destruct T as [T10166 T].
 destruct T as [T79201 T].
 destruct E as [E76689 E].
 destruct E as [E76118 E].
 destruct E as [E8624 E].
 destruct E as [E7713 E].
 destruct E as [E7714 E].
 destruct E as [E9079 E].
 destruct E as [E9080 E].
 destruct E as [E9676 E].
 destruct E as [E11078 E].
 destruct E as [E21044 E].
 destruct E as [E31219 E].
 destruct E as [E31213 E].
 destruct E as [E31208 E].
 destruct E as [E31202 E].
 destruct E as [E31196 E].
 destruct E as [E31195 E].
 destruct E as [E31194 E].
 destruct E as [E13542 E].
 destruct E as [E12160 E].
 destruct E as [E10490 E].
 destruct E as [E9976 E].
 destruct E as [E13042 E].
 destruct E as [E13041 E].
 destruct E as [E11627 E].
 destruct E as [E10166 E].
 destruct E as [E11626 E].
 destruct E as [E76653 E].
 have H76689 : CSRZero.CSRZero.z te s (76689%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (76689%num) (76556%num) 64 E76689 H76556.
 have H76118 : CSRZero.CSRZero.z te s (76118%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (76118%num) (76689%num) 64 64 E76118 T76118 H76689.
 have H8624 : CSRZero.CSRZero.z te s (8624%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (8624%num) (76118%num) 64 64 E8624 T8624 H76118.
 have H7713 : CSRZero.CSRZero.z te s (7713%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (7713%num) (8624%num) 64 E7713 H8624.
 have H7714 : CSRZero.CSRZero.z te s (7714%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (7714%num) (7713%num) 64 64 E7714 T7714 H7713.
 have H9079 : CSRZero.CSRZero.z te s (9079%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (9079%num) (7714%num) 64 E9079 H7714.
 have H9080 : CSRZero.CSRZero.z te s (9080%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (9080%num) (9079%num) 64 64 E9080 T9080 H9079.
 have H9676 : CSRZero.CSRZero.z te s (9676%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (9676%num) (9080%num) 64 64 E9676 T9676 H9080.
 have H11078 : CSRZero.CSRZero.z te s (11078%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (11078%num) (11077%num) 64 64 E11078 T11078 H11077.
 have H21044 : CSRZero.CSRZero.z te s (21044%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (21044%num) (11078%num) 64 E21044 H11078.
 have H31219 : CSRZero.CSRZero.z te s (31219%num) 64 := quiet choices phase [::] te s (31219%num) (30588%num) (31225%num) (21044%num) E31219 T31225 H21044 G30588.
 have H31213 : CSRZero.CSRZero.z te s (31213%num) 64 := quiet choices phase [::] te s (31213%num) (28418%num) (31220%num) (31219%num) E31213 T31220 H31219 G28418.
 have H31208 : CSRZero.CSRZero.z te s (31208%num) 64 := quiet choices phase [::] te s (31208%num) (26247%num) (31214%num) (31213%num) E31208 T31214 H31213 G26247.
 have H31202 : CSRZero.CSRZero.z te s (31202%num) 64 := quiet choices phase [::] te s (31202%num) (24051%num) (31209%num) (31208%num) E31202 T31209 H31208 G24051.
 have H31196 : CSRZero.CSRZero.z te s (31196%num) 64 := quiet choices phase [::] te s (31196%num) (21887%num) (31203%num) (31202%num) E31196 T31203 H31202 G21887.
 have H31195 : CSRZero.CSRZero.z te s (31195%num) 64 := quiet choices phase [::] te s (31195%num) (19553%num) (31197%num) (31196%num) E31195 T31197 H31196 G19553.
 have H31194 : CSRZero.CSRZero.z te s (31194%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (31194%num) (11610%num) (31195%num) (21044%num) 64 64 E31194 H31195 H21044.
 have H13542 : CSRZero.CSRZero.z te s (13542%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (13542%num) (31194%num) 64 E13542 H31194.
 have H12160 : CSRZero.CSRZero.z te s (12160%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (12160%num) (13542%num) 64 64 E12160 T12160 H13542.
 have H10490 : CSRZero.CSRZero.z te s (10490%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (10490%num) (12160%num) 64 64 E10490 T10490 H12160.
 have H9976 := CSRZero.CSRZero.compare choices phase [::] te s (9976%num) (9676%num) (10490%num) 64 E9976 H9676 H10490 (or_intror Logic.eq_refl).
 have H13042 : CSRZero.CSRZero.z te s (13042%num) 64.
 { exact (CSRZero.CSRZero.node choices phase [::] te s (13042%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13042 Logic.eq_refl). }
 have H13041 : CSRZero.CSRZero.z te s (13041%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (13041%num) (13042%num) 64 E13041 H13042.
 have H11627 : CSRZero.CSRZero.z te s (11627%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (11627%num) (13041%num) 64 E11627 H13041.
 have H10166 : CSRZero.CSRZero.z te s (10166%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (10166%num) (9676%num) 64 64 E10166 T10166 H9676.
 have H11626 : CSRZero.CSRZero.z te s (11626%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (11626%num) (10430%num) (10166%num) (12160%num) 64 64 E11626 H10166 H12160.
 have H76653 : CSRZero.CSRZero.z te s (76653%num) 64 := quiet choices phase [::] te s (76653%num) (79202%num) (79201%num) (76555%num) E76653 T79201 H76555 G79202.
 exact (conj H9976 (conj H11627 (conj H11626 H76653))).
Qed.
Print Assumptions sscratch_predicate_and_feedback.

Definition pmpcfg0_quiet (s:Store.t) := is_zero (Store.acc (30588%num) s) = true /\ is_zero (Store.acc (28418%num) s) = true /\ is_zero (Store.acc (26247%num) s) = true /\ is_zero (Store.acc (24051%num) s) = true /\ is_zero (Store.acc (21887%num) s) = true /\ is_zero (Store.acc (19553%num) s) = true /\ is_zero (Store.acc (79009%num) s) = true.
Definition pmpcfg0_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22076;
 lo_module_0_stmt_22598;
 lo_module_0_stmt_23244;
 lo_module_0_stmt_93621;
 lo_module_0_stmt_94248;
 lo_module_0_stmt_92770;
 lo_module_0_stmt_93091;
 lo_module_0_stmt_92434;
 lo_module_0_stmt_91066;
 lo_module_0_stmt_54971;
 lo_module_0_stmt_68069;
 lo_module_0_stmt_68074;
 lo_module_0_stmt_68079;
 lo_module_0_stmt_68083;
 lo_module_0_stmt_68088;
 lo_module_0_stmt_68093;
 lo_module_0_stmt_68094;
 lo_module_0_stmt_68095;
 lo_module_0_stmt_88566;
 lo_module_0_stmt_90517;
 lo_module_0_stmt_92001;
 lo_module_0_stmt_89479;
 lo_module_0_stmt_89480;
 lo_module_0_stmt_89481;
 lo_module_0_stmt_92123;
 lo_module_0_stmt_89164;
 lo_module_0_stmt_20247].
Definition pmpcfg0_widths : seq (VarOrder.T * nat) := [::
 ((76323%num), 64);
 ((8829%num), 64);
 ((8124%num), 64);
 ((9490%num), 64);
 ((9881%num), 64);
 ((11488%num), 64);
 ((37349%num), 64);
 ((37344%num), 64);
 ((37338%num), 64);
 ((37333%num), 64);
 ((37327%num), 64);
 ((37321%num), 64);
 ((12560%num), 64);
 ((10484%num), 64);
 ((10371%num), 64);
 ((79008%num), 64)].
Lemma pmpcfg0_predicate_and_feedback choices phase te s :
 equations choices phase te s pmpcfg0_slice -> widths te pmpcfg0_widths ->
 pmpcfg0_quiet s -> CSRZero.CSRZero.z te s (76551%num) 64 -> CSRZero.CSRZero.z te s (76552%num) 64 -> CSRZero.CSRZero.z te s (11487%num) 64 ->
 Store.acc (9972%num) s = [::true] /\ CSRZero.CSRZero.z te s (12037%num) 64 /\ CSRZero.CSRZero.z te s (12036%num) 64 /\ CSRZero.CSRZero.z te s (76666%num) 64.
Proof.
 move=> E T Guards H76551 H76552 H11487.
 destruct Guards as [G30588 Guards].
 destruct Guards as [G28418 Guards].
 destruct Guards as [G26247 Guards].
 destruct Guards as [G24051 Guards].
 destruct Guards as [G21887 Guards].
 destruct Guards as [G19553 Guards].
 have G79009 := Guards.
 destruct T as [T76323 T].
 destruct T as [T8829 T].
 destruct T as [T8124 T].
 destruct T as [T9490 T].
 destruct T as [T9881 T].
 destruct T as [T11488 T].
 destruct T as [T37349 T].
 destruct T as [T37344 T].
 destruct T as [T37338 T].
 destruct T as [T37333 T].
 destruct T as [T37327 T].
 destruct T as [T37321 T].
 destruct T as [T12560 T].
 destruct T as [T10484 T].
 destruct T as [T10371 T].
 destruct T as [T79008 T].
 destruct E as [E76894 E].
 destruct E as [E76323 E].
 destruct E as [E8829 E].
 destruct E as [E8123 E].
 destruct E as [E8124 E].
 destruct E as [E9489 E].
 destruct E as [E9490 E].
 destruct E as [E9881 E].
 destruct E as [E11488 E].
 destruct E as [E21313 E].
 destruct E as [E37343 E].
 destruct E as [E37337 E].
 destruct E as [E37332 E].
 destruct E as [E37326 E].
 destruct E as [E37320 E].
 destruct E as [E37319 E].
 destruct E as [E37318 E].
 destruct E as [E13747 E].
 destruct E as [E12560 E].
 destruct E as [E10484 E].
 destruct E as [E9972 E].
 destruct E as [E13452 E].
 destruct E as [E13451 E].
 destruct E as [E12037 E].
 destruct E as [E10371 E].
 destruct E as [E12036 E].
 destruct E as [E76666 E].
 have H76894 : CSRZero.CSRZero.z te s (76894%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (76894%num) (76552%num) 64 E76894 H76552.
 have H76323 : CSRZero.CSRZero.z te s (76323%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (76323%num) (76894%num) 64 64 E76323 T76323 H76894.
 have H8829 : CSRZero.CSRZero.z te s (8829%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (8829%num) (76323%num) 64 64 E8829 T8829 H76323.
 have H8123 : CSRZero.CSRZero.z te s (8123%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (8123%num) (8829%num) 64 E8123 H8829.
 have H8124 : CSRZero.CSRZero.z te s (8124%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (8124%num) (8123%num) 64 64 E8124 T8124 H8123.
 have H9489 : CSRZero.CSRZero.z te s (9489%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (9489%num) (8124%num) 64 E9489 H8124.
 have H9490 : CSRZero.CSRZero.z te s (9490%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (9490%num) (9489%num) 64 64 E9490 T9490 H9489.
 have H9881 : CSRZero.CSRZero.z te s (9881%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (9881%num) (9490%num) 64 64 E9881 T9881 H9490.
 have H11488 : CSRZero.CSRZero.z te s (11488%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (11488%num) (11487%num) 64 64 E11488 T11488 H11487.
 have H21313 : CSRZero.CSRZero.z te s (21313%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (21313%num) (11488%num) 64 E21313 H11488.
 have H37343 : CSRZero.CSRZero.z te s (37343%num) 64 := quiet choices phase [::] te s (37343%num) (30588%num) (37349%num) (21313%num) E37343 T37349 H21313 G30588.
 have H37337 : CSRZero.CSRZero.z te s (37337%num) 64 := quiet choices phase [::] te s (37337%num) (28418%num) (37344%num) (37343%num) E37337 T37344 H37343 G28418.
 have H37332 : CSRZero.CSRZero.z te s (37332%num) 64 := quiet choices phase [::] te s (37332%num) (26247%num) (37338%num) (37337%num) E37332 T37338 H37337 G26247.
 have H37326 : CSRZero.CSRZero.z te s (37326%num) 64 := quiet choices phase [::] te s (37326%num) (24051%num) (37333%num) (37332%num) E37326 T37333 H37332 G24051.
 have H37320 : CSRZero.CSRZero.z te s (37320%num) 64 := quiet choices phase [::] te s (37320%num) (21887%num) (37327%num) (37326%num) E37320 T37327 H37326 G21887.
 have H37319 : CSRZero.CSRZero.z te s (37319%num) 64 := quiet choices phase [::] te s (37319%num) (19553%num) (37321%num) (37320%num) E37319 T37321 H37320 G19553.
 have H37318 : CSRZero.CSRZero.z te s (37318%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (37318%num) (11610%num) (37319%num) (21313%num) 64 64 E37318 H37319 H21313.
 have H13747 : CSRZero.CSRZero.z te s (13747%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (13747%num) (37318%num) 64 E13747 H37318.
 have H12560 : CSRZero.CSRZero.z te s (12560%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (12560%num) (13747%num) 64 64 E12560 T12560 H13747.
 have H10484 : CSRZero.CSRZero.z te s (10484%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (10484%num) (12560%num) 64 64 E10484 T10484 H12560.
 have H9972 := CSRZero.CSRZero.compare choices phase [::] te s (9972%num) (9881%num) (10484%num) 64 E9972 H9881 H10484 (or_intror Logic.eq_refl).
 have H13452 : CSRZero.CSRZero.z te s (13452%num) 64.
 { exact (CSRZero.CSRZero.node choices phase [::] te s (13452%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13452 Logic.eq_refl). }
 have H13451 : CSRZero.CSRZero.z te s (13451%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (13451%num) (13452%num) 64 E13451 H13452.
 have H12037 : CSRZero.CSRZero.z te s (12037%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (12037%num) (13451%num) 64 E12037 H13451.
 have H10371 : CSRZero.CSRZero.z te s (10371%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (10371%num) (9881%num) 64 64 E10371 T10371 H9881.
 have H12036 : CSRZero.CSRZero.z te s (12036%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (12036%num) (10430%num) (10371%num) (12560%num) 64 64 E12036 H10371 H12560.
 have H76666 : CSRZero.CSRZero.z te s (76666%num) 64 := quiet choices phase [::] te s (76666%num) (79009%num) (79008%num) (76551%num) E76666 T79008 H76551 G79009.
 exact (conj H9972 (conj H12037 (conj H12036 H76666))).
Qed.
Print Assumptions pmpcfg0_predicate_and_feedback.

Definition pmpcfg1_quiet (s:Store.t) := is_zero (Store.acc (30588%num) s) = true /\ is_zero (Store.acc (28418%num) s) = true /\ is_zero (Store.acc (26247%num) s) = true /\ is_zero (Store.acc (24051%num) s) = true /\ is_zero (Store.acc (21887%num) s) = true /\ is_zero (Store.acc (19553%num) s) = true /\ is_zero (Store.acc (79044%num) s) = true.
Definition pmpcfg1_slice : seq LoCircuit.LoCircuit.stmt := [::
 lo_module_0_stmt_22077;
 lo_module_0_stmt_22599;
 lo_module_0_stmt_23245;
 lo_module_0_stmt_93622;
 lo_module_0_stmt_94249;
 lo_module_0_stmt_92771;
 lo_module_0_stmt_93092;
 lo_module_0_stmt_92435;
 lo_module_0_stmt_91067;
 lo_module_0_stmt_54969;
 lo_module_0_stmt_68146;
 lo_module_0_stmt_68151;
 lo_module_0_stmt_68156;
 lo_module_0_stmt_68160;
 lo_module_0_stmt_68165;
 lo_module_0_stmt_68170;
 lo_module_0_stmt_68171;
 lo_module_0_stmt_68172;
 lo_module_0_stmt_88567;
 lo_module_0_stmt_90518;
 lo_module_0_stmt_92005;
 lo_module_0_stmt_89482;
 lo_module_0_stmt_89483;
 lo_module_0_stmt_89484;
 lo_module_0_stmt_92124;
 lo_module_0_stmt_89165;
 lo_module_0_stmt_20212].
Definition pmpcfg1_widths : seq (VarOrder.T * nat) := [::
 ((76322%num), 64);
 ((8828%num), 64);
 ((8122%num), 64);
 ((9488%num), 64);
 ((9880%num), 64);
 ((11486%num), 64);
 ((37278%num), 64);
 ((37273%num), 64);
 ((37267%num), 64);
 ((37262%num), 64);
 ((37256%num), 64);
 ((37250%num), 64);
 ((12559%num), 64);
 ((10481%num), 64);
 ((10370%num), 64);
 ((79043%num), 64)].
Lemma pmpcfg1_predicate_and_feedback choices phase te s :
 equations choices phase te s pmpcfg1_slice -> widths te pmpcfg1_widths ->
 pmpcfg1_quiet s -> CSRZero.CSRZero.z te s (76549%num) 64 -> CSRZero.CSRZero.z te s (76550%num) 64 -> CSRZero.CSRZero.z te s (11485%num) 64 ->
 Store.acc (9970%num) s = [::true] /\ CSRZero.CSRZero.z te s (12035%num) 64 /\ CSRZero.CSRZero.z te s (12034%num) 64 /\ CSRZero.CSRZero.z te s (76665%num) 64.
Proof.
 move=> E T Guards H76549 H76550 H11485.
 destruct Guards as [G30588 Guards].
 destruct Guards as [G28418 Guards].
 destruct Guards as [G26247 Guards].
 destruct Guards as [G24051 Guards].
 destruct Guards as [G21887 Guards].
 destruct Guards as [G19553 Guards].
 have G79044 := Guards.
 destruct T as [T76322 T].
 destruct T as [T8828 T].
 destruct T as [T8122 T].
 destruct T as [T9488 T].
 destruct T as [T9880 T].
 destruct T as [T11486 T].
 destruct T as [T37278 T].
 destruct T as [T37273 T].
 destruct T as [T37267 T].
 destruct T as [T37262 T].
 destruct T as [T37256 T].
 destruct T as [T37250 T].
 destruct T as [T12559 T].
 destruct T as [T10481 T].
 destruct T as [T10370 T].
 destruct T as [T79043 T].
 destruct E as [E76893 E].
 destruct E as [E76322 E].
 destruct E as [E8828 E].
 destruct E as [E8121 E].
 destruct E as [E8122 E].
 destruct E as [E9487 E].
 destruct E as [E9488 E].
 destruct E as [E9880 E].
 destruct E as [E11486 E].
 destruct E as [E21310 E].
 destruct E as [E37272 E].
 destruct E as [E37266 E].
 destruct E as [E37261 E].
 destruct E as [E37255 E].
 destruct E as [E37249 E].
 destruct E as [E37248 E].
 destruct E as [E37247 E].
 destruct E as [E13746 E].
 destruct E as [E12559 E].
 destruct E as [E10481 E].
 destruct E as [E9970 E].
 destruct E as [E13450 E].
 destruct E as [E13449 E].
 destruct E as [E12035 E].
 destruct E as [E10370 E].
 destruct E as [E12034 E].
 destruct E as [E76665 E].
 have H76893 : CSRZero.CSRZero.z te s (76893%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (76893%num) (76550%num) 64 E76893 H76550.
 have H76322 : CSRZero.CSRZero.z te s (76322%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (76322%num) (76893%num) 64 64 E76322 T76322 H76893.
 have H8828 : CSRZero.CSRZero.z te s (8828%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (8828%num) (76322%num) 64 64 E8828 T8828 H76322.
 have H8121 : CSRZero.CSRZero.z te s (8121%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (8121%num) (8828%num) 64 E8121 H8828.
 have H8122 : CSRZero.CSRZero.z te s (8122%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (8122%num) (8121%num) 64 64 E8122 T8122 H8121.
 have H9487 : CSRZero.CSRZero.z te s (9487%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (9487%num) (8122%num) 64 E9487 H8122.
 have H9488 : CSRZero.CSRZero.z te s (9488%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (9488%num) (9487%num) 64 64 E9488 T9488 H9487.
 have H9880 : CSRZero.CSRZero.z te s (9880%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (9880%num) (9488%num) 64 64 E9880 T9880 H9488.
 have H11486 : CSRZero.CSRZero.z te s (11486%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (11486%num) (11485%num) 64 64 E11486 T11486 H11485.
 have H21310 : CSRZero.CSRZero.z te s (21310%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (21310%num) (11486%num) 64 E21310 H11486.
 have H37272 : CSRZero.CSRZero.z te s (37272%num) 64 := quiet choices phase [::] te s (37272%num) (30588%num) (37278%num) (21310%num) E37272 T37278 H21310 G30588.
 have H37266 : CSRZero.CSRZero.z te s (37266%num) 64 := quiet choices phase [::] te s (37266%num) (28418%num) (37273%num) (37272%num) E37266 T37273 H37272 G28418.
 have H37261 : CSRZero.CSRZero.z te s (37261%num) 64 := quiet choices phase [::] te s (37261%num) (26247%num) (37267%num) (37266%num) E37261 T37267 H37266 G26247.
 have H37255 : CSRZero.CSRZero.z te s (37255%num) 64 := quiet choices phase [::] te s (37255%num) (24051%num) (37262%num) (37261%num) E37255 T37262 H37261 G24051.
 have H37249 : CSRZero.CSRZero.z te s (37249%num) 64 := quiet choices phase [::] te s (37249%num) (21887%num) (37256%num) (37255%num) E37249 T37256 H37255 G21887.
 have H37248 : CSRZero.CSRZero.z te s (37248%num) 64 := quiet choices phase [::] te s (37248%num) (19553%num) (37250%num) (37249%num) E37248 T37250 H37249 G19553.
 have H37247 : CSRZero.CSRZero.z te s (37247%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (37247%num) (11610%num) (37248%num) (21310%num) 64 64 E37247 H37248 H21310.
 have H13746 : CSRZero.CSRZero.z te s (13746%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (13746%num) (37247%num) 64 E13746 H37247.
 have H12559 : CSRZero.CSRZero.z te s (12559%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (12559%num) (13746%num) 64 64 E12559 T12559 H13746.
 have H10481 : CSRZero.CSRZero.z te s (10481%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (10481%num) (12559%num) 64 64 E10481 T10481 H12559.
 have H9970 := CSRZero.CSRZero.compare choices phase [::] te s (9970%num) (9880%num) (10481%num) 64 E9970 H9880 H10481 (or_intror Logic.eq_refl).
 have H13450 : CSRZero.CSRZero.z te s (13450%num) 64.
 { exact (CSRZero.CSRZero.node choices phase [::] te s (13450%num) (@Econst VarOrder.T (Fuint 64) (zeros 64)) E13450 Logic.eq_refl). }
 have H13449 : CSRZero.CSRZero.z te s (13449%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (13449%num) (13450%num) 64 E13449 H13450.
 have H12035 : CSRZero.CSRZero.z te s (12035%num) 64 := CSRZero.CSRZero.alias choices phase [::] te s (12035%num) (13449%num) 64 E12035 H13449.
 have H10370 : CSRZero.CSRZero.z te s (10370%num) 64 := CSRZero.CSRZero.connect choices phase [::] te s (10370%num) (9880%num) 64 64 E10370 T10370 H9880.
 have H12034 : CSRZero.CSRZero.z te s (12034%num) 64 := CSRZero.CSRZero.mux choices phase [::] te s (12034%num) (10430%num) (10370%num) (12559%num) 64 64 E12034 H10370 H12559.
 have H76665 : CSRZero.CSRZero.z te s (76665%num) 64 := quiet choices phase [::] te s (76665%num) (79044%num) (79043%num) (76549%num) E76665 T79043 H76549 G79044.
 exact (conj H9970 (conj H12035 (conj H12034 H76665))).
Qed.
Print Assumptions pmpcfg1_predicate_and_feedback.

End CSRPortCones.
