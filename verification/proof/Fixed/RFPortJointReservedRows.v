From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone LoRootInstances.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic ResetExecution TLBExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath.
From NutProof Require Import DecoderMaskMismatchProjection BooleanNodeZero OpcodeWordProjection.
From NutFixed Require Import CSRPortFrontendTypes.
Module RFJointReservedRows.
Import ActualFlatEdgeView ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows CSRPortFrontendTypes.CSRPortFrontendTypes
 BooleanNodeZero.BooleanNodeZero DecoderMaskMismatchProjection.DecoderMaskMismatchProjection.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
(* All encodings whose C.ADDI4SPN or C.ADDI16SP/C.LUI immediate is zero. *)
Definition stack3 := map (fun n => [::false;false] ++ from_nat 3 n ++ zeros 11) (iota 0 8).
Definition upper5 := map (fun n => [::true;false] ++ zeros 5 ++ from_nat 5 n ++ [::false;true;true;false]) (iota 0 32).
Definition reserved := stack3 ++ upper5.
Definition req (k:bool) :=
 if k then (fun b => extract 12 5 b == zeros 8) else
 (fun b => extract 6 2 b ++ extract 12 12 b == zeros 6).
Definition differs (n:nat) m (l:nat) v b :=
 low 16 (zext (32-l) v) != andB b (low 16 (zext (32-n) m)).
Lemma checks n m l v b: b \in reserved -> all (differs n m l v) reserved ->
 differs n m l v b.
Proof. move=> E /allP P. exact (P _ E). Qed.
Lemma choose n m l v k b: b \in reserved ->
 all (fun w=>differs n m l v w || req k w) reserved ->
 differs n m l v b \/ req k b.
Proof. move=> E /allP P. exact (orP (P _ E)). Qed.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Variable word:bits.
Hypothesis Opcode : low 16 (Store.acc 82681%num s) = word.
Hypothesis Reserved: word \in reserved.
Hypothesis A: req true word -> Store.acc 82068%num s=[::false].
Hypothesis B: req false word -> Store.acc 82072%num s=[::false] /\ Store.acc 82082%num s=[::false].
Lemma instruction_low : low 16 (Store.acc 82034%num s) = word.
Proof.
 have Low:=OpcodeWordProjection.OpcodeWordProjection.extract_node_low choices phase [::] te s
    82034%num 82681%num 64 31 16 Logic.eq_refl (at_width snap 0 Logic.eq_refl) (S.nodes snap _ _ (at_position 0 Logic.eq_refl)).
 exact (Logic.eq_trans Low Opcode).
Qed.
Lemma zero_82327 : Store.acc 82327%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82330%num) (82327%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 13 [:: true; true; false; false; true; true; true; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 178 Logic.eq_refl)) (S.nodes snap _ _ (at_position 179 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 13 [:: true; true; false; false; true; true; true; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82326 : Store.acc 82326%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82329%num) (82326%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 180 Logic.eq_refl)) (S.nodes snap _ _ (at_position 181 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82325 : Store.acc 82325%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82325%num) (82327%num) (82326%num) (at_width snap 6 Logic.eq_refl) (at_width snap 7 Logic.eq_refl) zero_82327 zero_82326 (S.nodes snap _ _ (at_position 182 Logic.eq_refl))).
Qed.
Lemma zero_82324 : Store.acc 82324%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82328%num) (82324%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; true; true; true; false; false; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 183 Logic.eq_refl)) (S.nodes snap _ _ (at_position 184 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; true; true; true; false; false; false; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82316 : Store.acc 82316%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82316%num) (82325%num) (82324%num) (at_width snap 8 Logic.eq_refl) (at_width snap 9 Logic.eq_refl) zero_82325 zero_82324 (S.nodes snap _ _ (at_position 185 Logic.eq_refl))).
Qed.
Lemma zero_82320 : Store.acc 82320%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82323%num) (82320%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; true; true; false; false; false; false; false; true; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 186 Logic.eq_refl)) (S.nodes snap _ _ (at_position 187 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; true; true; false; false; false; false; false; true; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82319 : Store.acc 82319%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82322%num) (82319%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 188 Logic.eq_refl)) (S.nodes snap _ _ (at_position 189 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82318 : Store.acc 82318%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82318%num) (82320%num) (82319%num) (at_width snap 10 Logic.eq_refl) (at_width snap 11 Logic.eq_refl) zero_82320 zero_82319 (S.nodes snap _ _ (at_position 190 Logic.eq_refl))).
Qed.
Lemma zero_82317 : Store.acc 82317%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82321%num) (82317%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; true; true; false; false; false; false; false; true; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 191 Logic.eq_refl)) (S.nodes snap _ _ (at_position 192 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; true; true; false; false; false; false; false; true; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82315 : Store.acc 82315%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82315%num) (82318%num) (82317%num) (at_width snap 12 Logic.eq_refl) (at_width snap 13 Logic.eq_refl) zero_82318 zero_82317 (S.nodes snap _ _ (at_position 193 Logic.eq_refl))).
Qed.
Lemma zero_82313 : Store.acc 82313%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82313%num) (82316%num) (82315%num) (at_width snap 14 Logic.eq_refl) (at_width snap 15 Logic.eq_refl) zero_82316 zero_82315 (S.nodes snap _ _ (at_position 194 Logic.eq_refl))).
Qed.
Lemma zero_82158 : Store.acc 82158%num s = [::false].
Proof.
 exact (and_zero choices phase [::] te s (82158%num) (82314%num) (82313%num) (at_width snap 16 Logic.eq_refl) (at_width snap 17 Logic.eq_refl) (or_intror zero_82313) (S.nodes snap _ _ (at_position 195 Logic.eq_refl))).
Qed.
Lemma zero_82260 : Store.acc 82260%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82312%num) (82260%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 5 [:: true; true; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 196 Logic.eq_refl)) (S.nodes snap _ _ (at_position 197 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 5 [:: true; true; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82259 : Store.acc 82259%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82311%num) (82259%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; true; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 198 Logic.eq_refl)) (S.nodes snap _ _ (at_position 199 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; true; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82258 : Store.acc 82258%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82258%num) (82260%num) (82259%num) (at_width snap 18 Logic.eq_refl) (at_width snap 19 Logic.eq_refl) zero_82260 zero_82259 (S.nodes snap _ _ (at_position 200 Logic.eq_refl))).
Qed.
Lemma zero_82257 : Store.acc 82257%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82310%num) (82257%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; true; false; false; false; false; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 201 Logic.eq_refl)) (S.nodes snap _ _ (at_position 202 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; true; false; false; false; false; false; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82256 : Store.acc 82256%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82256%num) (82258%num) (82257%num) (at_width snap 20 Logic.eq_refl) (at_width snap 21 Logic.eq_refl) zero_82258 zero_82257 (S.nodes snap _ _ (at_position 203 Logic.eq_refl))).
Qed.
Lemma zero_82255 : Store.acc 82255%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82309%num) (82255%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; false; false; false; false; false; false; false; true; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 204 Logic.eq_refl)) (S.nodes snap _ _ (at_position 205 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; false; false; false; false; false; false; false; true; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82254 : Store.acc 82254%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82254%num) (82256%num) (82255%num) (at_width snap 22 Logic.eq_refl) (at_width snap 23 Logic.eq_refl) zero_82256 zero_82255 (S.nodes snap _ _ (at_position 206 Logic.eq_refl))).
Qed.
Lemma zero_82253 : Store.acc 82253%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82308%num) (82253%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; false; false; false; false; false; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 207 Logic.eq_refl)) (S.nodes snap _ _ (at_position 208 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; false; false; false; false; false; false; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82252 : Store.acc 82252%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82252%num) (82254%num) (82253%num) (at_width snap 24 Logic.eq_refl) (at_width snap 25 Logic.eq_refl) zero_82254 zero_82253 (S.nodes snap _ _ (at_position 209 Logic.eq_refl))).
Qed.
Lemma zero_82251 : Store.acc 82251%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82307%num) (82251%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 210 Logic.eq_refl)) (S.nodes snap _ _ (at_position 211 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; true; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82250 : Store.acc 82250%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82250%num) (82252%num) (82251%num) (at_width snap 26 Logic.eq_refl) (at_width snap 27 Logic.eq_refl) zero_82252 zero_82251 (S.nodes snap _ _ (at_position 212 Logic.eq_refl))).
Qed.
Lemma zero_82249 : Store.acc 82249%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82306%num) (82249%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true] 13 [:: true; true; false; false; true; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 213 Logic.eq_refl)) (S.nodes snap _ _ (at_position 214 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true] 13 [:: true; true; false; false; true; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82248 : Store.acc 82248%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82248%num) (82250%num) (82249%num) (at_width snap 28 Logic.eq_refl) (at_width snap 29 Logic.eq_refl) zero_82250 zero_82249 (S.nodes snap _ _ (at_position 215 Logic.eq_refl))).
Qed.
Lemma zero_82247 : Store.acc 82247%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82305%num) (82247%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true] 15 [:: true; true; false; false; true; false; false; false; false; false; false; false; true; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 216 Logic.eq_refl)) (S.nodes snap _ _ (at_position 217 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true] 15 [:: true; true; false; false; true; false; false; false; false; false; false; false; true; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82246 : Store.acc 82246%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82246%num) (82248%num) (82247%num) (at_width snap 30 Logic.eq_refl) (at_width snap 31 Logic.eq_refl) zero_82248 zero_82247 (S.nodes snap _ _ (at_position 218 Logic.eq_refl))).
Qed.
Lemma zero_82245 : Store.acc 82245%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82304%num) (82245%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true] 31 [:: true; true; false; false; true; false; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 219 Logic.eq_refl)) (S.nodes snap _ _ (at_position 220 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true] 31 [:: true; true; false; false; true; false; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82244 : Store.acc 82244%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82244%num) (82246%num) (82245%num) (at_width snap 32 Logic.eq_refl) (at_width snap 33 Logic.eq_refl) zero_82246 zero_82245 (S.nodes snap _ _ (at_position 221 Logic.eq_refl))).
Qed.
Lemma zero_82243 : Store.acc 82243%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82303%num) (82243%num) (82034%num) 32 16
    7 [:: true; true; true; true; true; true; true] 6 [:: true; true; true; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 222 Logic.eq_refl)) (S.nodes snap _ _ (at_position 223 Logic.eq_refl)) instruction_low (checks 7 [:: true; true; true; true; true; true; true] 6 [:: true; true; true; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82242 : Store.acc 82242%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82242%num) (82244%num) (82243%num) (at_width snap 34 Logic.eq_refl) (at_width snap 35 Logic.eq_refl) zero_82244 zero_82243 (S.nodes snap _ _ (at_position 224 Logic.eq_refl))).
Qed.
Lemma zero_82241 : Store.acc 82241%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82302%num) (82241%num) (82034%num) 32 16
    7 [:: true; true; true; true; true; true; true] 5 [:: true; true; true; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 225 Logic.eq_refl)) (S.nodes snap _ _ (at_position 226 Logic.eq_refl)) instruction_low (checks 7 [:: true; true; true; true; true; true; true] 5 [:: true; true; true; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82240 : Store.acc 82240%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82240%num) (82242%num) (82241%num) (at_width snap 36 Logic.eq_refl) (at_width snap 37 Logic.eq_refl) zero_82242 zero_82241 (S.nodes snap _ _ (at_position 227 Logic.eq_refl))).
Qed.
Lemma zero_82239 : Store.acc 82239%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82301%num) (82239%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 6 [:: true; true; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 228 Logic.eq_refl)) (S.nodes snap _ _ (at_position 229 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 6 [:: true; true; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82238 : Store.acc 82238%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82238%num) (82240%num) (82239%num) (at_width snap 38 Logic.eq_refl) (at_width snap 39 Logic.eq_refl) zero_82240 zero_82239 (S.nodes snap _ _ (at_position 230 Logic.eq_refl))).
Qed.
Lemma zero_82237 : Store.acc 82237%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82300%num) (82237%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 14 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 231 Logic.eq_refl)) (S.nodes snap _ _ (at_position 232 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 14 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82236 : Store.acc 82236%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82236%num) (82238%num) (82237%num) (at_width snap 40 Logic.eq_refl) (at_width snap 41 Logic.eq_refl) zero_82238 zero_82237 (S.nodes snap _ _ (at_position 233 Logic.eq_refl))).
Qed.
Lemma zero_82235 : Store.acc 82235%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82299%num) (82235%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 14 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 234 Logic.eq_refl)) (S.nodes snap _ _ (at_position 235 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 14 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82234 : Store.acc 82234%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82234%num) (82236%num) (82235%num) (at_width snap 42 Logic.eq_refl) (at_width snap 43 Logic.eq_refl) zero_82236 zero_82235 (S.nodes snap _ _ (at_position 236 Logic.eq_refl))).
Qed.
Lemma zero_82233 : Store.acc 82233%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82298%num) (82233%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 237 Logic.eq_refl)) (S.nodes snap _ _ (at_position 238 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82232 : Store.acc 82232%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82232%num) (82234%num) (82233%num) (at_width snap 44 Logic.eq_refl) (at_width snap 45 Logic.eq_refl) zero_82234 zero_82233 (S.nodes snap _ _ (at_position 239 Logic.eq_refl))).
Qed.
Lemma zero_82231 : Store.acc 82231%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82297%num) (82231%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 240 Logic.eq_refl)) (S.nodes snap _ _ (at_position 241 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82230 : Store.acc 82230%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82230%num) (82232%num) (82231%num) (at_width snap 46 Logic.eq_refl) (at_width snap 47 Logic.eq_refl) zero_82232 zero_82231 (S.nodes snap _ _ (at_position 242 Logic.eq_refl))).
Qed.
Lemma zero_82229 : Store.acc 82229%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82296%num) (82229%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 243 Logic.eq_refl)) (S.nodes snap _ _ (at_position 244 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82228 : Store.acc 82228%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82228%num) (82230%num) (82229%num) (at_width snap 48 Logic.eq_refl) (at_width snap 49 Logic.eq_refl) zero_82230 zero_82229 (S.nodes snap _ _ (at_position 245 Logic.eq_refl))).
Qed.
Lemma zero_82227 : Store.acc 82227%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82295%num) (82227%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 13 [:: true; true; false; false; true; true; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 246 Logic.eq_refl)) (S.nodes snap _ _ (at_position 247 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 13 [:: true; true; false; false; true; true; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82226 : Store.acc 82226%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82226%num) (82228%num) (82227%num) (at_width snap 50 Logic.eq_refl) (at_width snap 51 Logic.eq_refl) zero_82228 zero_82227 (S.nodes snap _ _ (at_position 248 Logic.eq_refl))).
Qed.
Lemma zero_82225 : Store.acc 82225%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82294%num) (82225%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 249 Logic.eq_refl)) (S.nodes snap _ _ (at_position 250 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82224 : Store.acc 82224%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82224%num) (82226%num) (82225%num) (at_width snap 52 Logic.eq_refl) (at_width snap 53 Logic.eq_refl) zero_82226 zero_82225 (S.nodes snap _ _ (at_position 251 Logic.eq_refl))).
Qed.
Lemma zero_82223 : Store.acc 82223%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82293%num) (82223%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 252 Logic.eq_refl)) (S.nodes snap _ _ (at_position 253 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82222 : Store.acc 82222%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82222%num) (82224%num) (82223%num) (at_width snap 54 Logic.eq_refl) (at_width snap 55 Logic.eq_refl) zero_82224 zero_82223 (S.nodes snap _ _ (at_position 254 Logic.eq_refl))).
Qed.
Lemma zero_82221 : Store.acc 82221%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82292%num) (82221%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 255 Logic.eq_refl)) (S.nodes snap _ _ (at_position 256 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82220 : Store.acc 82220%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82220%num) (82222%num) (82221%num) (at_width snap 56 Logic.eq_refl) (at_width snap 57 Logic.eq_refl) zero_82222 zero_82221 (S.nodes snap _ _ (at_position 257 Logic.eq_refl))).
Qed.
Lemma zero_82219 : Store.acc 82219%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82291%num) (82219%num) (82034%num) 32 16
    7 [:: true; true; true; true; true; true; true] 7 [:: true; true; true; true; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 258 Logic.eq_refl)) (S.nodes snap _ _ (at_position 259 Logic.eq_refl)) instruction_low (checks 7 [:: true; true; true; true; true; true; true] 7 [:: true; true; true; true; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82218 : Store.acc 82218%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82218%num) (82220%num) (82219%num) (at_width snap 58 Logic.eq_refl) (at_width snap 59 Logic.eq_refl) zero_82220 zero_82219 (S.nodes snap _ _ (at_position 260 Logic.eq_refl))).
Qed.
Lemma zero_82217 : Store.acc 82217%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82290%num) (82217%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 7 [:: true; true; true; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 261 Logic.eq_refl)) (S.nodes snap _ _ (at_position 262 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 7 [:: true; true; true; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82216 : Store.acc 82216%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82216%num) (82218%num) (82217%num) (at_width snap 60 Logic.eq_refl) (at_width snap 61 Logic.eq_refl) zero_82218 zero_82217 (S.nodes snap _ _ (at_position 263 Logic.eq_refl))).
Qed.
Lemma zero_82215 : Store.acc 82215%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82289%num) (82215%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 7 [:: true; true; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 264 Logic.eq_refl)) (S.nodes snap _ _ (at_position 265 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 7 [:: true; true; false; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82214 : Store.acc 82214%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82214%num) (82216%num) (82215%num) (at_width snap 62 Logic.eq_refl) (at_width snap 63 Logic.eq_refl) zero_82216 zero_82215 (S.nodes snap _ _ (at_position 266 Logic.eq_refl))).
Qed.
Lemma zero_82213 : Store.acc 82213%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82288%num) (82213%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 13 [:: true; true; false; false; false; true; true; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 267 Logic.eq_refl)) (S.nodes snap _ _ (at_position 268 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 13 [:: true; true; false; false; false; true; true; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82212 : Store.acc 82212%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82212%num) (82214%num) (82213%num) (at_width snap 64 Logic.eq_refl) (at_width snap 65 Logic.eq_refl) zero_82214 zero_82213 (S.nodes snap _ _ (at_position 269 Logic.eq_refl))).
Qed.
Lemma zero_82211 : Store.acc 82211%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82287%num) (82211%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; true; true; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 270 Logic.eq_refl)) (S.nodes snap _ _ (at_position 271 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; true; true; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82210 : Store.acc 82210%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82210%num) (82212%num) (82211%num) (at_width snap 66 Logic.eq_refl) (at_width snap 67 Logic.eq_refl) zero_82212 zero_82211 (S.nodes snap _ _ (at_position 272 Logic.eq_refl))).
Qed.
Lemma zero_82209 : Store.acc 82209%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82286%num) (82209%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; true; true; false; false; false; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 273 Logic.eq_refl)) (S.nodes snap _ _ (at_position 274 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; true; true; false; false; false; false; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82208 : Store.acc 82208%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82208%num) (82210%num) (82209%num) (at_width snap 68 Logic.eq_refl) (at_width snap 69 Logic.eq_refl) zero_82210 zero_82209 (S.nodes snap _ _ (at_position 275 Logic.eq_refl))).
Qed.
Lemma zero_82207 : Store.acc 82207%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82285%num) (82207%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; true; true; false; false; false; false; false; true; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 276 Logic.eq_refl)) (S.nodes snap _ _ (at_position 277 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; true; true; false; false; false; false; false; true; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82206 : Store.acc 82206%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82206%num) (82208%num) (82207%num) (at_width snap 70 Logic.eq_refl) (at_width snap 71 Logic.eq_refl) zero_82208 zero_82207 (S.nodes snap _ _ (at_position 278 Logic.eq_refl))).
Qed.
Lemma zero_82205 : Store.acc 82205%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82284%num) (82205%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; true; true; false; false; false; false; false; true; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 279 Logic.eq_refl)) (S.nodes snap _ _ (at_position 280 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; true; true; false; false; false; false; false; true; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82204 : Store.acc 82204%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82204%num) (82206%num) (82205%num) (at_width snap 72 Logic.eq_refl) (at_width snap 73 Logic.eq_refl) zero_82206 zero_82205 (S.nodes snap _ _ (at_position 281 Logic.eq_refl))).
Qed.
Lemma zero_82203 : Store.acc 82203%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82283%num) (82203%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 2 [:: true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 282 Logic.eq_refl)) (S.nodes snap _ _ (at_position 283 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 2 [:: true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82202 : Store.acc 82202%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82202%num) (82204%num) (82203%num) (at_width snap 74 Logic.eq_refl) (at_width snap 75 Logic.eq_refl) zero_82204 zero_82203 (S.nodes snap _ _ (at_position 284 Logic.eq_refl))).
Qed.
Lemma zero_82201 : Store.acc 82201%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82282%num) (82201%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 13 [:: true; true; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 285 Logic.eq_refl)) (S.nodes snap _ _ (at_position 286 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 13 [:: true; true; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82200 : Store.acc 82200%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82200%num) (82202%num) (82201%num) (at_width snap 76 Logic.eq_refl) (at_width snap 77 Logic.eq_refl) zero_82202 zero_82201 (S.nodes snap _ _ (at_position 287 Logic.eq_refl))).
Qed.
Lemma zero_82199 : Store.acc 82199%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82281%num) (82199%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 288 Logic.eq_refl)) (S.nodes snap _ _ (at_position 289 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82198 : Store.acc 82198%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82198%num) (82200%num) (82199%num) (at_width snap 78 Logic.eq_refl) (at_width snap 79 Logic.eq_refl) zero_82200 zero_82199 (S.nodes snap _ _ (at_position 290 Logic.eq_refl))).
Qed.
Lemma zero_82197 : Store.acc 82197%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82280%num) (82197%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 291 Logic.eq_refl)) (S.nodes snap _ _ (at_position 292 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82196 : Store.acc 82196%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82196%num) (82198%num) (82197%num) (at_width snap 80 Logic.eq_refl) (at_width snap 81 Logic.eq_refl) zero_82198 zero_82197 (S.nodes snap _ _ (at_position 293 Logic.eq_refl))).
Qed.
Lemma zero_82195 : Store.acc 82195%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82279%num) (82195%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; false; false; false; false; false; false; false; true; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 294 Logic.eq_refl)) (S.nodes snap _ _ (at_position 295 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; false; false; false; false; false; false; false; true; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82194 : Store.acc 82194%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82194%num) (82196%num) (82195%num) (at_width snap 82 Logic.eq_refl) (at_width snap 83 Logic.eq_refl) zero_82196 zero_82195 (S.nodes snap _ _ (at_position 296 Logic.eq_refl))).
Qed.
Lemma zero_82193 : Store.acc 82193%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82278%num) (82193%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 6 [:: true; true; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 297 Logic.eq_refl)) (S.nodes snap _ _ (at_position 298 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 6 [:: true; true; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82192 : Store.acc 82192%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82192%num) (82194%num) (82193%num) (at_width snap 84 Logic.eq_refl) (at_width snap 85 Logic.eq_refl) zero_82194 zero_82193 (S.nodes snap _ _ (at_position 299 Logic.eq_refl))).
Qed.
Lemma zero_82191 : Store.acc 82191%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82277%num) (82191%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 13 [:: true; true; false; false; false; true; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 300 Logic.eq_refl)) (S.nodes snap _ _ (at_position 301 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 13 [:: true; true; false; false; false; true; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82190 : Store.acc 82190%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82190%num) (82192%num) (82191%num) (at_width snap 86 Logic.eq_refl) (at_width snap 87 Logic.eq_refl) zero_82192 zero_82191 (S.nodes snap _ _ (at_position 302 Logic.eq_refl))).
Qed.
Lemma zero_82189 : Store.acc 82189%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82276%num) (82189%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; false; true; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 303 Logic.eq_refl)) (S.nodes snap _ _ (at_position 304 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; false; true; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82188 : Store.acc 82188%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82188%num) (82190%num) (82189%num) (at_width snap 88 Logic.eq_refl) (at_width snap 89 Logic.eq_refl) zero_82190 zero_82189 (S.nodes snap _ _ (at_position 305 Logic.eq_refl))).
Qed.
Lemma zero_82187 : Store.acc 82187%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82275%num) (82187%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 4 [:: true; true; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 306 Logic.eq_refl)) (S.nodes snap _ _ (at_position 307 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 4 [:: true; true; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82186 : Store.acc 82186%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82186%num) (82188%num) (82187%num) (at_width snap 90 Logic.eq_refl) (at_width snap 91 Logic.eq_refl) zero_82188 zero_82187 (S.nodes snap _ _ (at_position 308 Logic.eq_refl))).
Qed.
Lemma zero_82185 : Store.acc 82185%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82274%num) (82185%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 7 [:: true; true; false; false; true; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 309 Logic.eq_refl)) (S.nodes snap _ _ (at_position 310 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 7 [:: true; true; false; false; true; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82184 : Store.acc 82184%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82184%num) (82186%num) (82185%num) (at_width snap 92 Logic.eq_refl) (at_width snap 93 Logic.eq_refl) zero_82186 zero_82185 (S.nodes snap _ _ (at_position 311 Logic.eq_refl))).
Qed.
Lemma zero_82183 : Store.acc 82183%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82273%num) (82183%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 21 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 312 Logic.eq_refl)) (S.nodes snap _ _ (at_position 313 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 21 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82182 : Store.acc 82182%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82182%num) (82184%num) (82183%num) (at_width snap 94 Logic.eq_refl) (at_width snap 95 Logic.eq_refl) zero_82184 zero_82183 (S.nodes snap _ _ (at_position 314 Logic.eq_refl))).
Qed.
Lemma zero_82181 : Store.acc 82181%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82272%num) (82181%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 5 [:: true; true; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 315 Logic.eq_refl)) (S.nodes snap _ _ (at_position 316 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 5 [:: true; true; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82180 : Store.acc 82180%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82180%num) (82182%num) (82181%num) (at_width snap 96 Logic.eq_refl) (at_width snap 97 Logic.eq_refl) zero_82182 zero_82181 (S.nodes snap _ _ (at_position 317 Logic.eq_refl))).
Qed.
Lemma zero_82179 : Store.acc 82179%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82271%num) (82179%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 13 [:: true; true; false; true; true; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 318 Logic.eq_refl)) (S.nodes snap _ _ (at_position 319 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 13 [:: true; true; false; true; true; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82178 : Store.acc 82178%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82178%num) (82180%num) (82179%num) (at_width snap 98 Logic.eq_refl) (at_width snap 99 Logic.eq_refl) zero_82180 zero_82179 (S.nodes snap _ _ (at_position 320 Logic.eq_refl))).
Qed.
Lemma zero_82177 : Store.acc 82177%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82270%num) (82177%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; true; true; false; false; false; false; false; false; false; true; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 321 Logic.eq_refl)) (S.nodes snap _ _ (at_position 322 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; true; true; false; false; false; false; false; false; false; true; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82176 : Store.acc 82176%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82176%num) (82178%num) (82177%num) (at_width snap 100 Logic.eq_refl) (at_width snap 101 Logic.eq_refl) zero_82178 zero_82177 (S.nodes snap _ _ (at_position 323 Logic.eq_refl))).
Qed.
Lemma zero_82175 : Store.acc 82175%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82269%num) (82175%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; true; true; false; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 324 Logic.eq_refl)) (S.nodes snap _ _ (at_position 325 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; true; true; false; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82174 : Store.acc 82174%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82174%num) (82176%num) (82175%num) (at_width snap 102 Logic.eq_refl) (at_width snap 103 Logic.eq_refl) zero_82176 zero_82175 (S.nodes snap _ _ (at_position 326 Logic.eq_refl))).
Qed.
Lemma zero_82173 : Store.acc 82173%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82268%num) (82173%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 6 [:: true; true; false; true; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 327 Logic.eq_refl)) (S.nodes snap _ _ (at_position 328 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 6 [:: true; true; false; true; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82172 : Store.acc 82172%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82172%num) (82174%num) (82173%num) (at_width snap 104 Logic.eq_refl) (at_width snap 105 Logic.eq_refl) zero_82174 zero_82173 (S.nodes snap _ _ (at_position 329 Logic.eq_refl))).
Qed.
Lemma zero_82171 : Store.acc 82171%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82267%num) (82171%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 330 Logic.eq_refl)) (S.nodes snap _ _ (at_position 331 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82170 : Store.acc 82170%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82170%num) (82172%num) (82171%num) (at_width snap 106 Logic.eq_refl) (at_width snap 107 Logic.eq_refl) zero_82172 zero_82171 (S.nodes snap _ _ (at_position 332 Logic.eq_refl))).
Qed.
Lemma zero_82169 : Store.acc 82169%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82266%num) (82169%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 13 [:: true; true; false; true; true; true; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 333 Logic.eq_refl)) (S.nodes snap _ _ (at_position 334 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 13 [:: true; true; false; true; true; true; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82168 : Store.acc 82168%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82168%num) (82170%num) (82169%num) (at_width snap 108 Logic.eq_refl) (at_width snap 109 Logic.eq_refl) zero_82170 zero_82169 (S.nodes snap _ _ (at_position 335 Logic.eq_refl))).
Qed.
Lemma zero_82167 : Store.acc 82167%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82265%num) (82167%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; true; true; true; false; false; false; false; false; false; true; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 336 Logic.eq_refl)) (S.nodes snap _ _ (at_position 337 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 15 [:: true; true; false; true; true; true; false; false; false; false; false; false; true; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82166 : Store.acc 82166%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82166%num) (82168%num) (82167%num) (at_width snap 110 Logic.eq_refl) (at_width snap 111 Logic.eq_refl) zero_82168 zero_82167 (S.nodes snap _ _ (at_position 338 Logic.eq_refl))).
Qed.
Lemma zero_82165 : Store.acc 82165%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82264%num) (82165%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; true; true; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 339 Logic.eq_refl)) (S.nodes snap _ _ (at_position 340 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 31 [:: true; true; false; true; true; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82164 : Store.acc 82164%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82164%num) (82166%num) (82165%num) (at_width snap 112 Logic.eq_refl) (at_width snap 113 Logic.eq_refl) zero_82166 zero_82165 (S.nodes snap _ _ (at_position 341 Logic.eq_refl))).
Qed.
Lemma zero_82163 : Store.acc 82163%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82263%num) (82163%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 342 Logic.eq_refl)) (S.nodes snap _ _ (at_position 343 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 15 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82162 : Store.acc 82162%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82162%num) (82164%num) (82163%num) (at_width snap 114 Logic.eq_refl) (at_width snap 115 Logic.eq_refl) zero_82164 zero_82163 (S.nodes snap _ _ (at_position 344 Logic.eq_refl))).
Qed.
Lemma zero_82161 : Store.acc 82161%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82262%num) (82161%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 345 Logic.eq_refl)) (S.nodes snap _ _ (at_position 346 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82160 : Store.acc 82160%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82160%num) (82162%num) (82161%num) (at_width snap 116 Logic.eq_refl) (at_width snap 117 Logic.eq_refl) zero_82162 zero_82161 (S.nodes snap _ _ (at_position 347 Logic.eq_refl))).
Qed.
Lemma zero_82159 : Store.acc 82159%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82261%num) (82159%num) (82034%num) 32 16
    15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; false; true; false; false; false; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 348 Logic.eq_refl)) (S.nodes snap _ _ (at_position 349 Logic.eq_refl)) instruction_low (checks 15 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true] 14 [:: true; true; false; false; false; true; false; false; false; false; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82157 : Store.acc 82157%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82157%num) (82160%num) (82159%num) (at_width snap 118 Logic.eq_refl) (at_width snap 119 Logic.eq_refl) zero_82160 zero_82159 (S.nodes snap _ _ (at_position 350 Logic.eq_refl))).
Qed.
Lemma zero_82152 : Store.acc 82152%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82152%num) (82158%num) (82157%num) (at_width snap 120 Logic.eq_refl) (at_width snap 121 Logic.eq_refl) zero_82158 zero_82157 (S.nodes snap _ _ (at_position 351 Logic.eq_refl))).
Qed.
Lemma zero_82154 : Store.acc 82154%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82156%num) (82154%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 29 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 352 Logic.eq_refl)) (S.nodes snap _ _ (at_position 353 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 29 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82153 : Store.acc 82153%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82155%num) (82153%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 30 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 354 Logic.eq_refl)) (S.nodes snap _ _ (at_position 355 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 30 [:: true; true; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82151 : Store.acc 82151%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82151%num) (82154%num) (82153%num) (at_width snap 122 Logic.eq_refl) (at_width snap 123 Logic.eq_refl) zero_82154 zero_82153 (S.nodes snap _ _ (at_position 356 Logic.eq_refl))).
Qed.
Lemma zero_82113 : Store.acc 82113%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82113%num) (82152%num) (82151%num) (at_width snap 124 Logic.eq_refl) (at_width snap 125 Logic.eq_refl) zero_82152 zero_82151 (S.nodes snap _ _ (at_position 357 Logic.eq_refl))).
Qed.
Lemma zero_82137 : Store.acc 82137%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82150%num) (82137%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 358 Logic.eq_refl)) (S.nodes snap _ _ (at_position 359 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82136 : Store.acc 82136%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82149%num) (82136%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 360 Logic.eq_refl)) (S.nodes snap _ _ (at_position 361 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82135 : Store.acc 82135%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82135%num) (82137%num) (82136%num) (at_width snap 126 Logic.eq_refl) (at_width snap 127 Logic.eq_refl) zero_82137 zero_82136 (S.nodes snap _ _ (at_position 362 Logic.eq_refl))).
Qed.
Lemma zero_82134 : Store.acc 82134%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82148%num) (82134%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 363 Logic.eq_refl)) (S.nodes snap _ _ (at_position 364 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82133 : Store.acc 82133%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82133%num) (82135%num) (82134%num) (at_width snap 128 Logic.eq_refl) (at_width snap 129 Logic.eq_refl) zero_82135 zero_82134 (S.nodes snap _ _ (at_position 365 Logic.eq_refl))).
Qed.
Lemma zero_82132 : Store.acc 82132%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82147%num) (82132%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 366 Logic.eq_refl)) (S.nodes snap _ _ (at_position 367 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82131 : Store.acc 82131%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82131%num) (82133%num) (82132%num) (at_width snap 130 Logic.eq_refl) (at_width snap 131 Logic.eq_refl) zero_82133 zero_82132 (S.nodes snap _ _ (at_position 368 Logic.eq_refl))).
Qed.
Lemma zero_82130 : Store.acc 82130%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82146%num) (82130%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 369 Logic.eq_refl)) (S.nodes snap _ _ (at_position 370 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82129 : Store.acc 82129%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82129%num) (82131%num) (82130%num) (at_width snap 132 Logic.eq_refl) (at_width snap 133 Logic.eq_refl) zero_82131 zero_82130 (S.nodes snap _ _ (at_position 371 Logic.eq_refl))).
Qed.
Lemma zero_82128 : Store.acc 82128%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82145%num) (82128%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 372 Logic.eq_refl)) (S.nodes snap _ _ (at_position 373 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82127 : Store.acc 82127%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82127%num) (82129%num) (82128%num) (at_width snap 134 Logic.eq_refl) (at_width snap 135 Logic.eq_refl) zero_82129 zero_82128 (S.nodes snap _ _ (at_position 374 Logic.eq_refl))).
Qed.
Lemma zero_82126 : Store.acc 82126%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82144%num) (82126%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 375 Logic.eq_refl)) (S.nodes snap _ _ (at_position 376 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82125 : Store.acc 82125%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82125%num) (82127%num) (82126%num) (at_width snap 136 Logic.eq_refl) (at_width snap 137 Logic.eq_refl) zero_82127 zero_82126 (S.nodes snap _ _ (at_position 377 Logic.eq_refl))).
Qed.
Lemma zero_82124 : Store.acc 82124%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82143%num) (82124%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 378 Logic.eq_refl)) (S.nodes snap _ _ (at_position 379 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; false; true; true; false; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82123 : Store.acc 82123%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82123%num) (82125%num) (82124%num) (at_width snap 138 Logic.eq_refl) (at_width snap 139 Logic.eq_refl) zero_82125 zero_82124 (S.nodes snap _ _ (at_position 380 Logic.eq_refl))).
Qed.
Lemma zero_82122 : Store.acc 82122%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82142%num) (82122%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 381 Logic.eq_refl)) (S.nodes snap _ _ (at_position 382 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82121 : Store.acc 82121%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82121%num) (82123%num) (82122%num) (at_width snap 140 Logic.eq_refl) (at_width snap 141 Logic.eq_refl) zero_82123 zero_82122 (S.nodes snap _ _ (at_position 383 Logic.eq_refl))).
Qed.
Lemma zero_82120 : Store.acc 82120%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82141%num) (82120%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 384 Logic.eq_refl)) (S.nodes snap _ _ (at_position 385 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82119 : Store.acc 82119%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82119%num) (82121%num) (82120%num) (at_width snap 142 Logic.eq_refl) (at_width snap 143 Logic.eq_refl) zero_82121 zero_82120 (S.nodes snap _ _ (at_position 386 Logic.eq_refl))).
Qed.
Lemma zero_82118 : Store.acc 82118%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82140%num) (82118%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 387 Logic.eq_refl)) (S.nodes snap _ _ (at_position 388 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82117 : Store.acc 82117%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82117%num) (82119%num) (82118%num) (at_width snap 144 Logic.eq_refl) (at_width snap 145 Logic.eq_refl) zero_82119 zero_82118 (S.nodes snap _ _ (at_position 389 Logic.eq_refl))).
Qed.
Lemma zero_82116 : Store.acc 82116%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82139%num) (82116%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 390 Logic.eq_refl)) (S.nodes snap _ _ (at_position 391 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82115 : Store.acc 82115%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82115%num) (82117%num) (82116%num) (at_width snap 146 Logic.eq_refl) (at_width snap 147 Logic.eq_refl) zero_82117 zero_82116 (S.nodes snap _ _ (at_position 392 Logic.eq_refl))).
Qed.
Lemma zero_82114 : Store.acc 82114%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82138%num) (82114%num) (82034%num) 32 16
    32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 393 Logic.eq_refl)) (S.nodes snap _ _ (at_position 394 Logic.eq_refl)) instruction_low (checks 32 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true; true; true; true] 26 [:: true; true; false; true; true; true; false; false; false; false; false; false; true; true; true; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82112 : Store.acc 82112%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82112%num) (82115%num) (82114%num) (at_width snap 148 Logic.eq_refl) (at_width snap 149 Logic.eq_refl) zero_82115 zero_82114 (S.nodes snap _ _ (at_position 395 Logic.eq_refl))).
Qed.
Lemma zero_81966 : Store.acc 81966%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81966%num) (82113%num) (82112%num) (at_width snap 150 Logic.eq_refl) (at_width snap 151 Logic.eq_refl) zero_82113 zero_82112 (S.nodes snap _ _ (at_position 396 Logic.eq_refl))).
Qed.
Lemma zero_82109 : Store.acc 82109%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82111%num) (82109%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 397 Logic.eq_refl)) (S.nodes snap _ _ (at_position 398 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82032 : Store.acc 82032%num s = [::false].
Proof.
 exact (and_zero choices phase [::] te s (82032%num) (82109%num) (82108%num) (at_width snap 152 Logic.eq_refl) (at_width snap 153 Logic.eq_refl) (or_introl zero_82109) (S.nodes snap _ _ (at_position 401 Logic.eq_refl))).
Qed.
Lemma zero_82031 : Store.acc 82031%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82107%num) (82031%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 402 Logic.eq_refl)) (S.nodes snap _ _ (at_position 403 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82030 : Store.acc 82030%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82030%num) (82032%num) (82031%num) (at_width snap 154 Logic.eq_refl) (at_width snap 155 Logic.eq_refl) zero_82032 zero_82031 (S.nodes snap _ _ (at_position 404 Logic.eq_refl))).
Qed.
Lemma zero_82029 : Store.acc 82029%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82106%num) (82029%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 405 Logic.eq_refl)) (S.nodes snap _ _ (at_position 406 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82028 : Store.acc 82028%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82028%num) (82030%num) (82029%num) (at_width snap 156 Logic.eq_refl) (at_width snap 157 Logic.eq_refl) zero_82030 zero_82029 (S.nodes snap _ _ (at_position 407 Logic.eq_refl))).
Qed.
Lemma zero_82027 : Store.acc 82027%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82105%num) (82027%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 408 Logic.eq_refl)) (S.nodes snap _ _ (at_position 409 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82026 : Store.acc 82026%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82026%num) (82028%num) (82027%num) (at_width snap 158 Logic.eq_refl) (at_width snap 159 Logic.eq_refl) zero_82028 zero_82027 (S.nodes snap _ _ (at_position 410 Logic.eq_refl))).
Qed.
Lemma zero_82025 : Store.acc 82025%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82104%num) (82025%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 411 Logic.eq_refl)) (S.nodes snap _ _ (at_position 412 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82024 : Store.acc 82024%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82024%num) (82026%num) (82025%num) (at_width snap 160 Logic.eq_refl) (at_width snap 161 Logic.eq_refl) zero_82026 zero_82025 (S.nodes snap _ _ (at_position 413 Logic.eq_refl))).
Qed.
Lemma zero_82023 : Store.acc 82023%num s = [::false].
Proof.
 exact (and_false_literal choices phase [::] te s (82023%num) (82102%num) (at_width snap 162 Logic.eq_refl) (S.nodes snap _ _ (at_position 416 Logic.eq_refl))).
Qed.
Lemma zero_82022 : Store.acc 82022%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82022%num) (82024%num) (82023%num) (at_width snap 163 Logic.eq_refl) (at_width snap 164 Logic.eq_refl) zero_82024 zero_82023 (S.nodes snap _ _ (at_position 417 Logic.eq_refl))).
Qed.
Lemma zero_82099 : Store.acc 82099%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82101%num) (82099%num) (82034%num) 32 16
    16 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 418 Logic.eq_refl)) (S.nodes snap _ _ (at_position 419 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82021 : Store.acc 82021%num s = [::false].
Proof.
 exact (and_zero choices phase [::] te s (82021%num) (82099%num) (82098%num) (at_width snap 165 Logic.eq_refl) (at_width snap 166 Logic.eq_refl) (or_introl zero_82099) (S.nodes snap _ _ (at_position 422 Logic.eq_refl))).
Qed.
Lemma zero_82020 : Store.acc 82020%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82020%num) (82022%num) (82021%num) (at_width snap 167 Logic.eq_refl) (at_width snap 168 Logic.eq_refl) zero_82022 zero_82021 (S.nodes snap _ _ (at_position 423 Logic.eq_refl))).
Qed.
Lemma zero_82095 : Store.acc 82095%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82097%num) (82095%num) (82034%num) 32 16
    16 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 424 Logic.eq_refl)) (S.nodes snap _ _ (at_position 425 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; true; true; true; true; true; false; false; false; false; false; true; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82019 : Store.acc 82019%num s = [::false].
Proof.
 exact (and_zero choices phase [::] te s (82019%num) (82095%num) (82094%num) (at_width snap 169 Logic.eq_refl) (at_width snap 170 Logic.eq_refl) (or_introl zero_82095) (S.nodes snap _ _ (at_position 428 Logic.eq_refl))).
Qed.
Lemma zero_82018 : Store.acc 82018%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82018%num) (82020%num) (82019%num) (at_width snap 171 Logic.eq_refl) (at_width snap 172 Logic.eq_refl) zero_82020 zero_82019 (S.nodes snap _ _ (at_position 429 Logic.eq_refl))).
Qed.
Lemma zero_82017 : Store.acc 82017%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82093%num) (82017%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 430 Logic.eq_refl)) (S.nodes snap _ _ (at_position 431 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82016 : Store.acc 82016%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82016%num) (82018%num) (82017%num) (at_width snap 173 Logic.eq_refl) (at_width snap 174 Logic.eq_refl) zero_82018 zero_82017 (S.nodes snap _ _ (at_position 432 Logic.eq_refl))).
Qed.
Lemma zero_82015 : Store.acc 82015%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82092%num) (82015%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 433 Logic.eq_refl)) (S.nodes snap _ _ (at_position 434 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82014 : Store.acc 82014%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82014%num) (82016%num) (82015%num) (at_width snap 175 Logic.eq_refl) (at_width snap 176 Logic.eq_refl) zero_82016 zero_82015 (S.nodes snap _ _ (at_position 435 Logic.eq_refl))).
Qed.
Lemma zero_82013 : Store.acc 82013%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82091%num) (82013%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 436 Logic.eq_refl)) (S.nodes snap _ _ (at_position 437 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82012 : Store.acc 82012%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82012%num) (82014%num) (82013%num) (at_width snap 177 Logic.eq_refl) (at_width snap 178 Logic.eq_refl) zero_82014 zero_82013 (S.nodes snap _ _ (at_position 438 Logic.eq_refl))).
Qed.
Lemma zero_82083 : Store.acc 82083%num s = [::false] \/ Store.acc 82082%num s=[::false].
Proof.
 case:(choose 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] false _ Reserved Logic.eq_refl)=>Eq;last exact (or_intror (proj2 (B Eq))).
 left. exact (actual_masked_mismatch_low choices phase [::] te s (82090%num) (82083%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 439 Logic.eq_refl)) (S.nodes snap _ _ (at_position 440 Logic.eq_refl)) instruction_low Eq).
Qed.
Lemma zero_82011 : Store.acc 82011%num s = [::false].
Proof.
 exact (and_zero choices phase [::] te s (82011%num) (82083%num) (82082%num) (at_width snap 179 Logic.eq_refl) (at_width snap 180 Logic.eq_refl) zero_82083 (S.nodes snap _ _ (at_position 448 Logic.eq_refl))).
Qed.
Lemma zero_82010 : Store.acc 82010%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82010%num) (82012%num) (82011%num) (at_width snap 181 Logic.eq_refl) (at_width snap 182 Logic.eq_refl) zero_82012 zero_82011 (S.nodes snap _ _ (at_position 449 Logic.eq_refl))).
Qed.
Lemma zero_82079 : Store.acc 82079%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82081%num) (82079%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 1 [:: true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 450 Logic.eq_refl)) (S.nodes snap _ _ (at_position 451 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 1 [:: true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82009 : Store.acc 82009%num s = [::false].
Proof.
 exact (and_zero choices phase [::] te s (82009%num) (82079%num) (82078%num) (at_width snap 183 Logic.eq_refl) (at_width snap 184 Logic.eq_refl) (or_introl zero_82079) (S.nodes snap _ _ (at_position 454 Logic.eq_refl))).
Qed.
Lemma zero_82008 : Store.acc 82008%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82008%num) (82010%num) (82009%num) (at_width snap 185 Logic.eq_refl) (at_width snap 186 Logic.eq_refl) zero_82010 zero_82009 (S.nodes snap _ _ (at_position 455 Logic.eq_refl))).
Qed.
Lemma zero_82073 : Store.acc 82073%num s = [::false] \/ Store.acc 82072%num s=[::false].
Proof.
 case:(choose 16 [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] 15 [:: true; false; false; false; false; false; false; false; true; false; false; false; false; true; true] false _ Reserved Logic.eq_refl)=>Eq;last exact (or_intror (proj1 (B Eq))).
 left. exact (actual_masked_mismatch_low choices phase [::] te s (82077%num) (82073%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] 15 [:: true; false; false; false; false; false; false; false; true; false; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 456 Logic.eq_refl)) (S.nodes snap _ _ (at_position 457 Logic.eq_refl)) instruction_low Eq).
Qed.
Lemma zero_82007 : Store.acc 82007%num s = [::false].
Proof.
 exact (and_zero choices phase [::] te s (82007%num) (82073%num) (82072%num) (at_width snap 187 Logic.eq_refl) (at_width snap 188 Logic.eq_refl) zero_82073 (S.nodes snap _ _ (at_position 462 Logic.eq_refl))).
Qed.
Lemma zero_82006 : Store.acc 82006%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82006%num) (82008%num) (82007%num) (at_width snap 189 Logic.eq_refl) (at_width snap 190 Logic.eq_refl) zero_82008 zero_82007 (S.nodes snap _ _ (at_position 463 Logic.eq_refl))).
Qed.
Lemma zero_82069 : Store.acc 82069%num s = [::false] \/ Store.acc 82068%num s=[::false].
Proof.
 case:(choose 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 1 [:: false] true _ Reserved Logic.eq_refl)=>Eq;last exact (or_intror (A Eq)).
 left. exact (actual_masked_mismatch_low choices phase [::] te s (82071%num) (82069%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 1 [:: false] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 464 Logic.eq_refl)) (S.nodes snap _ _ (at_position 465 Logic.eq_refl)) instruction_low Eq).
Qed.
Lemma zero_82005 : Store.acc 82005%num s = [::false].
Proof.
 exact (and_zero choices phase [::] te s (82005%num) (82069%num) (82068%num) (at_width snap 191 Logic.eq_refl) (at_width snap 192 Logic.eq_refl) zero_82069 (S.nodes snap _ _ (at_position 468 Logic.eq_refl))).
Qed.
Lemma zero_82004 : Store.acc 82004%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82004%num) (82006%num) (82005%num) (at_width snap 193 Logic.eq_refl) (at_width snap 194 Logic.eq_refl) zero_82006 zero_82005 (S.nodes snap _ _ (at_position 469 Logic.eq_refl))).
Qed.
Lemma zero_82066 : Store.acc 82066%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82067%num) (82066%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 2 [:: false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 470 Logic.eq_refl)) (S.nodes snap _ _ (at_position 471 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 2 [:: false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82003 : Store.acc 82003%num s = [::false].
Proof.
 have [_ Val]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (at_position 472 Logic.eq_refl)) Logic.eq_refl.
 change (Store.acc 82003%num s = C.fit (L.type_of_fexpr (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 82066%num) (@Econst VarOrder.T (Fuint 1) [::true])) te)
    (C.value (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 82066%num) (@Econst VarOrder.T (Fuint 1) [::true])) s te)) in Val.
 have W:TE.vtyp 82066%num te = Fuint 1 := (at_width snap 195 Logic.eq_refl).
 rewrite value_binary value_literal value_ref zero_82066 in Val. cbn [L.type_of_fexpr] in Val. rewrite W in Val. exact Val.
Qed.
Lemma zero_82002 : Store.acc 82002%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82002%num) (82004%num) (82003%num) (at_width snap 196 Logic.eq_refl) (at_width snap 197 Logic.eq_refl) zero_82004 zero_82003 (S.nodes snap _ _ (at_position 473 Logic.eq_refl))).
Qed.
Lemma zero_82064 : Store.acc 82064%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82065%num) (82064%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 474 Logic.eq_refl)) (S.nodes snap _ _ (at_position 475 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_82001 : Store.acc 82001%num s = [::false].
Proof.
 have [_ Val]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (at_position 476 Logic.eq_refl)) Logic.eq_refl.
 change (Store.acc 82001%num s = C.fit (L.type_of_fexpr (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 82064%num) (@Econst VarOrder.T (Fuint 1) [::true])) te)
    (C.value (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 82064%num) (@Econst VarOrder.T (Fuint 1) [::true])) s te)) in Val.
 have W:TE.vtyp 82064%num te = Fuint 1 := (at_width snap 198 Logic.eq_refl).
 rewrite value_binary value_literal value_ref zero_82064 in Val. cbn [L.type_of_fexpr] in Val. rewrite W in Val. exact Val.
Qed.
Lemma zero_82000 : Store.acc 82000%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (82000%num) (82002%num) (82001%num) (at_width snap 199 Logic.eq_refl) (at_width snap 200 Logic.eq_refl) zero_82002 zero_82001 (S.nodes snap _ _ (at_position 477 Logic.eq_refl))).
Qed.
Lemma zero_82062 : Store.acc 82062%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82063%num) (82062%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; true; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 478 Logic.eq_refl)) (S.nodes snap _ _ (at_position 479 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; true; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_81999 : Store.acc 81999%num s = [::false].
Proof.
 have [_ Val]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (at_position 480 Logic.eq_refl)) Logic.eq_refl.
 change (Store.acc 81999%num s = C.fit (L.type_of_fexpr (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 82062%num) (@Econst VarOrder.T (Fuint 1) [::true])) te)
    (C.value (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T 82062%num) (@Econst VarOrder.T (Fuint 1) [::true])) s te)) in Val.
 have W:TE.vtyp 82062%num te = Fuint 1 := (at_width snap 201 Logic.eq_refl).
 rewrite value_binary value_literal value_ref zero_82062 in Val. cbn [L.type_of_fexpr] in Val. rewrite W in Val. exact Val.
Qed.
Lemma zero_81998 : Store.acc 81998%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81998%num) (82000%num) (81999%num) (at_width snap 202 Logic.eq_refl) (at_width snap 203 Logic.eq_refl) zero_82000 zero_81999 (S.nodes snap _ _ (at_position 481 Logic.eq_refl))).
Qed.
Lemma zero_81997 : Store.acc 81997%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82061%num) (81997%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; true; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 482 Logic.eq_refl)) (S.nodes snap _ _ (at_position 483 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; true; true; false; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; false; true; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_81996 : Store.acc 81996%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81996%num) (81998%num) (81997%num) (at_width snap 204 Logic.eq_refl) (at_width snap 205 Logic.eq_refl) zero_81998 zero_81997 (S.nodes snap _ _ (at_position 484 Logic.eq_refl))).
Qed.
Lemma zero_82058 : Store.acc 82058%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82060%num) (82058%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 485 Logic.eq_refl)) (S.nodes snap _ _ (at_position 486 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_81995 : Store.acc 81995%num s = [::false].
Proof.
 exact (and_zero choices phase [::] te s (81995%num) (82058%num) (82057%num) (at_width snap 206 Logic.eq_refl) (at_width snap 207 Logic.eq_refl) (or_introl zero_82058) (S.nodes snap _ _ (at_position 489 Logic.eq_refl))).
Qed.
Lemma zero_81994 : Store.acc 81994%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81994%num) (81996%num) (81995%num) (at_width snap 208 Logic.eq_refl) (at_width snap 209 Logic.eq_refl) zero_81996 zero_81995 (S.nodes snap _ _ (at_position 490 Logic.eq_refl))).
Qed.
Lemma zero_82054 : Store.acc 82054%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82056%num) (82054%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 491 Logic.eq_refl)) (S.nodes snap _ _ (at_position 492 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; true; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_81993 : Store.acc 81993%num s = [::false].
Proof.
 exact (and_zero choices phase [::] te s (81993%num) (82054%num) (82053%num) (at_width snap 210 Logic.eq_refl) (at_width snap 211 Logic.eq_refl) (or_introl zero_82054) (S.nodes snap _ _ (at_position 495 Logic.eq_refl))).
Qed.
Lemma zero_81992 : Store.acc 81992%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81992%num) (81994%num) (81993%num) (at_width snap 212 Logic.eq_refl) (at_width snap 213 Logic.eq_refl) zero_81994 zero_81993 (S.nodes snap _ _ (at_position 496 Logic.eq_refl))).
Qed.
Lemma zero_81991 : Store.acc 81991%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82052%num) (81991%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; true; true; false; false; false; true; true; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 497 Logic.eq_refl)) (S.nodes snap _ _ (at_position 498 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; true; true; false; false; false; true; true; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_81990 : Store.acc 81990%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81990%num) (81992%num) (81991%num) (at_width snap 214 Logic.eq_refl) (at_width snap 215 Logic.eq_refl) zero_81992 zero_81991 (S.nodes snap _ _ (at_position 499 Logic.eq_refl))).
Qed.
Lemma zero_81989 : Store.acc 81989%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82051%num) (81989%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; false; true; false; false; false; true; true; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 500 Logic.eq_refl)) (S.nodes snap _ _ (at_position 501 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; false; true; false; false; false; true; true; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_81988 : Store.acc 81988%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81988%num) (81990%num) (81989%num) (at_width snap 216 Logic.eq_refl) (at_width snap 217 Logic.eq_refl) zero_81990 zero_81989 (S.nodes snap _ _ (at_position 502 Logic.eq_refl))).
Qed.
Lemma zero_81987 : Store.acc 81987%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82050%num) (81987%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; true; false; false; false; false; true; true; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 503 Logic.eq_refl)) (S.nodes snap _ _ (at_position 504 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; true; false; false; false; false; true; true; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_81986 : Store.acc 81986%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81986%num) (81988%num) (81987%num) (at_width snap 218 Logic.eq_refl) (at_width snap 219 Logic.eq_refl) zero_81988 zero_81987 (S.nodes snap _ _ (at_position 505 Logic.eq_refl))).
Qed.
Lemma zero_81985 : Store.acc 81985%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82049%num) (81985%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; true; true; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 506 Logic.eq_refl)) (S.nodes snap _ _ (at_position 507 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; true; true; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_81984 : Store.acc 81984%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81984%num) (81986%num) (81985%num) (at_width snap 220 Logic.eq_refl) (at_width snap 221 Logic.eq_refl) zero_81986 zero_81985 (S.nodes snap _ _ (at_position 508 Logic.eq_refl))).
Qed.
Lemma zero_81983 : Store.acc 81983%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82048%num) (81983%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] 1 [:: true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 509 Logic.eq_refl)) (S.nodes snap _ _ (at_position 510 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; true; true; true; true; true; false; true; true; true] 1 [:: true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_81982 : Store.acc 81982%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81982%num) (81984%num) (81983%num) (at_width snap 222 Logic.eq_refl) (at_width snap 223 Logic.eq_refl) zero_81984 zero_81983 (S.nodes snap _ _ (at_position 511 Logic.eq_refl))).
Qed.
Lemma zero_81981 : Store.acc 81981%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82047%num) (81981%num) (82034%num) 32 16
    16 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 512 Logic.eq_refl)) (S.nodes snap _ _ (at_position 513 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; true; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_81980 : Store.acc 81980%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81980%num) (81982%num) (81981%num) (at_width snap 224 Logic.eq_refl) (at_width snap 225 Logic.eq_refl) zero_81982 zero_81981 (S.nodes snap _ _ (at_position 514 Logic.eq_refl))).
Qed.
Lemma zero_82044 : Store.acc 82044%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82046%num) (82044%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 515 Logic.eq_refl)) (S.nodes snap _ _ (at_position 516 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_81979 : Store.acc 81979%num s = [::false].
Proof.
 exact (and_zero choices phase [::] te s (81979%num) (82044%num) (82043%num) (at_width snap 226 Logic.eq_refl) (at_width snap 227 Logic.eq_refl) (or_introl zero_82044) (S.nodes snap _ _ (at_position 519 Logic.eq_refl))).
Qed.
Lemma zero_81978 : Store.acc 81978%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81978%num) (81980%num) (81979%num) (at_width snap 228 Logic.eq_refl) (at_width snap 229 Logic.eq_refl) zero_81980 zero_81979 (S.nodes snap _ _ (at_position 520 Logic.eq_refl))).
Qed.
Lemma zero_81977 : Store.acc 81977%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82042%num) (81977%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 521 Logic.eq_refl)) (S.nodes snap _ _ (at_position 522 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: false; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_81976 : Store.acc 81976%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81976%num) (81978%num) (81977%num) (at_width snap 230 Logic.eq_refl) (at_width snap 231 Logic.eq_refl) zero_81978 zero_81977 (S.nodes snap _ _ (at_position 523 Logic.eq_refl))).
Qed.
Lemma zero_81975 : Store.acc 81975%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82041%num) (81975%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 524 Logic.eq_refl)) (S.nodes snap _ _ (at_position 525 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 15 [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_81974 : Store.acc 81974%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81974%num) (81976%num) (81975%num) (at_width snap 232 Logic.eq_refl) (at_width snap 233 Logic.eq_refl) zero_81976 zero_81975 (S.nodes snap _ _ (at_position 526 Logic.eq_refl))).
Qed.
Lemma zero_81973 : Store.acc 81973%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82040%num) (81973%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 527 Logic.eq_refl)) (S.nodes snap _ _ (at_position 528 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 16 [:: false; false; false; false; false; false; false; false; false; false; false; false; false; true; true; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_81972 : Store.acc 81972%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81972%num) (81974%num) (81973%num) (at_width snap 234 Logic.eq_refl) (at_width snap 235 Logic.eq_refl) zero_81974 zero_81973 (S.nodes snap _ _ (at_position 529 Logic.eq_refl))).
Qed.
Lemma zero_82037 : Store.acc 82037%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82039%num) (82037%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 14 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 530 Logic.eq_refl)) (S.nodes snap _ _ (at_position 531 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; false; false; false; false; false; false; false; false; true; true; true] 14 [:: true; false; false; false; false; false; false; false; false; false; false; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_81971 : Store.acc 81971%num s = [::false].
Proof.
 exact (and_zero choices phase [::] te s (81971%num) (82037%num) (82036%num) (at_width snap 236 Logic.eq_refl) (at_width snap 237 Logic.eq_refl) (or_introl zero_82037) (S.nodes snap _ _ (at_position 534 Logic.eq_refl))).
Qed.
Lemma zero_81970 : Store.acc 81970%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81970%num) (81972%num) (81971%num) (at_width snap 238 Logic.eq_refl) (at_width snap 239 Logic.eq_refl) zero_81972 zero_81971 (S.nodes snap _ _ (at_position 535 Logic.eq_refl))).
Qed.
Lemma zero_81969 : Store.acc 81969%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82035%num) (81969%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; true; false; false; false; false; true; true; true; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 536 Logic.eq_refl)) (S.nodes snap _ _ (at_position 537 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; true; false; false; false; false; true; true; true; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_81968 : Store.acc 81968%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81968%num) (81970%num) (81969%num) (at_width snap 240 Logic.eq_refl) (at_width snap 241 Logic.eq_refl) zero_81970 zero_81969 (S.nodes snap _ _ (at_position 538 Logic.eq_refl))).
Qed.
Lemma zero_81967 : Store.acc 81967%num s = [::false].
Proof.
 exact (actual_masked_mismatch_low choices phase [::] te s (82033%num) (81967%num) (82034%num) 32 16
    16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; true; true; true; false; false; true] word
    Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl
    (at_width snap 1 Logic.eq_refl) (S.nodes snap _ _ (at_position 539 Logic.eq_refl)) (S.nodes snap _ _ (at_position 540 Logic.eq_refl)) instruction_low (checks 16 [:: true; true; false; false; false; true; true; false; false; false; true; true; true; true; true; true] 16 [:: true; false; false; false; false; false; false; false; false; false; true; true; true; false; false; true] _ Reserved Logic.eq_refl)).
Qed.
Lemma zero_81965 : Store.acc 81965%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81965%num) (81968%num) (81967%num) (at_width snap 242 Logic.eq_refl) (at_width snap 243 Logic.eq_refl) zero_81968 zero_81967 (S.nodes snap _ _ (at_position 541 Logic.eq_refl))).
Qed.
Lemma zero_81439 : Store.acc 81439%num s = [::false].
Proof.
 exact (or_zero choices phase [::] te s (81439%num) (81966%num) (81965%num) (at_width snap 244 Logic.eq_refl) (at_width snap 245 Logic.eq_refl) zero_81966 zero_81965 (S.nodes snap _ _ (at_position 542 Logic.eq_refl))).
Qed.
End Runtime.
Print Assumptions zero_81439.
End RFJointReservedRows.
