From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import DUTFrontendOpcodeBindings DUTFrontendOpcodeTypes OpcodeWordProjection DecoderMaskMismatchProjection BooleanNodeZero ActualRegisterLane ParameterizedRFTransitionCone.
From NutProof Require Import DUTFrontendOpcodeMasks0 DUTFrontendOpcodeMasks1 DUTFrontendOpcodeMasks2.
Module DUTFrontendAssumeOpcode.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module B := DUTFrontendOpcodeBindings.DUTFrontendOpcodeBindings.
Module T := DUTFrontendOpcodeTypes.DUTFrontendOpcodeTypes.
Module L := ActualRegisterLane.ActualRegisterLane.
Section Actual.
Context {choices phase previous inputs states} (view:V.edge_view choices phase previous inputs states).
Local Opaque LoCircuit.LoCircuit.type_env TE.vtyp.
Hypothesis Opcode : low 7(Store.acc 47213%num (L.lane_store view))=from_nat 7 47.
Lemma zero_47139 : Store.acc 47139%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47139%num 47141%num 47140%num (T.node_type_by_index choices phase previous inputs states view 34 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 35 Logic.eq_refl) (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47141 view Opcode) (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47140 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 36 Logic.eq_refl))).
Qed.
Lemma zero_47130 : Store.acc 47130%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47130%num 47139%num 47138%num (T.node_type_by_index choices phase previous inputs states view 36 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 37 Logic.eq_refl) zero_47139 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47138 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 38 Logic.eq_refl))).
Qed.
Lemma zero_47132 : Store.acc 47132%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47132%num 47134%num 47133%num (T.node_type_by_index choices phase previous inputs states view 39 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 40 Logic.eq_refl) (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47134 view Opcode) (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47133 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 41 Logic.eq_refl))).
Qed.
Lemma zero_47129 : Store.acc 47129%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47129%num 47132%num 47131%num (T.node_type_by_index choices phase previous inputs states view 41 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 42 Logic.eq_refl) zero_47132 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47131 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 43 Logic.eq_refl))).
Qed.
Lemma zero_47127 : Store.acc 47127%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47127%num 47130%num 47129%num (T.node_type_by_index choices phase previous inputs states view 38 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 43 Logic.eq_refl) zero_47130 zero_47129 (V.view_nodes view _ _ (B.statement_by_index 44 Logic.eq_refl))).
Qed.
Lemma zero_46972 : Store.acc 46972%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] (V.view_types view) (L.lane_store view) 46972%num 47128%num 47127%num (T.node_type_by_index choices phase previous inputs states view 33 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 44 Logic.eq_refl) (or_intror zero_47127) (V.view_nodes view _ _ (B.statement_by_index 45 Logic.eq_refl))).
Qed.
Lemma zero_47072 : Store.acc 47072%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47072%num 47074%num 47073%num (T.node_type_by_index choices phase previous inputs states view 46 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 47 Logic.eq_refl) (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47074 view Opcode) (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47073 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 48 Logic.eq_refl))).
Qed.
Lemma zero_47070 : Store.acc 47070%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47070%num 47072%num 47071%num (T.node_type_by_index choices phase previous inputs states view 48 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 49 Logic.eq_refl) zero_47072 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47071 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 50 Logic.eq_refl))).
Qed.
Lemma zero_47068 : Store.acc 47068%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47068%num 47070%num 47069%num (T.node_type_by_index choices phase previous inputs states view 50 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 51 Logic.eq_refl) zero_47070 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47069 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 52 Logic.eq_refl))).
Qed.
Lemma zero_47066 : Store.acc 47066%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47066%num 47068%num 47067%num (T.node_type_by_index choices phase previous inputs states view 52 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 53 Logic.eq_refl) zero_47068 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47067 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 54 Logic.eq_refl))).
Qed.
Lemma zero_47064 : Store.acc 47064%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47064%num 47066%num 47065%num (T.node_type_by_index choices phase previous inputs states view 54 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 55 Logic.eq_refl) zero_47066 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47065 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 56 Logic.eq_refl))).
Qed.
Lemma zero_47062 : Store.acc 47062%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47062%num 47064%num 47063%num (T.node_type_by_index choices phase previous inputs states view 56 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 57 Logic.eq_refl) zero_47064 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47063 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 58 Logic.eq_refl))).
Qed.
Lemma zero_47060 : Store.acc 47060%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47060%num 47062%num 47061%num (T.node_type_by_index choices phase previous inputs states view 58 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 59 Logic.eq_refl) zero_47062 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47061 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 60 Logic.eq_refl))).
Qed.
Lemma zero_47058 : Store.acc 47058%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47058%num 47060%num 47059%num (T.node_type_by_index choices phase previous inputs states view 60 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 61 Logic.eq_refl) zero_47060 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47059 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 62 Logic.eq_refl))).
Qed.
Lemma zero_47056 : Store.acc 47056%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47056%num 47058%num 47057%num (T.node_type_by_index choices phase previous inputs states view 62 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 63 Logic.eq_refl) zero_47058 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47057 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 64 Logic.eq_refl))).
Qed.
Lemma zero_47054 : Store.acc 47054%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47054%num 47056%num 47055%num (T.node_type_by_index choices phase previous inputs states view 64 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 65 Logic.eq_refl) zero_47056 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47055 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 66 Logic.eq_refl))).
Qed.
Lemma zero_47052 : Store.acc 47052%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47052%num 47054%num 47053%num (T.node_type_by_index choices phase previous inputs states view 66 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 67 Logic.eq_refl) zero_47054 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47053 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 68 Logic.eq_refl))).
Qed.
Lemma zero_47050 : Store.acc 47050%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47050%num 47052%num 47051%num (T.node_type_by_index choices phase previous inputs states view 68 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 69 Logic.eq_refl) zero_47052 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47051 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 70 Logic.eq_refl))).
Qed.
Lemma zero_47048 : Store.acc 47048%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47048%num 47050%num 47049%num (T.node_type_by_index choices phase previous inputs states view 70 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 71 Logic.eq_refl) zero_47050 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47049 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 72 Logic.eq_refl))).
Qed.
Lemma zero_47046 : Store.acc 47046%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47046%num 47048%num 47047%num (T.node_type_by_index choices phase previous inputs states view 72 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 73 Logic.eq_refl) zero_47048 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47047 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 74 Logic.eq_refl))).
Qed.
Lemma zero_47044 : Store.acc 47044%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47044%num 47046%num 47045%num (T.node_type_by_index choices phase previous inputs states view 74 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 75 Logic.eq_refl) zero_47046 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47045 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 76 Logic.eq_refl))).
Qed.
Lemma zero_47042 : Store.acc 47042%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47042%num 47044%num 47043%num (T.node_type_by_index choices phase previous inputs states view 76 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 77 Logic.eq_refl) zero_47044 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47043 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 78 Logic.eq_refl))).
Qed.
Lemma zero_47040 : Store.acc 47040%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47040%num 47042%num 47041%num (T.node_type_by_index choices phase previous inputs states view 78 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 79 Logic.eq_refl) zero_47042 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47041 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 80 Logic.eq_refl))).
Qed.
Lemma zero_47038 : Store.acc 47038%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47038%num 47040%num 47039%num (T.node_type_by_index choices phase previous inputs states view 80 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 81 Logic.eq_refl) zero_47040 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47039 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 82 Logic.eq_refl))).
Qed.
Lemma zero_47036 : Store.acc 47036%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47036%num 47038%num 47037%num (T.node_type_by_index choices phase previous inputs states view 82 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 83 Logic.eq_refl) zero_47038 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47037 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 84 Logic.eq_refl))).
Qed.
Lemma zero_47034 : Store.acc 47034%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47034%num 47036%num 47035%num (T.node_type_by_index choices phase previous inputs states view 84 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 85 Logic.eq_refl) zero_47036 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47035 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 86 Logic.eq_refl))).
Qed.
Lemma zero_47032 : Store.acc 47032%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47032%num 47034%num 47033%num (T.node_type_by_index choices phase previous inputs states view 86 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 87 Logic.eq_refl) zero_47034 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47033 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 88 Logic.eq_refl))).
Qed.
Lemma zero_47030 : Store.acc 47030%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47030%num 47032%num 47031%num (T.node_type_by_index choices phase previous inputs states view 88 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 89 Logic.eq_refl) zero_47032 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47031 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 90 Logic.eq_refl))).
Qed.
Lemma zero_47028 : Store.acc 47028%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47028%num 47030%num 47029%num (T.node_type_by_index choices phase previous inputs states view 90 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 91 Logic.eq_refl) zero_47030 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47029 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 92 Logic.eq_refl))).
Qed.
Lemma zero_47026 : Store.acc 47026%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47026%num 47028%num 47027%num (T.node_type_by_index choices phase previous inputs states view 92 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 93 Logic.eq_refl) zero_47028 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47027 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 94 Logic.eq_refl))).
Qed.
Lemma zero_47024 : Store.acc 47024%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47024%num 47026%num 47025%num (T.node_type_by_index choices phase previous inputs states view 94 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 95 Logic.eq_refl) zero_47026 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47025 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 96 Logic.eq_refl))).
Qed.
Lemma zero_47022 : Store.acc 47022%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47022%num 47024%num 47023%num (T.node_type_by_index choices phase previous inputs states view 96 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 97 Logic.eq_refl) zero_47024 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47023 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 98 Logic.eq_refl))).
Qed.
Lemma zero_47020 : Store.acc 47020%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47020%num 47022%num 47021%num (T.node_type_by_index choices phase previous inputs states view 98 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 99 Logic.eq_refl) zero_47022 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47021 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 100 Logic.eq_refl))).
Qed.
Lemma zero_47018 : Store.acc 47018%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47018%num 47020%num 47019%num (T.node_type_by_index choices phase previous inputs states view 100 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 101 Logic.eq_refl) zero_47020 (DUTFrontendOpcodeMasks0.DUTFrontendOpcodeMasks0.zero_47019 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 102 Logic.eq_refl))).
Qed.
Lemma zero_47016 : Store.acc 47016%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47016%num 47018%num 47017%num (T.node_type_by_index choices phase previous inputs states view 102 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 103 Logic.eq_refl) zero_47018 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_47017 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 104 Logic.eq_refl))).
Qed.
Lemma zero_47014 : Store.acc 47014%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47014%num 47016%num 47015%num (T.node_type_by_index choices phase previous inputs states view 104 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 105 Logic.eq_refl) zero_47016 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_47015 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 106 Logic.eq_refl))).
Qed.
Lemma zero_47012 : Store.acc 47012%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47012%num 47014%num 47013%num (T.node_type_by_index choices phase previous inputs states view 106 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 107 Logic.eq_refl) zero_47014 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_47013 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 108 Logic.eq_refl))).
Qed.
Lemma zero_47010 : Store.acc 47010%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47010%num 47012%num 47011%num (T.node_type_by_index choices phase previous inputs states view 108 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 109 Logic.eq_refl) zero_47012 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_47011 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 110 Logic.eq_refl))).
Qed.
Lemma zero_47008 : Store.acc 47008%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47008%num 47010%num 47009%num (T.node_type_by_index choices phase previous inputs states view 110 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 111 Logic.eq_refl) zero_47010 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_47009 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 112 Logic.eq_refl))).
Qed.
Lemma zero_47006 : Store.acc 47006%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47006%num 47008%num 47007%num (T.node_type_by_index choices phase previous inputs states view 112 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 113 Logic.eq_refl) zero_47008 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_47007 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 114 Logic.eq_refl))).
Qed.
Lemma zero_47004 : Store.acc 47004%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47004%num 47006%num 47005%num (T.node_type_by_index choices phase previous inputs states view 114 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 115 Logic.eq_refl) zero_47006 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_47005 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 116 Logic.eq_refl))).
Qed.
Lemma zero_47002 : Store.acc 47002%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47002%num 47004%num 47003%num (T.node_type_by_index choices phase previous inputs states view 116 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 117 Logic.eq_refl) zero_47004 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_47003 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 118 Logic.eq_refl))).
Qed.
Lemma zero_47000 : Store.acc 47000%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 47000%num 47002%num 47001%num (T.node_type_by_index choices phase previous inputs states view 118 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 119 Logic.eq_refl) zero_47002 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_47001 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 120 Logic.eq_refl))).
Qed.
Lemma zero_46998 : Store.acc 46998%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46998%num 47000%num 46999%num (T.node_type_by_index choices phase previous inputs states view 120 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 121 Logic.eq_refl) zero_47000 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46999 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 122 Logic.eq_refl))).
Qed.
Lemma zero_46996 : Store.acc 46996%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46996%num 46998%num 46997%num (T.node_type_by_index choices phase previous inputs states view 122 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 123 Logic.eq_refl) zero_46998 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46997 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 124 Logic.eq_refl))).
Qed.
Lemma zero_46994 : Store.acc 46994%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46994%num 46996%num 46995%num (T.node_type_by_index choices phase previous inputs states view 124 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 125 Logic.eq_refl) zero_46996 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46995 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 126 Logic.eq_refl))).
Qed.
Lemma zero_46992 : Store.acc 46992%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46992%num 46994%num 46993%num (T.node_type_by_index choices phase previous inputs states view 126 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 127 Logic.eq_refl) zero_46994 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46993 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 128 Logic.eq_refl))).
Qed.
Lemma zero_46990 : Store.acc 46990%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46990%num 46992%num 46991%num (T.node_type_by_index choices phase previous inputs states view 128 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 129 Logic.eq_refl) zero_46992 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46991 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 130 Logic.eq_refl))).
Qed.
Lemma zero_46988 : Store.acc 46988%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46988%num 46990%num 46989%num (T.node_type_by_index choices phase previous inputs states view 130 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 131 Logic.eq_refl) zero_46990 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46989 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 132 Logic.eq_refl))).
Qed.
Lemma zero_46986 : Store.acc 46986%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46986%num 46988%num 46987%num (T.node_type_by_index choices phase previous inputs states view 132 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 133 Logic.eq_refl) zero_46988 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46987 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 134 Logic.eq_refl))).
Qed.
Lemma zero_46984 : Store.acc 46984%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46984%num 46986%num 46985%num (T.node_type_by_index choices phase previous inputs states view 134 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 135 Logic.eq_refl) zero_46986 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46985 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 136 Logic.eq_refl))).
Qed.
Lemma zero_46982 : Store.acc 46982%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46982%num 46984%num 46983%num (T.node_type_by_index choices phase previous inputs states view 136 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 137 Logic.eq_refl) zero_46984 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46983 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 138 Logic.eq_refl))).
Qed.
Lemma zero_46980 : Store.acc 46980%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46980%num 46982%num 46981%num (T.node_type_by_index choices phase previous inputs states view 138 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 139 Logic.eq_refl) zero_46982 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46981 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 140 Logic.eq_refl))).
Qed.
Lemma zero_46978 : Store.acc 46978%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46978%num 46980%num 46979%num (T.node_type_by_index choices phase previous inputs states view 140 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 141 Logic.eq_refl) zero_46980 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46979 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 142 Logic.eq_refl))).
Qed.
Lemma zero_46976 : Store.acc 46976%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46976%num 46978%num 46977%num (T.node_type_by_index choices phase previous inputs states view 142 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 143 Logic.eq_refl) zero_46978 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46977 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 144 Logic.eq_refl))).
Qed.
Lemma zero_46974 : Store.acc 46974%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46974%num 46976%num 46975%num (T.node_type_by_index choices phase previous inputs states view 144 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 145 Logic.eq_refl) zero_46976 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46975 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 146 Logic.eq_refl))).
Qed.
Lemma zero_46971 : Store.acc 46971%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46971%num 46974%num 46973%num (T.node_type_by_index choices phase previous inputs states view 146 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 147 Logic.eq_refl) zero_46974 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46973 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 148 Logic.eq_refl))).
Qed.
Lemma zero_46966 : Store.acc 46966%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46966%num 46972%num 46971%num (T.node_type_by_index choices phase previous inputs states view 45 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 148 Logic.eq_refl) zero_46972 zero_46971 (V.view_nodes view _ _ (B.statement_by_index 149 Logic.eq_refl))).
Qed.
Lemma zero_46965 : Store.acc 46965%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46965%num 46968%num 46967%num (T.node_type_by_index choices phase previous inputs states view 150 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 151 Logic.eq_refl) (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46968 view Opcode) (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46967 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 152 Logic.eq_refl))).
Qed.
Lemma zero_46927 : Store.acc 46927%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46927%num 46966%num 46965%num (T.node_type_by_index choices phase previous inputs states view 149 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 152 Logic.eq_refl) zero_46966 zero_46965 (V.view_nodes view _ _ (B.statement_by_index 153 Logic.eq_refl))).
Qed.
Lemma zero_46949 : Store.acc 46949%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46949%num 46951%num 46950%num (T.node_type_by_index choices phase previous inputs states view 154 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 155 Logic.eq_refl) (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46951 view Opcode) (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46950 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 156 Logic.eq_refl))).
Qed.
Lemma zero_46947 : Store.acc 46947%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46947%num 46949%num 46948%num (T.node_type_by_index choices phase previous inputs states view 156 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 157 Logic.eq_refl) zero_46949 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46948 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 158 Logic.eq_refl))).
Qed.
Lemma zero_46945 : Store.acc 46945%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46945%num 46947%num 46946%num (T.node_type_by_index choices phase previous inputs states view 158 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 159 Logic.eq_refl) zero_46947 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46946 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 160 Logic.eq_refl))).
Qed.
Lemma zero_46943 : Store.acc 46943%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46943%num 46945%num 46944%num (T.node_type_by_index choices phase previous inputs states view 160 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 161 Logic.eq_refl) zero_46945 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46944 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 162 Logic.eq_refl))).
Qed.
Lemma zero_46941 : Store.acc 46941%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46941%num 46943%num 46942%num (T.node_type_by_index choices phase previous inputs states view 162 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 163 Logic.eq_refl) zero_46943 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46942 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 164 Logic.eq_refl))).
Qed.
Lemma zero_46939 : Store.acc 46939%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46939%num 46941%num 46940%num (T.node_type_by_index choices phase previous inputs states view 164 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 165 Logic.eq_refl) zero_46941 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46940 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 166 Logic.eq_refl))).
Qed.
Lemma zero_46937 : Store.acc 46937%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46937%num 46939%num 46938%num (T.node_type_by_index choices phase previous inputs states view 166 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 167 Logic.eq_refl) zero_46939 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46938 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 168 Logic.eq_refl))).
Qed.
Lemma zero_46935 : Store.acc 46935%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46935%num 46937%num 46936%num (T.node_type_by_index choices phase previous inputs states view 168 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 169 Logic.eq_refl) zero_46937 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46936 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 170 Logic.eq_refl))).
Qed.
Lemma zero_46933 : Store.acc 46933%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46933%num 46935%num 46934%num (T.node_type_by_index choices phase previous inputs states view 170 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 171 Logic.eq_refl) zero_46935 (DUTFrontendOpcodeMasks1.DUTFrontendOpcodeMasks1.zero_46934 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 172 Logic.eq_refl))).
Qed.
Lemma zero_46931 : Store.acc 46931%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46931%num 46933%num 46932%num (T.node_type_by_index choices phase previous inputs states view 172 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 173 Logic.eq_refl) zero_46933 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46932 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 174 Logic.eq_refl))).
Qed.
Lemma zero_46929 : Store.acc 46929%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46929%num 46931%num 46930%num (T.node_type_by_index choices phase previous inputs states view 174 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 175 Logic.eq_refl) zero_46931 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46930 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 176 Logic.eq_refl))).
Qed.
Lemma zero_46926 : Store.acc 46926%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46926%num 46929%num 46928%num (T.node_type_by_index choices phase previous inputs states view 176 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 177 Logic.eq_refl) zero_46929 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46928 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 178 Logic.eq_refl))).
Qed.
Lemma zero_46751 : Store.acc 46751%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46751%num 46927%num 46926%num (T.node_type_by_index choices phase previous inputs states view 153 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 178 Logic.eq_refl) zero_46927 zero_46926 (V.view_nodes view _ _ (B.statement_by_index 179 Logic.eq_refl))).
Qed.
Lemma zero_46813 : Store.acc 46813%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] (V.view_types view) (L.lane_store view) 46813%num 46923%num 46922%num (T.node_type_by_index choices phase previous inputs states view 180 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 181 Logic.eq_refl) (or_introl (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46923 view Opcode)) (V.view_nodes view _ _ (B.statement_by_index 182 Logic.eq_refl))).
Qed.
Lemma zero_46811 : Store.acc 46811%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46811%num 46813%num 46812%num (T.node_type_by_index choices phase previous inputs states view 182 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 183 Logic.eq_refl) zero_46813 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46812 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 184 Logic.eq_refl))).
Qed.
Lemma zero_46809 : Store.acc 46809%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46809%num 46811%num 46810%num (T.node_type_by_index choices phase previous inputs states view 184 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 185 Logic.eq_refl) zero_46811 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46810 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 186 Logic.eq_refl))).
Qed.
Lemma zero_46807 : Store.acc 46807%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46807%num 46809%num 46808%num (T.node_type_by_index choices phase previous inputs states view 186 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 187 Logic.eq_refl) zero_46809 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46808 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 188 Logic.eq_refl))).
Qed.
Lemma zero_46805 : Store.acc 46805%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46805%num 46807%num 46806%num (T.node_type_by_index choices phase previous inputs states view 188 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 189 Logic.eq_refl) zero_46807 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46806 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 190 Logic.eq_refl))).
Qed.
Lemma zero_46804 : Store.acc 46804%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.and_false_literal choices phase [::] (V.view_types view) (L.lane_store view) 46804%num 46916%num (T.node_type_by_index choices phase previous inputs states view 191 Logic.eq_refl) (V.view_nodes view _ _ (B.statement_by_index 192 Logic.eq_refl))).
Qed.
Lemma zero_46803 : Store.acc 46803%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46803%num 46805%num 46804%num (T.node_type_by_index choices phase previous inputs states view 190 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 192 Logic.eq_refl) zero_46805 zero_46804 (V.view_nodes view _ _ (B.statement_by_index 193 Logic.eq_refl))).
Qed.
Lemma zero_46802 : Store.acc 46802%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] (V.view_types view) (L.lane_store view) 46802%num 46913%num 46912%num (T.node_type_by_index choices phase previous inputs states view 194 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 195 Logic.eq_refl) (or_introl (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46913 view Opcode)) (V.view_nodes view _ _ (B.statement_by_index 196 Logic.eq_refl))).
Qed.
Lemma zero_46801 : Store.acc 46801%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46801%num 46803%num 46802%num (T.node_type_by_index choices phase previous inputs states view 193 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 196 Logic.eq_refl) zero_46803 zero_46802 (V.view_nodes view _ _ (B.statement_by_index 197 Logic.eq_refl))).
Qed.
Lemma zero_46800 : Store.acc 46800%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] (V.view_types view) (L.lane_store view) 46800%num 46909%num 46908%num (T.node_type_by_index choices phase previous inputs states view 198 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 199 Logic.eq_refl) (or_introl (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46909 view Opcode)) (V.view_nodes view _ _ (B.statement_by_index 200 Logic.eq_refl))).
Qed.
Lemma zero_46799 : Store.acc 46799%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46799%num 46801%num 46800%num (T.node_type_by_index choices phase previous inputs states view 197 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 200 Logic.eq_refl) zero_46801 zero_46800 (V.view_nodes view _ _ (B.statement_by_index 201 Logic.eq_refl))).
Qed.
Lemma zero_46797 : Store.acc 46797%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46797%num 46799%num 46798%num (T.node_type_by_index choices phase previous inputs states view 201 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 202 Logic.eq_refl) zero_46799 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46798 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 203 Logic.eq_refl))).
Qed.
Lemma zero_46795 : Store.acc 46795%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46795%num 46797%num 46796%num (T.node_type_by_index choices phase previous inputs states view 203 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 204 Logic.eq_refl) zero_46797 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46796 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 205 Logic.eq_refl))).
Qed.
Lemma zero_46794 : Store.acc 46794%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] (V.view_types view) (L.lane_store view) 46794%num 46903%num 46902%num (T.node_type_by_index choices phase previous inputs states view 206 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 207 Logic.eq_refl) (or_introl (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46903 view Opcode)) (V.view_nodes view _ _ (B.statement_by_index 208 Logic.eq_refl))).
Qed.
Lemma zero_46793 : Store.acc 46793%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46793%num 46795%num 46794%num (T.node_type_by_index choices phase previous inputs states view 205 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 208 Logic.eq_refl) zero_46795 zero_46794 (V.view_nodes view _ _ (B.statement_by_index 209 Logic.eq_refl))).
Qed.
Lemma zero_46792 : Store.acc 46792%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] (V.view_types view) (L.lane_store view) 46792%num 46891%num 46890%num (T.node_type_by_index choices phase previous inputs states view 210 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 215 Logic.eq_refl) (or_introl (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46891 view Opcode)) (V.view_nodes view _ _ (B.statement_by_index 216 Logic.eq_refl))).
Qed.
Lemma zero_46791 : Store.acc 46791%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46791%num 46793%num 46792%num (T.node_type_by_index choices phase previous inputs states view 209 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 216 Logic.eq_refl) zero_46793 zero_46792 (V.view_nodes view _ _ (B.statement_by_index 217 Logic.eq_refl))).
Qed.
Lemma zero_46790 : Store.acc 46790%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] (V.view_types view) (L.lane_store view) 46790%num 46882%num 46881%num (T.node_type_by_index choices phase previous inputs states view 218 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 221 Logic.eq_refl) (or_introl (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46882 view Opcode)) (V.view_nodes view _ _ (B.statement_by_index 222 Logic.eq_refl))).
Qed.
Lemma zero_46789 : Store.acc 46789%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46789%num 46791%num 46790%num (T.node_type_by_index choices phase previous inputs states view 217 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 222 Logic.eq_refl) zero_46791 zero_46790 (V.view_nodes view _ _ (B.statement_by_index 223 Logic.eq_refl))).
Qed.
Lemma zero_46788 : Store.acc 46788%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] (V.view_types view) (L.lane_store view) 46788%num 46876%num 46875%num (T.node_type_by_index choices phase previous inputs states view 224 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 225 Logic.eq_refl) (or_introl (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46876 view Opcode)) (V.view_nodes view _ _ (B.statement_by_index 226 Logic.eq_refl))).
Qed.
Lemma zero_46787 : Store.acc 46787%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46787%num 46789%num 46788%num (T.node_type_by_index choices phase previous inputs states view 223 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 226 Logic.eq_refl) zero_46789 zero_46788 (V.view_nodes view _ _ (B.statement_by_index 227 Logic.eq_refl))).
Qed.
Lemma zero_46786 : Store.acc 46786%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] (V.view_types view) (L.lane_store view) 46786%num 46872%num 46871%num (T.node_type_by_index choices phase previous inputs states view 228 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 229 Logic.eq_refl) (or_introl (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46872 view Opcode)) (V.view_nodes view _ _ (B.statement_by_index 230 Logic.eq_refl))).
Qed.
Lemma zero_46785 : Store.acc 46785%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46785%num 46787%num 46786%num (T.node_type_by_index choices phase previous inputs states view 227 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 230 Logic.eq_refl) zero_46787 zero_46786 (V.view_nodes view _ _ (B.statement_by_index 231 Logic.eq_refl))).
Qed.
Lemma zero_46784 : Store.acc 46784%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] (V.view_types view) (L.lane_store view) 46784%num 46862%num 46861%num (T.node_type_by_index choices phase previous inputs states view 232 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 236 Logic.eq_refl) (or_introl (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46862 view Opcode)) (V.view_nodes view _ _ (B.statement_by_index 237 Logic.eq_refl))).
Qed.
Lemma zero_46783 : Store.acc 46783%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46783%num 46785%num 46784%num (T.node_type_by_index choices phase previous inputs states view 231 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 237 Logic.eq_refl) zero_46785 zero_46784 (V.view_nodes view _ _ (B.statement_by_index 238 Logic.eq_refl))).
Qed.
Lemma zero_46782 : Store.acc 46782%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] (V.view_types view) (L.lane_store view) 46782%num 46855%num 46854%num (T.node_type_by_index choices phase previous inputs states view 239 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 241 Logic.eq_refl) (or_introl (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46855 view Opcode)) (V.view_nodes view _ _ (B.statement_by_index 242 Logic.eq_refl))).
Qed.
Lemma zero_46781 : Store.acc 46781%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46781%num 46783%num 46782%num (T.node_type_by_index choices phase previous inputs states view 238 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 242 Logic.eq_refl) zero_46783 zero_46782 (V.view_nodes view _ _ (B.statement_by_index 243 Logic.eq_refl))).
Qed.
Lemma zero_46780 : Store.acc 46780%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] (V.view_types view) (L.lane_store view) 46780%num 46848%num 46847%num (T.node_type_by_index choices phase previous inputs states view 244 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 246 Logic.eq_refl) (or_introl (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46848 view Opcode)) (V.view_nodes view _ _ (B.statement_by_index 247 Logic.eq_refl))).
Qed.
Lemma zero_46779 : Store.acc 46779%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46779%num 46781%num 46780%num (T.node_type_by_index choices phase previous inputs states view 243 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 247 Logic.eq_refl) zero_46781 zero_46780 (V.view_nodes view _ _ (B.statement_by_index 248 Logic.eq_refl))).
Qed.
Lemma zero_46777 : Store.acc 46777%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46777%num 46779%num 46778%num (T.node_type_by_index choices phase previous inputs states view 248 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 249 Logic.eq_refl) zero_46779 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46778 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 250 Logic.eq_refl))).
Qed.
Lemma zero_46776 : Store.acc 46776%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] (V.view_types view) (L.lane_store view) 46776%num 46840%num 46839%num (T.node_type_by_index choices phase previous inputs states view 251 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 254 Logic.eq_refl) (or_introl (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46840 view Opcode)) (V.view_nodes view _ _ (B.statement_by_index 255 Logic.eq_refl))).
Qed.
Lemma zero_46775 : Store.acc 46775%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46775%num 46777%num 46776%num (T.node_type_by_index choices phase previous inputs states view 250 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 255 Logic.eq_refl) zero_46777 zero_46776 (V.view_nodes view _ _ (B.statement_by_index 256 Logic.eq_refl))).
Qed.
Lemma zero_46774 : Store.acc 46774%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] (V.view_types view) (L.lane_store view) 46774%num 46833%num 46832%num (T.node_type_by_index choices phase previous inputs states view 257 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 260 Logic.eq_refl) (or_introl (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46833 view Opcode)) (V.view_nodes view _ _ (B.statement_by_index 261 Logic.eq_refl))).
Qed.
Lemma zero_46773 : Store.acc 46773%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46773%num 46775%num 46774%num (T.node_type_by_index choices phase previous inputs states view 256 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 261 Logic.eq_refl) zero_46775 zero_46774 (V.view_nodes view _ _ (B.statement_by_index 262 Logic.eq_refl))).
Qed.
Lemma zero_46771 : Store.acc 46771%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46771%num 46773%num 46772%num (T.node_type_by_index choices phase previous inputs states view 262 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 263 Logic.eq_refl) zero_46773 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46772 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 264 Logic.eq_refl))).
Qed.
Lemma zero_46769 : Store.acc 46769%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46769%num 46771%num 46770%num (T.node_type_by_index choices phase previous inputs states view 264 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 265 Logic.eq_refl) zero_46771 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46770 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 266 Logic.eq_refl))).
Qed.
Lemma zero_46767 : Store.acc 46767%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46767%num 46769%num 46768%num (T.node_type_by_index choices phase previous inputs states view 266 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 267 Logic.eq_refl) zero_46769 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46768 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 268 Logic.eq_refl))).
Qed.
Lemma zero_46765 : Store.acc 46765%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46765%num 46767%num 46766%num (T.node_type_by_index choices phase previous inputs states view 268 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 269 Logic.eq_refl) zero_46767 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46766 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 270 Logic.eq_refl))).
Qed.
Lemma zero_46764 : Store.acc 46764%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] (V.view_types view) (L.lane_store view) 46764%num 46825%num 46824%num (T.node_type_by_index choices phase previous inputs states view 271 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 272 Logic.eq_refl) (or_introl (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46825 view Opcode)) (V.view_nodes view _ _ (B.statement_by_index 273 Logic.eq_refl))).
Qed.
Lemma zero_46763 : Store.acc 46763%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46763%num 46765%num 46764%num (T.node_type_by_index choices phase previous inputs states view 270 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 273 Logic.eq_refl) zero_46765 zero_46764 (V.view_nodes view _ _ (B.statement_by_index 274 Logic.eq_refl))).
Qed.
Lemma zero_46761 : Store.acc 46761%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46761%num 46763%num 46762%num (T.node_type_by_index choices phase previous inputs states view 274 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 275 Logic.eq_refl) zero_46763 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46762 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 276 Logic.eq_refl))).
Qed.
Lemma zero_46759 : Store.acc 46759%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46759%num 46761%num 46760%num (T.node_type_by_index choices phase previous inputs states view 276 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 277 Logic.eq_refl) zero_46761 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46760 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 278 Logic.eq_refl))).
Qed.
Lemma zero_46757 : Store.acc 46757%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46757%num 46759%num 46758%num (T.node_type_by_index choices phase previous inputs states view 278 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 279 Logic.eq_refl) zero_46759 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46758 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 280 Logic.eq_refl))).
Qed.
Lemma zero_46756 : Store.acc 46756%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.and_zero choices phase [::] (V.view_types view) (L.lane_store view) 46756%num 46818%num 46817%num (T.node_type_by_index choices phase previous inputs states view 281 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 282 Logic.eq_refl) (or_introl (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46818 view Opcode)) (V.view_nodes view _ _ (B.statement_by_index 283 Logic.eq_refl))).
Qed.
Lemma zero_46755 : Store.acc 46755%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46755%num 46757%num 46756%num (T.node_type_by_index choices phase previous inputs states view 280 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 283 Logic.eq_refl) zero_46757 zero_46756 (V.view_nodes view _ _ (B.statement_by_index 284 Logic.eq_refl))).
Qed.
Lemma zero_46753 : Store.acc 46753%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46753%num 46755%num 46754%num (T.node_type_by_index choices phase previous inputs states view 284 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 285 Logic.eq_refl) zero_46755 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46754 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 286 Logic.eq_refl))).
Qed.
Lemma zero_46750 : Store.acc 46750%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46750%num 46753%num 46752%num (T.node_type_by_index choices phase previous inputs states view 286 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 287 Logic.eq_refl) zero_46753 (DUTFrontendOpcodeMasks2.DUTFrontendOpcodeMasks2.zero_46752 view Opcode) (V.view_nodes view _ _ (B.statement_by_index 288 Logic.eq_refl))).
Qed.
Lemma zero_46224 : Store.acc 46224%num (L.lane_store view)=[::false].
Proof.
exact (BooleanNodeZero.BooleanNodeZero.or_zero choices phase [::] (V.view_types view) (L.lane_store view) 46224%num 46751%num 46750%num (T.node_type_by_index choices phase previous inputs states view 179 Logic.eq_refl) (T.node_type_by_index choices phase previous inputs states view 288 Logic.eq_refl) zero_46751 zero_46750 (V.view_nodes view _ _ (B.statement_by_index 289 Logic.eq_refl))).
Qed.
End Actual.
Theorem predicate_true_non_atomic {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc 46224%num (L.lane_store view)=[::true] ->
 low 7(Store.acc 47213%num (L.lane_store view))<>from_nat 7 47.
Proof. intros Accepted Opcode. have Zero:=zero_46224 view Opcode. rewrite Accepted in Zero. discriminate Zero. Qed.
Theorem predicate_nonzero_non_atomic {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 is_zero(Store.acc 46224%num (L.lane_store view))=false ->
 low 7(Store.acc 47213%num (L.lane_store view))<>from_nat 7 47.
Proof. intros Accepted Opcode. have Zero:=zero_46224 view Opcode. rewrite Zero in Accepted. discriminate Accepted. Qed.
Print Assumptions predicate_true_non_atomic.
Print Assumptions predicate_nonzero_non_atomic.
End DUTFrontendAssumeOpcode.
