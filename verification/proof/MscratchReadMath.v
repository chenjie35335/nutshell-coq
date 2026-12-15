From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView MscratchReadBindings MscratchReadTypes MscratchWDataMath UIntLiteralComparison ParameterizedRFTransitionCone LoExpressionFacts.
Module MscratchReadMath.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Lemma and_cons a aa b bb : andB (a::aa) (b::bb)=(a&&b)::andB aa bb.
Proof. reflexivity. Qed.
Lemma and_nil_cons b bb : andB [::] (b::bb)=(false&&b)::andB [::] bb.
Proof. exact (lift_nil_cons false andb b bb). Qed.
Lemma low_and_ones width : forall word, low width (andB word (ones width))=low width word.
Proof.
 elim:width=>[|n IH] [|b bs]; try by rewrite !low0.
 - rewrite -ones_cons and_nil_cons andFb low_cons low_nil -zeros_cons.
   by rewrite IH low_nil.
 - by rewrite -ones_cons and_cons andbT !low_cons IH.
Qed.
Lemma fit_and_ones width word : firrtl.LoCircuit.LoCircuit.fit (Fuint width) (andB word (ones width))=firrtl.LoCircuit.LoCircuit.fit (Fuint width) word.
Proof. by rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low low_and_ones. Qed.
Theorem selected_read {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (43683%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 12 832 ->
 Store.acc (42046%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (41899%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Address.
 pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view.
 have T44114:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44114%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 0 right;left;reflexivity).
 have T44112:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44112%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 1 right;left;reflexivity).
 have T44256:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44256%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 2 right;left;reflexivity).
 have T44260:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44260%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 3 right;left;reflexivity).
 have T44255:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44255%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 4 right;left;reflexivity).
 have T44257:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44257%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 5 right;left;reflexivity).
 have T44251:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44251%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 6 right;left;reflexivity).
 have T44250:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44250%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 7 right;left;reflexivity).
 have T44252:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44252%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 8 right;left;reflexivity).
 have T44246:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44246%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 9 right;left;reflexivity).
 have T44245:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44245%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 10 right;left;reflexivity).
 have T44247:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44247%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 11 right;left;reflexivity).
 have T44241:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44241%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 12 right;left;reflexivity).
 have T44240:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44240%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 13 right;left;reflexivity).
 have T44242:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44242%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 14 right;left;reflexivity).
 have T44236:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44236%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 15 right;left;reflexivity).
 have T44235:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44235%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 16 right;left;reflexivity).
 have T44237:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44237%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 17 right;left;reflexivity).
 have T44231:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44231%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 18 right;left;reflexivity).
 have T44230:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44230%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 19 right;left;reflexivity).
 have T44232:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44232%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 20 right;left;reflexivity).
 have T44226:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44226%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 21 right;left;reflexivity).
 have T44225:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44225%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 22 right;left;reflexivity).
 have T44227:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44227%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 23 right;left;reflexivity).
 have T44221:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44221%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 24 right;left;reflexivity).
 have T44220:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44220%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 25 right;left;reflexivity).
 have T44222:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44222%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 26 right;left;reflexivity).
 have T44216:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44216%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 27 right;left;reflexivity).
 have T44215:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44215%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 28 right;left;reflexivity).
 have T44217:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44217%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 29 right;left;reflexivity).
 have T44211:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44211%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 30 right;left;reflexivity).
 have T44210:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44210%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 31 right;left;reflexivity).
 have T44212:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44212%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 32 right;left;reflexivity).
 have T44207:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44207%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 33 right;left;reflexivity).
 have T44206:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44206%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 34 right;left;reflexivity).
 have T44208:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44208%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 35 right;left;reflexivity).
 have T44202:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44202%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 36 right;left;reflexivity).
 have T44201:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44201%num) 12 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 37 right;left;reflexivity).
 have T44203:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44203%num) 12 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 38 right;left;reflexivity).
 have T44197:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44197%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 39 right;left;reflexivity).
 have T44196:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44196%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 40 right;left;reflexivity).
 have T44198:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44198%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 41 right;left;reflexivity).
 have T44192:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44192%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 42 right;left;reflexivity).
 have T44191:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44191%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 43 right;left;reflexivity).
 have T44193:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44193%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 44 right;left;reflexivity).
 have T44187:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44187%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 45 right;left;reflexivity).
 have T44186:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44186%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 46 right;left;reflexivity).
 have T44188:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44188%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 47 right;left;reflexivity).
 have T44182:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44182%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 48 right;left;reflexivity).
 have T44181:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44181%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 49 right;left;reflexivity).
 have T44183:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44183%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 50 right;left;reflexivity).
 have T44177:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44177%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 51 right;left;reflexivity).
 have T44176:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44176%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 52 right;left;reflexivity).
 have T44178:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44178%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 53 right;left;reflexivity).
 have T44172:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44172%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 54 right;left;reflexivity).
 have T44171:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44171%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 55 right;left;reflexivity).
 have T44173:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44173%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 56 right;left;reflexivity).
 have T44167:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44167%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 57 right;left;reflexivity).
 have T44166:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44166%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 58 right;left;reflexivity).
 have T44168:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44168%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 59 right;left;reflexivity).
 have T44162:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44162%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 60 right;left;reflexivity).
 have T44161:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44161%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 61 right;left;reflexivity).
 have T44163:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44163%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 62 right;left;reflexivity).
 have T44157:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44157%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 63 right;left;reflexivity).
 have T44156:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44156%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 64 right;left;reflexivity).
 have T44158:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44158%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 65 right;left;reflexivity).
 have T44152:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44152%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 66 right;left;reflexivity).
 have T44151:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44151%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 67 right;left;reflexivity).
 have T44153:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44153%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 68 right;left;reflexivity).
 have T44146:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44146%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 69 right;left;reflexivity).
 have T44145:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44145%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 70 right;left;reflexivity).
 have T44147:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44147%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 71 right;left;reflexivity).
 have T44141:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44141%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 72 right;left;reflexivity).
 have T44140:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44140%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 73 right;left;reflexivity).
 have T44142:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44142%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 74 right;left;reflexivity).
 have T44136:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44136%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 75 right;left;reflexivity).
 have T44135:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44135%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 76 right;left;reflexivity).
 have T44137:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44137%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 77 right;left;reflexivity).
 have T44131:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44131%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 78 right;left;reflexivity).
 have T44130:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44130%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 79 right;left;reflexivity).
 have T44132:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44132%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 80 right;left;reflexivity).
 have T44126:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44126%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 81 right;left;reflexivity).
 have T44125:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44125%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 82 right;left;reflexivity).
 have T44127:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44127%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 83 right;left;reflexivity).
 have T44121:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44121%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 84 right;left;reflexivity).
 have T44120:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44120%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 85 right;left;reflexivity).
 have T44122:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44122%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 86 right;left;reflexivity).
 have T44116:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44116%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 87 right;left;reflexivity).
 have T44115:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44115%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 88 right;left;reflexivity).
 have T44117:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44117%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 89 right;left;reflexivity).
 have T44111:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44111%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 90 right;left;reflexivity).
 have T44110:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44110%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 91 right;left;reflexivity).
 have T44106:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44106%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 92 right;left;reflexivity).
 have T44105:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44105%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 93 right;left;reflexivity).
 have T44107:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44107%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 94 right;left;reflexivity).
 have T44101:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44101%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 95 right;left;reflexivity).
 have T44100:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44100%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 96 right;left;reflexivity).
 have T44102:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44102%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 97 right;left;reflexivity).
 have T44096:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44096%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 98 right;left;reflexivity).
 have T44095:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44095%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 99 right;left;reflexivity).
 have T44097:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44097%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 100 right;left;reflexivity).
 have T44091:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44091%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 101 right;left;reflexivity).
 have T44090:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44090%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 102 right;left;reflexivity).
 have T44092:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44092%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 103 right;left;reflexivity).
 have T44086:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44086%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 104 right;left;reflexivity).
 have T44085:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44085%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 105 right;left;reflexivity).
 have T44087:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44087%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 106 right;left;reflexivity).
 have T44081:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44081%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 107 right;left;reflexivity).
 have T44080:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44080%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 108 right;left;reflexivity).
 have T44082:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44082%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 109 right;left;reflexivity).
 have T44079:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44079%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 110 right;left;reflexivity).
 have T44078:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (44078%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 111 right;left;reflexivity).
 have T42046:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (42046%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 112 right;left;reflexivity).
 have T41899:=NutProof.MscratchReadTypes.MscratchReadTypes.field_type view (41899%num) 64 ltac:(unfold NutProof.MscratchReadTypes.MscratchReadTypes.fields;do 113 right;left;reflexivity).
 have N43683:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (43683%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 0 right;left;reflexivity).
 have [Q43683 E43683]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (43683%num) _ N43683 Logic.eq_refl.
 have N44114:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44114%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 1 right;left;reflexivity).
 have [Q44114 E44114]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44114%num) _ N44114 Logic.eq_refl.
 have N44112:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44112%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 2 right;left;reflexivity).
 have [Q44112 E44112]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44112%num) _ N44112 Logic.eq_refl.
 have N44261:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44261%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 3 right;left;reflexivity).
 have [Q44261 E44261]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44261%num) _ N44261 Logic.eq_refl.
 have N44256:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44256%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 4 right;left;reflexivity).
 have [Q44256 E44256]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44256%num) _ N44256 Logic.eq_refl.
 have N44258:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44258%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 5 right;left;reflexivity).
 have [Q44258 E44258]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44258%num) _ N44258 Logic.eq_refl.
 have N44255:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44255%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 6 right;left;reflexivity).
 have [Q44255 E44255]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44255%num) _ N44255 Logic.eq_refl.
 have N44251:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44251%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 7 right;left;reflexivity).
 have [Q44251 E44251]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44251%num) _ N44251 Logic.eq_refl.
 have N44253:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44253%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 8 right;left;reflexivity).
 have [Q44253 E44253]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44253%num) _ N44253 Logic.eq_refl.
 have N44250:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44250%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 9 right;left;reflexivity).
 have [Q44250 E44250]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44250%num) _ N44250 Logic.eq_refl.
 have N44246:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44246%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 10 right;left;reflexivity).
 have [Q44246 E44246]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44246%num) _ N44246 Logic.eq_refl.
 have N44248:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44248%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 11 right;left;reflexivity).
 have [Q44248 E44248]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44248%num) _ N44248 Logic.eq_refl.
 have N44245:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44245%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 12 right;left;reflexivity).
 have [Q44245 E44245]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44245%num) _ N44245 Logic.eq_refl.
 have N44241:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44241%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 13 right;left;reflexivity).
 have [Q44241 E44241]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44241%num) _ N44241 Logic.eq_refl.
 have N44243:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44243%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 14 right;left;reflexivity).
 have [Q44243 E44243]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44243%num) _ N44243 Logic.eq_refl.
 have N44240:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44240%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 15 right;left;reflexivity).
 have [Q44240 E44240]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44240%num) _ N44240 Logic.eq_refl.
 have N44236:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44236%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 16 right;left;reflexivity).
 have [Q44236 E44236]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44236%num) _ N44236 Logic.eq_refl.
 have N44238:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44238%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 17 right;left;reflexivity).
 have [Q44238 E44238]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44238%num) _ N44238 Logic.eq_refl.
 have N44235:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44235%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 18 right;left;reflexivity).
 have [Q44235 E44235]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44235%num) _ N44235 Logic.eq_refl.
 have N44231:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44231%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 19 right;left;reflexivity).
 have [Q44231 E44231]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44231%num) _ N44231 Logic.eq_refl.
 have N44233:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44233%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 20 right;left;reflexivity).
 have [Q44233 E44233]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44233%num) _ N44233 Logic.eq_refl.
 have N44230:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44230%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 21 right;left;reflexivity).
 have [Q44230 E44230]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44230%num) _ N44230 Logic.eq_refl.
 have N44226:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44226%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 22 right;left;reflexivity).
 have [Q44226 E44226]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44226%num) _ N44226 Logic.eq_refl.
 have N44228:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44228%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 23 right;left;reflexivity).
 have [Q44228 E44228]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44228%num) _ N44228 Logic.eq_refl.
 have N44225:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44225%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 24 right;left;reflexivity).
 have [Q44225 E44225]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44225%num) _ N44225 Logic.eq_refl.
 have N44221:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44221%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 25 right;left;reflexivity).
 have [Q44221 E44221]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44221%num) _ N44221 Logic.eq_refl.
 have N44223:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44223%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 26 right;left;reflexivity).
 have [Q44223 E44223]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44223%num) _ N44223 Logic.eq_refl.
 have N44220:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44220%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 27 right;left;reflexivity).
 have [Q44220 E44220]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44220%num) _ N44220 Logic.eq_refl.
 have N44216:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44216%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 28 right;left;reflexivity).
 have [Q44216 E44216]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44216%num) _ N44216 Logic.eq_refl.
 have N44218:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44218%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 29 right;left;reflexivity).
 have [Q44218 E44218]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44218%num) _ N44218 Logic.eq_refl.
 have N44215:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44215%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 30 right;left;reflexivity).
 have [Q44215 E44215]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44215%num) _ N44215 Logic.eq_refl.
 have N44211:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44211%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 31 right;left;reflexivity).
 have [Q44211 E44211]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44211%num) _ N44211 Logic.eq_refl.
 have N44213:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44213%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 32 right;left;reflexivity).
 have [Q44213 E44213]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44213%num) _ N44213 Logic.eq_refl.
 have N44210:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44210%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 33 right;left;reflexivity).
 have [Q44210 E44210]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44210%num) _ N44210 Logic.eq_refl.
 have N44207:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44207%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 34 right;left;reflexivity).
 have [Q44207 E44207]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44207%num) _ N44207 Logic.eq_refl.
 have N44209:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44209%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 35 right;left;reflexivity).
 have [Q44209 E44209]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44209%num) _ N44209 Logic.eq_refl.
 have N44206:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44206%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 36 right;left;reflexivity).
 have [Q44206 E44206]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44206%num) _ N44206 Logic.eq_refl.
 have N44202:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44202%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 37 right;left;reflexivity).
 have [Q44202 E44202]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44202%num) _ N44202 Logic.eq_refl.
 have N44204:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44204%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 38 right;left;reflexivity).
 have [Q44204 E44204]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44204%num) _ N44204 Logic.eq_refl.
 have N44201:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44201%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 39 right;left;reflexivity).
 have [Q44201 E44201]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44201%num) _ N44201 Logic.eq_refl.
 have N44197:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44197%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 40 right;left;reflexivity).
 have [Q44197 E44197]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44197%num) _ N44197 Logic.eq_refl.
 have N44199:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44199%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 41 right;left;reflexivity).
 have [Q44199 E44199]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44199%num) _ N44199 Logic.eq_refl.
 have N44196:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44196%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 42 right;left;reflexivity).
 have [Q44196 E44196]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44196%num) _ N44196 Logic.eq_refl.
 have N44192:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44192%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 43 right;left;reflexivity).
 have [Q44192 E44192]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44192%num) _ N44192 Logic.eq_refl.
 have N44194:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44194%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 44 right;left;reflexivity).
 have [Q44194 E44194]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44194%num) _ N44194 Logic.eq_refl.
 have N44191:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44191%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 45 right;left;reflexivity).
 have [Q44191 E44191]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44191%num) _ N44191 Logic.eq_refl.
 have N44187:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44187%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 46 right;left;reflexivity).
 have [Q44187 E44187]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44187%num) _ N44187 Logic.eq_refl.
 have N44189:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44189%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 47 right;left;reflexivity).
 have [Q44189 E44189]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44189%num) _ N44189 Logic.eq_refl.
 have N44186:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44186%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 48 right;left;reflexivity).
 have [Q44186 E44186]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44186%num) _ N44186 Logic.eq_refl.
 have N44182:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44182%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 49 right;left;reflexivity).
 have [Q44182 E44182]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44182%num) _ N44182 Logic.eq_refl.
 have N44184:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44184%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 50 right;left;reflexivity).
 have [Q44184 E44184]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44184%num) _ N44184 Logic.eq_refl.
 have N44181:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44181%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 51 right;left;reflexivity).
 have [Q44181 E44181]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44181%num) _ N44181 Logic.eq_refl.
 have N44177:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44177%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 52 right;left;reflexivity).
 have [Q44177 E44177]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44177%num) _ N44177 Logic.eq_refl.
 have N44179:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44179%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 53 right;left;reflexivity).
 have [Q44179 E44179]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44179%num) _ N44179 Logic.eq_refl.
 have N44176:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44176%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 54 right;left;reflexivity).
 have [Q44176 E44176]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44176%num) _ N44176 Logic.eq_refl.
 have N44172:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44172%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 55 right;left;reflexivity).
 have [Q44172 E44172]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44172%num) _ N44172 Logic.eq_refl.
 have N44174:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44174%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 56 right;left;reflexivity).
 have [Q44174 E44174]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44174%num) _ N44174 Logic.eq_refl.
 have N44171:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44171%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 57 right;left;reflexivity).
 have [Q44171 E44171]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44171%num) _ N44171 Logic.eq_refl.
 have N44167:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44167%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 58 right;left;reflexivity).
 have [Q44167 E44167]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44167%num) _ N44167 Logic.eq_refl.
 have N44169:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44169%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 59 right;left;reflexivity).
 have [Q44169 E44169]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44169%num) _ N44169 Logic.eq_refl.
 have N44166:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44166%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 60 right;left;reflexivity).
 have [Q44166 E44166]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44166%num) _ N44166 Logic.eq_refl.
 have N44162:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44162%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 61 right;left;reflexivity).
 have [Q44162 E44162]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44162%num) _ N44162 Logic.eq_refl.
 have N44164:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44164%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 62 right;left;reflexivity).
 have [Q44164 E44164]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44164%num) _ N44164 Logic.eq_refl.
 have N44161:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44161%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 63 right;left;reflexivity).
 have [Q44161 E44161]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44161%num) _ N44161 Logic.eq_refl.
 have N44157:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44157%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 64 right;left;reflexivity).
 have [Q44157 E44157]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44157%num) _ N44157 Logic.eq_refl.
 have N44159:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44159%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 65 right;left;reflexivity).
 have [Q44159 E44159]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44159%num) _ N44159 Logic.eq_refl.
 have N44156:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44156%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 66 right;left;reflexivity).
 have [Q44156 E44156]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44156%num) _ N44156 Logic.eq_refl.
 have N44152:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44152%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 67 right;left;reflexivity).
 have [Q44152 E44152]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44152%num) _ N44152 Logic.eq_refl.
 have N44154:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44154%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 68 right;left;reflexivity).
 have [Q44154 E44154]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44154%num) _ N44154 Logic.eq_refl.
 have N44151:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44151%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 69 right;left;reflexivity).
 have [Q44151 E44151]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44151%num) _ N44151 Logic.eq_refl.
 have N44146:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44146%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 70 right;left;reflexivity).
 have [Q44146 E44146]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44146%num) _ N44146 Logic.eq_refl.
 have N44148:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44148%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 71 right;left;reflexivity).
 have [Q44148 E44148]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44148%num) _ N44148 Logic.eq_refl.
 have N44145:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44145%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 72 right;left;reflexivity).
 have [Q44145 E44145]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44145%num) _ N44145 Logic.eq_refl.
 have N44141:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44141%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 73 right;left;reflexivity).
 have [Q44141 E44141]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44141%num) _ N44141 Logic.eq_refl.
 have N44143:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44143%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 74 right;left;reflexivity).
 have [Q44143 E44143]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44143%num) _ N44143 Logic.eq_refl.
 have N44140:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44140%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 75 right;left;reflexivity).
 have [Q44140 E44140]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44140%num) _ N44140 Logic.eq_refl.
 have N44136:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44136%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 76 right;left;reflexivity).
 have [Q44136 E44136]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44136%num) _ N44136 Logic.eq_refl.
 have N44138:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44138%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 77 right;left;reflexivity).
 have [Q44138 E44138]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44138%num) _ N44138 Logic.eq_refl.
 have N44135:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44135%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 78 right;left;reflexivity).
 have [Q44135 E44135]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44135%num) _ N44135 Logic.eq_refl.
 have N44131:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44131%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 79 right;left;reflexivity).
 have [Q44131 E44131]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44131%num) _ N44131 Logic.eq_refl.
 have N44133:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44133%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 80 right;left;reflexivity).
 have [Q44133 E44133]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44133%num) _ N44133 Logic.eq_refl.
 have N44130:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44130%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 81 right;left;reflexivity).
 have [Q44130 E44130]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44130%num) _ N44130 Logic.eq_refl.
 have N44126:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44126%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 82 right;left;reflexivity).
 have [Q44126 E44126]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44126%num) _ N44126 Logic.eq_refl.
 have N44128:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44128%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 83 right;left;reflexivity).
 have [Q44128 E44128]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44128%num) _ N44128 Logic.eq_refl.
 have N44125:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44125%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 84 right;left;reflexivity).
 have [Q44125 E44125]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44125%num) _ N44125 Logic.eq_refl.
 have N44121:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44121%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 85 right;left;reflexivity).
 have [Q44121 E44121]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44121%num) _ N44121 Logic.eq_refl.
 have N44123:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44123%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 86 right;left;reflexivity).
 have [Q44123 E44123]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44123%num) _ N44123 Logic.eq_refl.
 have N44120:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44120%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 87 right;left;reflexivity).
 have [Q44120 E44120]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44120%num) _ N44120 Logic.eq_refl.
 have N44116:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44116%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 88 right;left;reflexivity).
 have [Q44116 E44116]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44116%num) _ N44116 Logic.eq_refl.
 have N44118:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44118%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 89 right;left;reflexivity).
 have [Q44118 E44118]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44118%num) _ N44118 Logic.eq_refl.
 have N44115:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44115%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 90 right;left;reflexivity).
 have [Q44115 E44115]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44115%num) _ N44115 Logic.eq_refl.
 have N44111:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44111%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 91 right;left;reflexivity).
 have [Q44111 E44111]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44111%num) _ N44111 Logic.eq_refl.
 have N44113:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44113%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 92 right;left;reflexivity).
 have [Q44113 E44113]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44113%num) _ N44113 Logic.eq_refl.
 have N44110:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44110%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 93 right;left;reflexivity).
 have [Q44110 E44110]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44110%num) _ N44110 Logic.eq_refl.
 have N44106:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44106%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 94 right;left;reflexivity).
 have [Q44106 E44106]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44106%num) _ N44106 Logic.eq_refl.
 have N44108:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44108%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 95 right;left;reflexivity).
 have [Q44108 E44108]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44108%num) _ N44108 Logic.eq_refl.
 have N44105:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44105%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 96 right;left;reflexivity).
 have [Q44105 E44105]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44105%num) _ N44105 Logic.eq_refl.
 have N44101:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44101%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 97 right;left;reflexivity).
 have [Q44101 E44101]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44101%num) _ N44101 Logic.eq_refl.
 have N44103:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44103%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 98 right;left;reflexivity).
 have [Q44103 E44103]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44103%num) _ N44103 Logic.eq_refl.
 have N44100:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44100%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 99 right;left;reflexivity).
 have [Q44100 E44100]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44100%num) _ N44100 Logic.eq_refl.
 have N44096:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44096%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 100 right;left;reflexivity).
 have [Q44096 E44096]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44096%num) _ N44096 Logic.eq_refl.
 have N44098:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44098%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 101 right;left;reflexivity).
 have [Q44098 E44098]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44098%num) _ N44098 Logic.eq_refl.
 have N44095:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44095%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 102 right;left;reflexivity).
 have [Q44095 E44095]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44095%num) _ N44095 Logic.eq_refl.
 have N44091:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44091%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 103 right;left;reflexivity).
 have [Q44091 E44091]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44091%num) _ N44091 Logic.eq_refl.
 have N44093:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44093%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 104 right;left;reflexivity).
 have [Q44093 E44093]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44093%num) _ N44093 Logic.eq_refl.
 have N44090:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44090%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 105 right;left;reflexivity).
 have [Q44090 E44090]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44090%num) _ N44090 Logic.eq_refl.
 have N44086:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44086%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 106 right;left;reflexivity).
 have [Q44086 E44086]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44086%num) _ N44086 Logic.eq_refl.
 have N44088:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44088%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 107 right;left;reflexivity).
 have [Q44088 E44088]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44088%num) _ N44088 Logic.eq_refl.
 have N44085:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44085%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 108 right;left;reflexivity).
 have [Q44085 E44085]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44085%num) _ N44085 Logic.eq_refl.
 have N44081:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44081%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 109 right;left;reflexivity).
 have [Q44081 E44081]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44081%num) _ N44081 Logic.eq_refl.
 have N44083:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44083%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 110 right;left;reflexivity).
 have [Q44083 E44083]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44083%num) _ N44083 Logic.eq_refl.
 have N44080:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44080%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 111 right;left;reflexivity).
 have [Q44080 E44080]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44080%num) _ N44080 Logic.eq_refl.
 have N44079:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44079%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 112 right;left;reflexivity).
 have [Q44079 E44079]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44079%num) _ N44079 Logic.eq_refl.
 have N44078:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (44078%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 113 right;left;reflexivity).
 have [Q44078 E44078]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (44078%num) _ N44078 Logic.eq_refl.
 have N42046:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (42046%num) _ ltac:(apply MscratchReadBindings.MscratchReadBindings.pending;unfold MscratchReadBindings.MscratchReadBindings.statements;do 114 right;left;reflexivity).
 have [Q42046 E42046]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (42046%num) _ N42046 Logic.eq_refl.
 have AddrType:TE.vtyp (43683%num) te=Fuint 12 by exact Q43683.
 have AddrWidth:size (Store.acc (43683%num) store)= 12 by rewrite Address size_from_nat.
 have OldWidth:size (firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (41899%num) store))=64 by rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 change (Store.acc (44114%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (ones 64)) in E44114.
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_ones 64)) in E44114.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44112. rewrite T41899 T44114 in E44112.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.and_value _ _ _ _ T41899 T44114) E44114 fit_and_ones in E44112.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 12 [:: false; true; false; false; true; false; false; false; true; true; true; true] (from_nat 12 3858) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44261.
 rewrite Address in E44261.
 change (Store.acc (44261%num) store=[::false]) in E44261.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44256. rewrite T44260 in E44256.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44260) E44261 in E44256.
 change (Store.acc (44256%num) store=zeros 64) in E44256.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 9 [:: false; false; false; false; false; false; false; true; true] (from_nat 12 384) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44258.
 rewrite Address in E44258.
 change (Store.acc (44258%num) store=[::false]) in E44258.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44255. rewrite T44257 in E44255.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44257) E44258 in E44255.
 change (Store.acc (44255%num) store=zeros 64) in E44255.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44251. rewrite T44256 T44255 in E44251.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44256 T44255) E44256 E44255 in E44251.
 change (Store.acc (44251%num) store=zeros 64) in E44251.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: true; false; false; false; true; true; false; true; true; true] (from_nat 12 945) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44253.
 rewrite Address in E44253.
 change (Store.acc (44253%num) store=[::false]) in E44253.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44250. rewrite T44252 in E44250.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44252) E44253 in E44250.
 change (Store.acc (44250%num) store=zeros 64) in E44250.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44246. rewrite T44251 T44250 in E44246.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44251 T44250) E44251 E44250 in E44246.
 change (Store.acc (44246%num) store=zeros 64) in E44246.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: false; true; false; false; false; true; false; true; true; true] (from_nat 12 930) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44248.
 rewrite Address in E44248.
 change (Store.acc (44248%num) store=[::false]) in E44248.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44245. rewrite T44247 in E44245.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44247) E44248 in E44245.
 change (Store.acc (44245%num) store=zeros 64) in E44245.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44241. rewrite T44246 T44245 in E44241.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44246 T44245) E44246 E44245 in E44241.
 change (Store.acc (44241%num) store=zeros 64) in E44241.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 9 [:: false; false; false; false; false; false; true; false; true] (from_nat 12 320) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44243.
 rewrite Address in E44243.
 change (Store.acc (44243%num) store=[::false]) in E44243.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44240. rewrite T44242 in E44240.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44242) E44243 in E44240.
 change (Store.acc (44240%num) store=zeros 64) in E44240.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44236. rewrite T44241 T44240 in E44236.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44241 T44240) E44241 E44240 in E44236.
 change (Store.acc (44236%num) store=zeros 64) in E44236.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: false; true; false; false; false; false; false; false; true; true] (from_nat 12 770) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44238.
 rewrite Address in E44238.
 change (Store.acc (44238%num) store=[::false]) in E44238.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44235. rewrite T44237 in E44235.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44237) E44238 in E44235.
 change (Store.acc (44235%num) store=zeros 64) in E44235.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44231. rewrite T44236 T44235 in E44231.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44236 T44235) E44236 E44235 in E44231.
 change (Store.acc (44231%num) store=zeros 64) in E44231.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 9 [:: true; false; true; false; false; false; false; false; true] (from_nat 12 261) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44233.
 rewrite Address in E44233.
 change (Store.acc (44233%num) store=[::false]) in E44233.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44230. rewrite T44232 in E44230.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44232) E44233 in E44230.
 change (Store.acc (44230%num) store=zeros 64) in E44230.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44226. rewrite T44231 T44230 in E44226.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44231 T44230) E44231 E44230 in E44226.
 change (Store.acc (44226%num) store=zeros 64) in E44226.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 9 [:: true; false; false; false; false; false; true; false; true] (from_nat 12 321) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44228.
 rewrite Address in E44228.
 change (Store.acc (44228%num) store=[::false]) in E44228.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44225. rewrite T44227 in E44225.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44227) E44228 in E44225.
 change (Store.acc (44225%num) store=zeros 64) in E44225.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44221. rewrite T44226 T44225 in E44221.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44226 T44225) E44226 E44225 in E44221.
 change (Store.acc (44221%num) store=zeros 64) in E44221.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: false; true; false; false; false; false; true; false; true; true] (from_nat 12 834) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44223.
 rewrite Address in E44223.
 change (Store.acc (44223%num) store=[::false]) in E44223.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44220. rewrite T44222 in E44220.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44222) E44223 in E44220.
 change (Store.acc (44220%num) store=zeros 64) in E44220.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44216. rewrite T44221 T44220 in E44216.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44221 T44220) E44221 E44220 in E44216.
 change (Store.acc (44216%num) store=zeros 64) in E44216.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: false; true; true; false; false; false; false; false; true; true] (from_nat 12 774) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44218.
 rewrite Address in E44218.
 change (Store.acc (44218%num) store=[::false]) in E44218.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44215. rewrite T44217 in E44215.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44217) E44218 in E44215.
 change (Store.acc (44215%num) store=zeros 64) in E44215.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44211. rewrite T44216 T44215 in E44211.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44216 T44215) E44216 E44215 in E44211.
 change (Store.acc (44211%num) store=zeros 64) in E44211.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 12 [:: true; false; false; false; true; false; false; false; true; true; true; true] (from_nat 12 3857) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44213.
 rewrite Address in E44213.
 change (Store.acc (44213%num) store=[::false]) in E44213.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44210. rewrite T44212 in E44210.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44212) E44213 in E44210.
 change (Store.acc (44210%num) store=zeros 64) in E44210.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44207. rewrite T44211 T44210 in E44207.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44211 T44210) E44211 E44210 in E44207.
 change (Store.acc (44207%num) store=zeros 64) in E44207.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 9 [:: false; false; true; false; false; false; false; false; true] (from_nat 12 260) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44209.
 rewrite Address in E44209.
 change (Store.acc (44209%num) store=[::false]) in E44209.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44206. rewrite T44208 in E44206.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44208) E44209 in E44206.
 change (Store.acc (44206%num) store=zeros 64) in E44206.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44202. rewrite T44207 T44206 in E44202.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44207 T44206) E44207 E44206 in E44202.
 change (Store.acc (44202%num) store=zeros 64) in E44202.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 9 [:: false; false; true; false; false; false; true; false; true] (from_nat 12 324) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44204.
 rewrite Address in E44204.
 change (Store.acc (44204%num) store=[::false]) in E44204.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44201. rewrite T44203 in E44201.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E44204 in E44201.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44201. rewrite T44203 in E44201.
 change (Store.acc (44201%num) store=zeros 12) in E44201.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44197. rewrite T44202 T44201 in E44197.
 rewrite LoExpressionFacts.value_binary !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E44202 E44201 in E44197.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44197. rewrite T44202 T44201 in E44197.
 change (Store.acc (44197%num) store=zeros 64) in E44197.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 9 [:: false; false; false; false; false; false; false; false; true] (from_nat 12 256) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44199.
 rewrite Address in E44199.
 change (Store.acc (44199%num) store=[::false]) in E44199.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44196. rewrite T44198 in E44196.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44198) E44199 in E44196.
 change (Store.acc (44196%num) store=zeros 64) in E44196.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44192. rewrite T44197 T44196 in E44192.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44197 T44196) E44197 E44196 in E44192.
 change (Store.acc (44192%num) store=zeros 64) in E44192.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: true; false; true; false; false; false; false; false; true; true] (from_nat 12 773) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44194.
 rewrite Address in E44194.
 change (Store.acc (44194%num) store=[::false]) in E44194.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44191. rewrite T44193 in E44191.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44193) E44194 in E44191.
 change (Store.acc (44191%num) store=zeros 64) in E44191.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44187. rewrite T44192 T44191 in E44187.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44192 T44191) E44192 E44191 in E44187.
 change (Store.acc (44187%num) store=zeros 64) in E44187.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: false; false; true; false; false; false; false; false; true; true] (from_nat 12 772) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44189.
 rewrite Address in E44189.
 change (Store.acc (44189%num) store=[::false]) in E44189.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44186. rewrite T44188 in E44186.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44188) E44189 in E44186.
 change (Store.acc (44186%num) store=zeros 64) in E44186.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44182. rewrite T44187 T44186 in E44182.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44187 T44186) E44187 E44186 in E44182.
 change (Store.acc (44182%num) store=zeros 64) in E44182.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 12 [:: true; false; false; false; false; false; false; false; true; true; false; true] (from_nat 12 2817) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44184.
 rewrite Address in E44184.
 change (Store.acc (44184%num) store=[::false]) in E44184.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44181. rewrite T44183 in E44181.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44183) E44184 in E44181.
 change (Store.acc (44181%num) store=zeros 64) in E44181.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44177. rewrite T44182 T44181 in E44177.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44182 T44181) E44182 E44181 in E44177.
 change (Store.acc (44177%num) store=zeros 64) in E44177.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: true; true; false; false; true; true; false; true; true; true] (from_nat 12 947) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44179.
 rewrite Address in E44179.
 change (Store.acc (44179%num) store=[::false]) in E44179.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44176. rewrite T44178 in E44176.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44178) E44179 in E44176.
 change (Store.acc (44176%num) store=zeros 64) in E44176.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44172. rewrite T44177 T44176 in E44172.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44177 T44176) E44177 E44176 in E44172.
 change (Store.acc (44172%num) store=zeros 64) in E44172.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 9 [:: true; true; false; false; false; false; true; false; true] (from_nat 12 323) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44174.
 rewrite Address in E44174.
 change (Store.acc (44174%num) store=[::false]) in E44174.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44171. rewrite T44173 in E44171.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44173) E44174 in E44171.
 change (Store.acc (44171%num) store=zeros 64) in E44171.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44167. rewrite T44172 T44171 in E44167.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44172 T44171) E44172 E44171 in E44167.
 change (Store.acc (44167%num) store=zeros 64) in E44167.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: true; false; false; false; false; false; false; false; true; true] (from_nat 12 769) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44169.
 rewrite Address in E44169.
 change (Store.acc (44169%num) store=[::false]) in E44169.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44166. rewrite T44168 in E44166.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44168) E44169 in E44166.
 change (Store.acc (44166%num) store=zeros 64) in E44166.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44162. rewrite T44167 T44166 in E44162.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44167 T44166) E44167 E44166 in E44162.
 change (Store.acc (44162%num) store=zeros 64) in E44162.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: false; false; false; false; false; false; false; false; true; true] (from_nat 12 768) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44164.
 rewrite Address in E44164.
 change (Store.acc (44164%num) store=[::false]) in E44164.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44161. rewrite T44163 in E44161.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44163) E44164 in E44161.
 change (Store.acc (44161%num) store=zeros 64) in E44161.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44157. rewrite T44162 T44161 in E44157.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44162 T44161) E44162 E44161 in E44157.
 change (Store.acc (44157%num) store=zeros 64) in E44157.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 12 [:: false; false; false; false; false; false; false; false; true; true; false; true] (from_nat 12 2816) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44159.
 rewrite Address in E44159.
 change (Store.acc (44159%num) store=[::false]) in E44159.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44156. rewrite T44158 in E44156.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44158) E44159 in E44156.
 change (Store.acc (44156%num) store=zeros 64) in E44156.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44152. rewrite T44157 T44156 in E44152.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44157 T44156) E44157 E44156 in E44152.
 change (Store.acc (44152%num) store=zeros 64) in E44152.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: false; false; false; false; true; true; false; true; true; true] (from_nat 12 944) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44154.
 rewrite Address in E44154.
 change (Store.acc (44154%num) store=[::false]) in E44154.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44151. rewrite T44153 in E44151.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44153) E44154 in E44151.
 change (Store.acc (44151%num) store=zeros 64) in E44151.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44146. rewrite T44152 T44151 in E44146.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44152 T44151) E44152 E44151 in E44146.
 change (Store.acc (44146%num) store=zeros 64) in E44146.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: false; false; true; false; false; false; true; false; true; true] (from_nat 12 836) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44148.
 rewrite Address in E44148.
 change (Store.acc (44148%num) store=[::false]) in E44148.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44145. rewrite T44147 in E44145.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44147) E44148 in E44145.
 change (Store.acc (44145%num) store=zeros 64) in E44145.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44141. rewrite T44146 T44145 in E44141.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44146 T44145) E44146 E44145 in E44141.
 change (Store.acc (44141%num) store=zeros 64) in E44141.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 12 [:: false; true; false; false; false; false; false; false; true; true; false; true] (from_nat 12 2818) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44143.
 rewrite Address in E44143.
 change (Store.acc (44143%num) store=[::false]) in E44143.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44140. rewrite T44142 in E44140.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44142) E44143 in E44140.
 change (Store.acc (44140%num) store=zeros 64) in E44140.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44136. rewrite T44141 T44140 in E44136.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44141 T44140) E44141 E44140 in E44136.
 change (Store.acc (44136%num) store=zeros 64) in E44136.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: true; true; false; false; false; true; false; true; true; true] (from_nat 12 931) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44138.
 rewrite Address in E44138.
 change (Store.acc (44138%num) store=[::false]) in E44138.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44135. rewrite T44137 in E44135.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44137) E44138 in E44135.
 change (Store.acc (44135%num) store=zeros 64) in E44135.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44131. rewrite T44136 T44135 in E44131.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44136 T44135) E44136 E44135 in E44131.
 change (Store.acc (44131%num) store=zeros 64) in E44131.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: true; true; false; false; false; false; false; false; true; true] (from_nat 12 771) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44133.
 rewrite Address in E44133.
 change (Store.acc (44133%num) store=[::false]) in E44133.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44130. rewrite T44132 in E44130.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44132) E44133 in E44130.
 change (Store.acc (44130%num) store=zeros 64) in E44130.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44126. rewrite T44131 T44130 in E44126.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44131 T44130) E44131 E44130 in E44126.
 change (Store.acc (44126%num) store=zeros 64) in E44126.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: false; true; false; false; true; true; false; true; true; true] (from_nat 12 946) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44128.
 rewrite Address in E44128.
 change (Store.acc (44128%num) store=[::false]) in E44128.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44125. rewrite T44127 in E44125.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44127) E44128 in E44125.
 change (Store.acc (44125%num) store=zeros 64) in E44125.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44121. rewrite T44126 T44125 in E44121.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44126 T44125) E44126 E44125 in E44121.
 change (Store.acc (44121%num) store=zeros 64) in E44121.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 12 [:: true; true; false; false; true; false; false; false; true; true; true; true] (from_nat 12 3859) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44123.
 rewrite Address in E44123.
 change (Store.acc (44123%num) store=[::false]) in E44123.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44120. rewrite T44122 in E44120.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44122) E44123 in E44120.
 change (Store.acc (44120%num) store=zeros 64) in E44120.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44116. rewrite T44121 T44120 in E44116.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44121 T44120) E44121 E44120 in E44116.
 change (Store.acc (44116%num) store=zeros 64) in E44116.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: true; false; false; false; false; true; false; true; true; true] (from_nat 12 929) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44118.
 rewrite Address in E44118.
 change (Store.acc (44118%num) store=[::false]) in E44118.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44115. rewrite T44117 in E44115.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44117) E44118 in E44115.
 change (Store.acc (44115%num) store=zeros 64) in E44115.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44111. rewrite T44116 T44115 in E44111.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44116 T44115) E44116 E44115 in E44111.
 change (Store.acc (44111%num) store=zeros 64) in E44111.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: false; false; false; false; false; false; true; false; true; true] (from_nat 12 832) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44113.
 rewrite Address in E44113.
 change (Store.acc (44113%num) store=[::true]) in E44113.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44110. rewrite T44112 in E44110.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44112) E44113 in E44110.
 change (Store.acc (44110%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (44112%num) store)) in E44110.
 rewrite E44112 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E44110.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44106. rewrite T44111 T44110 in E44106.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44111 T44110) E44111 E44110 in E44106.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_zero_left _ OldWidth) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E44106.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 12 [:: false; false; true; false; true; false; false; false; true; true; true; true] (from_nat 12 3860) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44108.
 rewrite Address in E44108.
 change (Store.acc (44108%num) store=[::false]) in E44108.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44105. rewrite T44107 in E44105.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44107) E44108 in E44105.
 change (Store.acc (44105%num) store=zeros 64) in E44105.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44101. rewrite T44106 T44105 in E44101.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44106 T44105) E44106 E44105 in E44101.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_zero_right _ OldWidth) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E44101.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: true; false; false; false; false; false; true; false; true; true] (from_nat 12 833) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44103.
 rewrite Address in E44103.
 change (Store.acc (44103%num) store=[::false]) in E44103.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44100. rewrite T44102 in E44100.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44102) E44103 in E44100.
 change (Store.acc (44100%num) store=zeros 64) in E44100.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44096. rewrite T44101 T44100 in E44096.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44101 T44100) E44101 E44100 in E44096.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_zero_right _ OldWidth) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E44096.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: true; true; false; false; false; false; true; false; true; true] (from_nat 12 835) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44098.
 rewrite Address in E44098.
 change (Store.acc (44098%num) store=[::false]) in E44098.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44095. rewrite T44097 in E44095.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44097) E44098 in E44095.
 change (Store.acc (44095%num) store=zeros 64) in E44095.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44091. rewrite T44096 T44095 in E44091.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44096 T44095) E44096 E44095 in E44091.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_zero_right _ OldWidth) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E44091.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 9 [:: false; true; true; false; false; false; false; false; true] (from_nat 12 262) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44093.
 rewrite Address in E44093.
 change (Store.acc (44093%num) store=[::false]) in E44093.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44090. rewrite T44092 in E44090.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44092) E44093 in E44090.
 change (Store.acc (44090%num) store=zeros 64) in E44090.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44086. rewrite T44091 T44090 in E44086.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44091 T44090) E44091 E44090 in E44086.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_zero_right _ OldWidth) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E44086.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 10 [:: false; false; false; false; false; true; false; true; true; true] (from_nat 12 928) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44088.
 rewrite Address in E44088.
 change (Store.acc (44088%num) store=[::false]) in E44088.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44085. rewrite T44087 in E44085.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44087) E44088 in E44085.
 change (Store.acc (44085%num) store=zeros 64) in E44085.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44081. rewrite T44086 T44085 in E44081.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44086 T44085) E44086 E44085 in E44081.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_zero_right _ OldWidth) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E44081.
 rewrite (UIntLiteralComparison.UIntLiteralComparison.normalized (43683%num) 12 9 [:: false; true; false; false; false; false; true; false; true] (from_nat 12 322) store te AddrType AddrWidth ltac:(reflexivity) ltac:(reflexivity) ltac:(vm_compute;reflexivity)) in E44083.
 rewrite Address in E44083.
 change (Store.acc (44083%num) store=[::false]) in E44083.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44080. rewrite T44082 in E44080.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.mux_zero _ _ _ _ T44082) E44083 in E44080.
 change (Store.acc (44080%num) store=zeros 64) in E44080.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44079. rewrite T44081 T44080 in E44079.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_value _ _ _ _ T44081 T44080) E44081 E44080 in E44079.
 rewrite (NutProof.MscratchWDataMath.MscratchWDataMath.or_zero_right _ OldWidth) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E44079.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E44078. rewrite T44079 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E44079 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E44078.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E42046. rewrite T44078 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref E44078 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in E42046.
 exact E42046.
Qed.
Print Assumptions selected_read.
End MscratchReadMath.
