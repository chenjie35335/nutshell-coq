From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualSelectedNodeEquations ReferenceMscratchCSRRWIZimmBindings NutCoreValidIfTypeTable NutCoreValidIfEdgeTypes TypeFlowCertificates ParameterizedRFTransitionCone LoExpressionFacts.

Module ReferenceMisaCSRRWIZimm.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Local Opaque NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_result.
Lemma instruction_wire_type {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : TE.vtyp (9773%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 32.
Proof.
 destruct NutCoreValidIfTypeTable.NutCoreValidIfTypeTable.canonical_success as [table Run].
 have Check:=NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.canonical_wire. unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.checked_wire in Check.
 rewrite Run in Check. move/eqP:Check=>Found.
 exact (NutCoreValidIfEdgeTypes.NutCoreValidIfEdgeTypes.view_canonical_agreement view table Run (9773%num) (Fuint 32) Found).
Qed.
Theorem actual_csrrwi_zimm_one {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (9772%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 Store.acc (14936%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true;true;false;false;true;true;true;false;false;false;false;false;true;false;true;true;false;false;false;false;true;false;false;false;false;false;false;false;true;true;false;false] ->
 Store.acc (21679%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true;false;false;false;false].
Proof.
 move=> Valid Instruction.
 pose te:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view. pose store:=firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
 have Facts:=ActualSelectedNodeEquations.ActualSelectedNodeEquations.selected view NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.source_nodes NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.pending.
 have Get:=proj1 (List.Forall_forall _ _) Facts.
 have TypeEquations:=TypeFlowCertificates.formal_node_equations_give_type_equations choices phase [::] te store NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements Facts.
 have Front:TypeFlowCertificates.frontier_type_facts te NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.frontier.
 { unfold TypeFlowCertificates.frontier_type_facts,NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.frontier. constructor; first exact (instruction_wire_type view). constructor. }
 have Types1:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.frontier NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets1 (Fuint 1) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.cert1.
 have T15269:=Types1 (15269%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets1;do 0 right;left;reflexivity).
 have T15276:=Types1 (15276%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets1;do 1 right;left;reflexivity).
 have T16207:=Types1 (16207%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets1;do 2 right;left;reflexivity).
 have T17133:=Types1 (17133%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets1;do 3 right;left;reflexivity).
 have Types5:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.frontier NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5 (Fuint 5) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.cert5.
 have T40184:=Types5 (40184%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 0 right;left;reflexivity).
 have T40186:=Types5 (40186%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 1 right;left;reflexivity).
 have T40188:=Types5 (40188%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 2 right;left;reflexivity).
 have T40190:=Types5 (40190%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 3 right;left;reflexivity).
 have T40192:=Types5 (40192%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 4 right;left;reflexivity).
 have T40194:=Types5 (40194%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 5 right;left;reflexivity).
 have T40196:=Types5 (40196%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 6 right;left;reflexivity).
 have T40198:=Types5 (40198%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 7 right;left;reflexivity).
 have T40200:=Types5 (40200%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 8 right;left;reflexivity).
 have T40202:=Types5 (40202%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 9 right;left;reflexivity).
 have T40204:=Types5 (40204%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 10 right;left;reflexivity).
 have T40206:=Types5 (40206%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 11 right;left;reflexivity).
 have T40208:=Types5 (40208%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 12 right;left;reflexivity).
 have T40210:=Types5 (40210%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 13 right;left;reflexivity).
 have T40212:=Types5 (40212%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 14 right;left;reflexivity).
 have T40214:=Types5 (40214%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 15 right;left;reflexivity).
 have T40216:=Types5 (40216%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 16 right;left;reflexivity).
 have T40218:=Types5 (40218%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 17 right;left;reflexivity).
 have T40220:=Types5 (40220%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 18 right;left;reflexivity).
 have T40222:=Types5 (40222%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 19 right;left;reflexivity).
 have T40224:=Types5 (40224%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 20 right;left;reflexivity).
 have T40226:=Types5 (40226%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 21 right;left;reflexivity).
 have T40228:=Types5 (40228%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 22 right;left;reflexivity).
 have T40230:=Types5 (40230%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 23 right;left;reflexivity).
 have T40232:=Types5 (40232%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 24 right;left;reflexivity).
 have T40234:=Types5 (40234%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 25 right;left;reflexivity).
 have T40236:=Types5 (40236%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 26 right;left;reflexivity).
 have T40238:=Types5 (40238%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 27 right;left;reflexivity).
 have T40240:=Types5 (40240%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 28 right;left;reflexivity).
 have T40242:=Types5 (40242%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 29 right;left;reflexivity).
 have T40244:=Types5 (40244%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 30 right;left;reflexivity).
 have T40246:=Types5 (40246%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 31 right;left;reflexivity).
 have T40248:=Types5 (40248%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 32 right;left;reflexivity).
 have T40250:=Types5 (40250%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 33 right;left;reflexivity).
 have T40252:=Types5 (40252%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 34 right;left;reflexivity).
 have T40254:=Types5 (40254%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 35 right;left;reflexivity).
 have T40256:=Types5 (40256%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 36 right;left;reflexivity).
 have T40258:=Types5 (40258%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 37 right;left;reflexivity).
 have T40260:=Types5 (40260%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 38 right;left;reflexivity).
 have T40262:=Types5 (40262%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 39 right;left;reflexivity).
 have T40264:=Types5 (40264%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 40 right;left;reflexivity).
 have T40266:=Types5 (40266%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 41 right;left;reflexivity).
 have T40268:=Types5 (40268%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 42 right;left;reflexivity).
 have T40270:=Types5 (40270%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 43 right;left;reflexivity).
 have T40272:=Types5 (40272%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 44 right;left;reflexivity).
 have T40274:=Types5 (40274%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 45 right;left;reflexivity).
 have T40276:=Types5 (40276%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 46 right;left;reflexivity).
 have T40278:=Types5 (40278%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 47 right;left;reflexivity).
 have T40280:=Types5 (40280%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 48 right;left;reflexivity).
 have T40282:=Types5 (40282%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 49 right;left;reflexivity).
 have T40284:=Types5 (40284%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 50 right;left;reflexivity).
 have T40286:=Types5 (40286%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 51 right;left;reflexivity).
 have T40288:=Types5 (40288%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 52 right;left;reflexivity).
 have T40290:=Types5 (40290%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 53 right;left;reflexivity).
 have T40292:=Types5 (40292%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 54 right;left;reflexivity).
 have T40294:=Types5 (40294%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 55 right;left;reflexivity).
 have T40296:=Types5 (40296%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 56 right;left;reflexivity).
 have T40298:=Types5 (40298%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 57 right;left;reflexivity).
 have T40300:=Types5 (40300%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 58 right;left;reflexivity).
 have T40302:=Types5 (40302%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 59 right;left;reflexivity).
 have T40304:=Types5 (40304%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 60 right;left;reflexivity).
 have T40306:=Types5 (40306%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 61 right;left;reflexivity).
 have T40308:=Types5 (40308%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 62 right;left;reflexivity).
 have T40310:=Types5 (40310%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 63 right;left;reflexivity).
 have T40312:=Types5 (40312%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 64 right;left;reflexivity).
 have T40314:=Types5 (40314%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 65 right;left;reflexivity).
 have T40316:=Types5 (40316%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 66 right;left;reflexivity).
 have T40318:=Types5 (40318%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 67 right;left;reflexivity).
 have T40320:=Types5 (40320%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 68 right;left;reflexivity).
 have T40322:=Types5 (40322%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 69 right;left;reflexivity).
 have T40324:=Types5 (40324%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 70 right;left;reflexivity).
 have T40326:=Types5 (40326%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 71 right;left;reflexivity).
 have T40328:=Types5 (40328%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 72 right;left;reflexivity).
 have T40330:=Types5 (40330%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 73 right;left;reflexivity).
 have T40332:=Types5 (40332%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 74 right;left;reflexivity).
 have T40334:=Types5 (40334%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 75 right;left;reflexivity).
 have T40336:=Types5 (40336%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 76 right;left;reflexivity).
 have T40338:=Types5 (40338%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 77 right;left;reflexivity).
 have T40340:=Types5 (40340%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 78 right;left;reflexivity).
 have T40342:=Types5 (40342%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 79 right;left;reflexivity).
 have T40344:=Types5 (40344%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 80 right;left;reflexivity).
 have T40346:=Types5 (40346%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 81 right;left;reflexivity).
 have T40348:=Types5 (40348%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 82 right;left;reflexivity).
 have T40350:=Types5 (40350%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 83 right;left;reflexivity).
 have T40352:=Types5 (40352%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 84 right;left;reflexivity).
 have T40354:=Types5 (40354%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 85 right;left;reflexivity).
 have T40356:=Types5 (40356%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 86 right;left;reflexivity).
 have T40358:=Types5 (40358%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 87 right;left;reflexivity).
 have T40360:=Types5 (40360%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 88 right;left;reflexivity).
 have T40362:=Types5 (40362%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 89 right;left;reflexivity).
 have T40364:=Types5 (40364%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 90 right;left;reflexivity).
 have T40365:=Types5 (40365%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 91 right;left;reflexivity).
 have T40363:=Types5 (40363%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 92 right;left;reflexivity).
 have T40361:=Types5 (40361%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 93 right;left;reflexivity).
 have T40359:=Types5 (40359%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 94 right;left;reflexivity).
 have T40357:=Types5 (40357%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 95 right;left;reflexivity).
 have T40355:=Types5 (40355%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 96 right;left;reflexivity).
 have T40353:=Types5 (40353%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 97 right;left;reflexivity).
 have T40351:=Types5 (40351%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 98 right;left;reflexivity).
 have T40349:=Types5 (40349%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 99 right;left;reflexivity).
 have T40347:=Types5 (40347%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 100 right;left;reflexivity).
 have T40345:=Types5 (40345%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 101 right;left;reflexivity).
 have T40343:=Types5 (40343%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 102 right;left;reflexivity).
 have T40341:=Types5 (40341%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 103 right;left;reflexivity).
 have T40339:=Types5 (40339%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 104 right;left;reflexivity).
 have T40337:=Types5 (40337%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 105 right;left;reflexivity).
 have T40335:=Types5 (40335%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 106 right;left;reflexivity).
 have T40333:=Types5 (40333%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 107 right;left;reflexivity).
 have T40331:=Types5 (40331%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 108 right;left;reflexivity).
 have T40329:=Types5 (40329%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 109 right;left;reflexivity).
 have T40327:=Types5 (40327%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 110 right;left;reflexivity).
 have T40325:=Types5 (40325%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 111 right;left;reflexivity).
 have T40323:=Types5 (40323%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 112 right;left;reflexivity).
 have T40321:=Types5 (40321%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 113 right;left;reflexivity).
 have T40319:=Types5 (40319%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 114 right;left;reflexivity).
 have T40317:=Types5 (40317%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 115 right;left;reflexivity).
 have T40315:=Types5 (40315%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 116 right;left;reflexivity).
 have T40313:=Types5 (40313%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 117 right;left;reflexivity).
 have T40311:=Types5 (40311%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 118 right;left;reflexivity).
 have T40309:=Types5 (40309%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 119 right;left;reflexivity).
 have T40307:=Types5 (40307%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 120 right;left;reflexivity).
 have T40305:=Types5 (40305%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 121 right;left;reflexivity).
 have T40303:=Types5 (40303%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 122 right;left;reflexivity).
 have T40301:=Types5 (40301%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 123 right;left;reflexivity).
 have T40299:=Types5 (40299%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 124 right;left;reflexivity).
 have T40297:=Types5 (40297%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 125 right;left;reflexivity).
 have T40295:=Types5 (40295%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 126 right;left;reflexivity).
 have T40293:=Types5 (40293%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 127 right;left;reflexivity).
 have T40291:=Types5 (40291%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 128 right;left;reflexivity).
 have T40289:=Types5 (40289%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 129 right;left;reflexivity).
 have T40287:=Types5 (40287%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 130 right;left;reflexivity).
 have T40285:=Types5 (40285%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 131 right;left;reflexivity).
 have T40283:=Types5 (40283%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 132 right;left;reflexivity).
 have T40281:=Types5 (40281%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 133 right;left;reflexivity).
 have T40279:=Types5 (40279%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 134 right;left;reflexivity).
 have T40277:=Types5 (40277%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 135 right;left;reflexivity).
 have T40275:=Types5 (40275%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 136 right;left;reflexivity).
 have T40273:=Types5 (40273%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 137 right;left;reflexivity).
 have T40271:=Types5 (40271%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 138 right;left;reflexivity).
 have T40269:=Types5 (40269%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 139 right;left;reflexivity).
 have T40267:=Types5 (40267%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 140 right;left;reflexivity).
 have T40265:=Types5 (40265%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 141 right;left;reflexivity).
 have T40263:=Types5 (40263%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 142 right;left;reflexivity).
 have T40261:=Types5 (40261%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 143 right;left;reflexivity).
 have T40259:=Types5 (40259%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 144 right;left;reflexivity).
 have T40257:=Types5 (40257%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 145 right;left;reflexivity).
 have T40255:=Types5 (40255%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 146 right;left;reflexivity).
 have T40253:=Types5 (40253%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 147 right;left;reflexivity).
 have T40251:=Types5 (40251%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 148 right;left;reflexivity).
 have T40249:=Types5 (40249%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 149 right;left;reflexivity).
 have T40247:=Types5 (40247%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 150 right;left;reflexivity).
 have T40245:=Types5 (40245%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 151 right;left;reflexivity).
 have T40243:=Types5 (40243%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 152 right;left;reflexivity).
 have T40241:=Types5 (40241%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 153 right;left;reflexivity).
 have T40239:=Types5 (40239%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 154 right;left;reflexivity).
 have T40237:=Types5 (40237%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 155 right;left;reflexivity).
 have T40235:=Types5 (40235%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 156 right;left;reflexivity).
 have T40233:=Types5 (40233%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 157 right;left;reflexivity).
 have T40231:=Types5 (40231%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 158 right;left;reflexivity).
 have T40229:=Types5 (40229%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 159 right;left;reflexivity).
 have T40227:=Types5 (40227%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 160 right;left;reflexivity).
 have T40225:=Types5 (40225%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 161 right;left;reflexivity).
 have T40223:=Types5 (40223%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 162 right;left;reflexivity).
 have T40221:=Types5 (40221%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 163 right;left;reflexivity).
 have T40219:=Types5 (40219%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 164 right;left;reflexivity).
 have T40217:=Types5 (40217%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 165 right;left;reflexivity).
 have T40215:=Types5 (40215%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 166 right;left;reflexivity).
 have T40213:=Types5 (40213%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 167 right;left;reflexivity).
 have T40211:=Types5 (40211%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 168 right;left;reflexivity).
 have T40209:=Types5 (40209%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 169 right;left;reflexivity).
 have T40207:=Types5 (40207%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 170 right;left;reflexivity).
 have T40205:=Types5 (40205%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 171 right;left;reflexivity).
 have T40203:=Types5 (40203%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 172 right;left;reflexivity).
 have T40201:=Types5 (40201%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 173 right;left;reflexivity).
 have T40199:=Types5 (40199%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 174 right;left;reflexivity).
 have T40197:=Types5 (40197%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 175 right;left;reflexivity).
 have T40195:=Types5 (40195%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 176 right;left;reflexivity).
 have T40193:=Types5 (40193%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 177 right;left;reflexivity).
 have T40191:=Types5 (40191%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 178 right;left;reflexivity).
 have T40189:=Types5 (40189%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 179 right;left;reflexivity).
 have T40187:=Types5 (40187%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 180 right;left;reflexivity).
 have T40185:=Types5 (40185%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 181 right;left;reflexivity).
 have T40183:=Types5 (40183%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 182 right;left;reflexivity).
 have T40182:=Types5 (40182%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 183 right;left;reflexivity).
 have T40181:=Types5 (40181%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 184 right;left;reflexivity).
 have T21679:=Types5 (21679%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets5;do 185 right;left;reflexivity).
 have Types20:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.frontier NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets20 (Fuint 20) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.cert20.
 have T34910:=Types20 (34910%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets20;do 0 right;left;reflexivity).
 have Types32:=TypeFlowCertificates.checked_type_targets_sound NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.frontier NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets32 (Fuint 32) te Front TypeEquations NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.cert32.
 have T41232:=Types32 (41232%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets32;do 0 right;left;reflexivity).
 have T41231:=Types32 (41231%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets32;do 1 right;left;reflexivity).
 have T14936:=Types32 (14936%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets32;do 2 right;left;reflexivity).
 have T40511:=Types32 (40511%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets32;do 3 right;left;reflexivity).
 have T40510:=Types32 (40510%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets32;do 4 right;left;reflexivity).
 have T40509:=Types32 (40509%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets32;do 5 right;left;reflexivity).
 have T40508:=Types32 (40508%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets32;do 6 right;left;reflexivity).
 have T9773:=Types32 (9773%num) ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.targets32;do 7 right;left;reflexivity).
 have N40511:=Get lo_module_0_stmt_23786 ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 3 right;left;reflexivity).
 have [Q40511 E40511]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40511%num) _ N40511 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40511.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40511.
 rewrite T14936 in E40511.
 rewrite Instruction in E40511.
 change (Store.acc (40511%num) store=[::true;true;false;false;true;true;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E40511.
 have N15269:=Get lo_module_0_stmt_23787 ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 4 right;left;reflexivity).
 have [Q15269 E15269]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (15269%num) _ N15269 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E15269.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E15269.
 rewrite T40511 in E15269.
 rewrite E40511 in E15269.
 change (Store.acc (15269%num) store=[::false]) in E15269.
 have N40510:=Get lo_module_0_stmt_23790 ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 6 right;left;reflexivity).
 have [Q40510 E40510]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40510%num) _ N40510 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40510.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40510.
 rewrite T14936 in E40510.
 rewrite Instruction in E40510.
 change (Store.acc (40510%num) store=[::true;true;false;false;true;true;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E40510.
 have N15276:=Get lo_module_0_stmt_23791 ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 7 right;left;reflexivity).
 have [Q15276 E15276]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (15276%num) _ N15276 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E15276.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E15276.
 rewrite T40510 in E15276.
 rewrite E40510 in E15276.
 change (Store.acc (15276%num) store=[::false]) in E15276.
 have N40509:=Get lo_module_0_stmt_23794 ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 9 right;left;reflexivity).
 have [Q40509 E40509]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40509%num) _ N40509 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40509.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40509.
 rewrite T14936 in E40509.
 rewrite Instruction in E40509.
 change (Store.acc (40509%num) store=[::true;true;false;false;true;true;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E40509.
 have N16207:=Get lo_module_0_stmt_23795 ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 10 right;left;reflexivity).
 have [Q16207 E16207]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (16207%num) _ N16207 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E16207.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E16207.
 rewrite T40509 in E16207.
 rewrite E40509 in E16207.
 change (Store.acc (16207%num) store=[::false]) in E16207.
 have N40508:=Get lo_module_0_stmt_23798 ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 12 right;left;reflexivity).
 have [Q40508 E40508]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40508%num) _ N40508 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40508.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40508.
 rewrite T14936 in E40508.
 rewrite Instruction in E40508.
 change (Store.acc (40508%num) store=[::true;true;false;false;true;true;true;false;false;false;false;false;true;false;true;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) in E40508.
 have N17133:=Get lo_module_0_stmt_23799 ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 13 right;left;reflexivity).
 have [Q17133 E17133]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (17133%num) _ N17133 Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E17133.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E17133.
 rewrite T40508 in E17133.
 rewrite E40508 in E17133.
 change (Store.acc (17133%num) store=[::true]) in E17133.
 have N34910:=Get lo_module_0_stmt_23800 ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 14 right;left;reflexivity).
 have [Q34910 E34910]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (34910%num) _ N34910 Logic.eq_refl.
 change (Store.acc (34910%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 20) (extract 19 0 (Store.acc (14936%num) store))) in E34910.
 rewrite Instruction in E34910.
 change (Store.acc (34910%num) store=[::true;true;false;false;true;true;true;false;false;false;false;false;true;false;true;true;false;false;false;false]) in E34910.
 have N40190:=Get lo_module_0_stmt_23801 ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 15 right;left;reflexivity).
 have [Q40190 E40190]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40190%num) _ N40190 Logic.eq_refl.
 change (Store.acc (40190%num) store=firrtl.LoCircuit.LoCircuit.fit (Fuint 5) (extract 19 15 (Store.acc (34910%num) store))) in E40190.
 rewrite E34910 in E40190.
 change (Store.acc (40190%num) store=[::true;false;false;false;false]) in E40190.
 have N40187:=Get lo_module_0_stmt_24362 ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 192 right;left;reflexivity).
 have [Q40187 E40187]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40187%num) _ N40187 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40187.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40187.
 rewrite T40190 T40189 in E40187.
 rewrite E17133 in E40187.
 rewrite !zext0 in E40187.
 rewrite E40190 in E40187.
 change (Store.acc (40187%num) store=[::true;false;false;false;false]) in E40187.
 have N40185:=Get lo_module_0_stmt_24363 ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 193 right;left;reflexivity).
 have [Q40185 E40185]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40185%num) _ N40185 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40185.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40185.
 rewrite T40188 T40187 in E40185.
 rewrite E16207 in E40185.
 rewrite !zext0 in E40185.
 rewrite E40187 in E40185.
 change (Store.acc (40185%num) store=[::true;false;false;false;false]) in E40185.
 have N40183:=Get lo_module_0_stmt_24364 ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 194 right;left;reflexivity).
 have [Q40183 E40183]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40183%num) _ N40183 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40183.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40183.
 rewrite T40186 T40185 in E40183.
 rewrite E15276 in E40183.
 rewrite !zext0 in E40183.
 rewrite E40185 in E40183.
 change (Store.acc (40183%num) store=[::true;false;false;false;false]) in E40183.
 have N40182:=Get lo_module_0_stmt_24365 ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 195 right;left;reflexivity).
 have [Q40182 E40182]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40182%num) _ N40182 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40182.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40182.
 rewrite T40184 T40183 in E40182.
 rewrite E15269 in E40182.
 rewrite !zext0 in E40182.
 rewrite E40183 in E40182.
 change (Store.acc (40182%num) store=[::true;false;false;false;false]) in E40182.
 have N40181:=Get lo_module_0_stmt_24366 ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 196 right;left;reflexivity).
 have [Q40181 E40181]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (40181%num) _ N40181 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E40181.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E40181.
 rewrite T40182 in E40181.
 rewrite Valid in E40181.
 rewrite !zext0 in E40181.
 rewrite E40182 in E40181.
 change (Store.acc (40181%num) store=[::true;false;false;false;false]) in E40181.
 have N21679:=Get lo_module_0_stmt_24367 ltac:(unfold NutProof.ReferenceMscratchCSRRWIZimmBindings.ReferenceMscratchCSRRWIZimmBindings.statements;do 197 right;left;reflexivity).
 have [Q21679 E21679]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] te store (21679%num) _ N21679 Logic.eq_refl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E21679.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.type_of_fexpr] in E21679.
 rewrite T40181 in E21679.
 rewrite E40181 in E21679.
 change (Store.acc (21679%num) store=[::true;false;false;false;false]) in E21679.
 exact E21679.
Qed.
Print Assumptions actual_csrrwi_zimm_one.
End ReferenceMisaCSRRWIZimm.
