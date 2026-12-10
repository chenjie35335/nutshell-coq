From Coq Require Import List ZArith PArith Bool.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMemoryRequestPipelineRegisters DUTMemoryRequestPipelineRegistersCarry DUTMemoryRequestPipelineReturnValueBase DUTMemoryRequestPipelineReturnBooleanModel.
From NutProof Require DUTMemoryRequestPipelineReturnFields0 DUTMemoryRequestPipelineReturnFields1 DUTMemoryRequestPipelineReturnFields2 DUTMemoryRequestPipelineReturnFields3 DUTMemoryRequestPipelineReturnFields4 DUTMemoryRequestPipelineReturnFields5 DUTMemoryRequestPipelineReturnFields6 DUTMemoryRequestPipelineReturnFields7.
From NutProof Require DUTMemoryRequestPipelineReturnCertificate0 DUTMemoryRequestPipelineReturnCertificate1 DUTMemoryRequestPipelineReturnCertificate2 DUTMemoryRequestPipelineReturnCertificate3 DUTMemoryRequestPipelineReturnCertificate4 DUTMemoryRequestPipelineReturnCertificate5 DUTMemoryRequestPipelineReturnCertificate6 DUTMemoryRequestPipelineReturnCertificate7.
Module DUTMemoryRequestPipelineReturnActual.
Theorem actual_fields {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 size(Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->size(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 Store.acc 4297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4297_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4297_1[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4297_2[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] /\
 Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4301_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] /\
 Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4299_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))] /\
 Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))].
Proof.
 move=> NeedWidth OutWidth Mode.
 have H5017:=DUTMemoryRequestPipelineReturnFields0.DUTMemoryRequestPipelineReturnFields0.field_5017 view a b c Mode.
 have H3604:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_3604 view a b c.
 have H5210:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5210 view a b c H3604.
 have H3622:=DUTMemoryRequestPipelineReturnFields0.DUTMemoryRequestPipelineReturnFields0.field_3622 view a b c.
 have H5440:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5440 view a b c.
 have H4936:=DUTMemoryRequestPipelineReturnFields0.DUTMemoryRequestPipelineReturnFields0.field_4936 view a b c H3622 H5440.
 have H5388:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5388 view a b c.
 have H4909:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_4909 view a b c H5388.
 have H5384:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5384 view a b c H4909.
 have H5387:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5387 view a b c.
 have H4910:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_4910 view a b c H5387.
 have H5386:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5386 view a b c H4910.
 have H5385:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5385 view a b c.
 have H5383:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5383 view a b c H5386 H5385.
 have H5382:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5382 view a b c H5384 H5383.
 have H5381:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5381 view a b c H4936 H5382.
 have H4935:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_4935 view a b c.
 have H5380:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5380 view a b c H4935.
 have H5243:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5243 view a b c H5381 H5380.
 have H5378:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5378 view a b c.
 have H5379:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5379 view a b c.
 have H4911:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_4911 view a b c H5379.
 have H5377:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5377 view a b c H4911.
 have H5376:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5376 view a b c H5378 H5377.
 have H5375:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5375 view a b c H5376.
 have H5369:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5369 view a b c H4936 H5375.
 have H5374:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5374 view a b c.
 have H5372:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5372 view a b c H5374 H4911.
 have H3600:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_3600 view a b c.
 have H5373:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5373 view a b c H3600.
 have H5371:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5371 view a b c H5373.
 have H5370:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5370 view a b c H5372 H5371.
 have H5368:=DUTMemoryRequestPipelineReturnFields1.DUTMemoryRequestPipelineReturnFields1.field_5368 view a b c H5370.
 have H5224:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5224 view a b c H5369 H5368.
 have H5367:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5367 view a b c.
 have H4918:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_4918 view a b c H5367.
 have H3599:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_3599 view a b c.
 have H5366:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5366 view a b c.
 have H4916:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_4916 view a b c H5366.
 have H5365:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5365 view a b c H3599 H4916.
 have H5364:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5364 view a b c H4918 H5365.
 have H5272:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5272 view a b c H5224 H5364.
 have H5359:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5359 view a b c H5272.
 have H5363:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5363 view a b c.
 have H5361:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5361 view a b c H5363.
 have H5362:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5362 view a b c.
 have H5360:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5360 view a b c H5362.
 have H5358:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5358 view a b c H5361 H5360.
 have H5357:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5357 view a b c H5359 H5358.
 have H5356:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5356 view a b c H5357 H4936.
 have H3598:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_3598 view a b c.
 have H5258:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5258 view a b c H3598.
 have H5355:=DUTMemoryRequestPipelineReturnFields0.DUTMemoryRequestPipelineReturnFields0.field_5355 view a b c H5258.
 have H5280:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5280 view a b c H5356 H5355.
 have H5042:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5042 view a b c Mode.
 have H5059:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5059 view a b c Mode.
 have H3644:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_3644 view a b c.
 have H3607:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_3607 view a b c.
 have H5093:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5093 view a b c H3644 H3607.
 have H4286:=DUTMemoryRequestPipelineReturnFields0.DUTMemoryRequestPipelineReturnFields0.field_4286 view a b c NeedWidth.
 have H5005:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5005 view a b c H4286 H3604.
 have H5339:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5339 view a b c.
 have H5152:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5152 view a b c H5339.
 have H5338:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5338 view a b c.
 have H5150:=DUTMemoryRequestPipelineReturnFields2.DUTMemoryRequestPipelineReturnFields2.field_5150 view a b c H5338.
 have H5337:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5337 view a b c H5152 H5150.
 have H5334:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5334 view a b c H5337.
 have H5336:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5336 view a b c.
 have H5335:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5335 view a b c.
 have H5333:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5333 view a b c H5336 H5335.
 have H5109:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5109 view a b c H5334 H5333.
 have H5332:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5332 view a b c.
 have H5151:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5151 view a b c H5332.
 have H5329:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5329 view a b c H5151.
 have H5330:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5330 view a b c H5152.
 have H5331:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5331 view a b c.
 have H5149:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5149 view a b c H5331.
 have H5328:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5328 view a b c H5330 H5149.
 have H5167:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5167 view a b c H5329 H5328.
 have H5327:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5327 view a b c.
 have H5325:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5325 view a b c H5327.
 have H5326:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5326 view a b c.
 have H5324:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5324 view a b c H5326.
 have H5323:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5323 view a b c H5325 H5324.
 have H5322:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5322 view a b c H5258.
 have H5321:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5321 view a b c H5323 H5322.
 have H5286:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5286 view a b c H5167 H5321 H5280.
 have H5116:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5116 view a b c.
 have H5319:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5319 view a b c.
 have H5320:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5320 view a b c.
 have H5144:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5144 view a b c H5320.
 have H5318:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5318 view a b c H5144.
 have H5317:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5317 view a b c H5319 H5318.
 have H5316:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5316 view a b c H5317.
 have H5310:=DUTMemoryRequestPipelineReturnFields3.DUTMemoryRequestPipelineReturnFields3.field_5310 view a b c H5151 H5316.
 have H5315:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5315 view a b c.
 have H5313:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5313 view a b c H5315 H5144.
 have H5314:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5314 view a b c H3600.
 have H5312:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5312 view a b c H5314.
 have H5311:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5311 view a b c H5313 H5312.
 have H5309:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5309 view a b c H5311.
 have H5164:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5164 view a b c H5310 H5309.
 have H5308:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5308 view a b c H3599 H5150.
 have H5307:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5307 view a b c H5152 H5308.
 have H5306:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5306 view a b c H5164 H5307.
 have H5301:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5301 view a b c H5306.
 have H5305:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5305 view a b c.
 have H5303:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5303 view a b c H5305.
 have H5304:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5304 view a b c.
 have H5302:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5302 view a b c H5304.
 have H5300:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5300 view a b c H5303 H5302.
 have H5296:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5296 view a b c H5301 H5300.
 have H5299:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5299 view a b c H5164 H5149.
 have H5298:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5298 view a b c H5299.
 have H5297:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5297 view a b c.
 have H5295:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5295 view a b c H5298 H5297.
 have H5132:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5132 view a b c H5296 H5295.
 have H5294:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5294 view a b c.
 have H5292:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5292 view a b c H5294.
 have H5293:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5293 view a b c.
 have H5291:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5291 view a b c H5293.
 have H5290:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5290 view a b c H5292 H5291.
 have H5289:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5289 view a b c H5258.
 have H5288:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5288 view a b c H5290 H5289.
 have H5287:=DUTMemoryRequestPipelineReturnFields4.DUTMemoryRequestPipelineReturnFields4.field_5287 view a b c H5132 H5288 H5280.
 have H5285:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5285 view a b c H5116 H5287 H5280.
 have H5284:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5284 view a b c H5109 H5286 H5285.
 have H5283:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5283 view a b c H5005 H5280 H5284.
 have H5282:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5282 view a b c H5093 H5283 H5280.
 have H5281:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5281 view a b c H5059 H5282 H5280.
 have H5279:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5279 view a b c H5042 H5280 H5281.
 have H5278:=DUTMemoryRequestPipelineReturnFields0.DUTMemoryRequestPipelineReturnFields0.field_5278 view a b c H5017 H5280 H5279.
 have H4301:=DUTMemoryRequestPipelineReturnFields0.DUTMemoryRequestPipelineReturnFields0.field_4301 view a b c H5278.
 have H5277:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5277 view a b c.
 have H4915:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_4915 view a b c H5277.
 have H5276:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5276 view a b c H5224 H4915.
 have H5275:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5275 view a b c H5276.
 have H5274:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5274 view a b c.
 have H5273:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5273 view a b c H5275 H5274.
 have H5263:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5263 view a b c H5273 H4936.
 have H5267:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5267 view a b c H5272.
 have H5271:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5271 view a b c.
 have H5269:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5269 view a b c H5271.
 have H5270:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5270 view a b c.
 have H5268:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5268 view a b c H5270.
 have H5266:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5266 view a b c H5269 H5268.
 have H5265:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5265 view a b c H5267 H5266.
 have H5264:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5264 view a b c H5265 H4936.
 have H5262:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5262 view a b c H5264 H5258.
 have H5249:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5249 view a b c H5263 H5262.
 have H5261:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5261 view a b c.
 have H5260:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5260 view a b c H5261 H5258.
 have H5255:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5255 view a b c H5167 H5260 H5249.
 have H5259:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5259 view a b c.
 have H5257:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5257 view a b c H5259 H5258.
 have H5256:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5256 view a b c H5132 H5257 H5249.
 have H5254:=DUTMemoryRequestPipelineReturnFields5.DUTMemoryRequestPipelineReturnFields5.field_5254 view a b c H5116 H5256 H5249.
 have H5253:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5253 view a b c H5109 H5255 H5254.
 have H5252:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5252 view a b c H5005 H5249 H5253.
 have H5251:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5251 view a b c H5093 H5252 H5249.
 have H5250:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5250 view a b c H5059 H5251 H5249.
 have H5248:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5248 view a b c H5042 H5249 H5250.
 have H5247:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5247 view a b c H5017 H5249 H5248.
 have H4299:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_4299 view a b c H5247.
 have H5246:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5246 view a b c H4301 H4299.
 have H3643:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_3643 view a b c.
 have H3642:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_3642 view a b c.
 have H5245:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5245 view a b c H3643 H3642.
 have H5244:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5244 view a b c H5246 H5245.
 have H5242:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5242 view a b c H5244.
 have H4947:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_4947 view a b c H5243 H5242.
 have H5199:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5199 view a b c H5210 H4947.
 have H5439:=DUTMemoryRequestPipelineReturnFields0.DUTMemoryRequestPipelineReturnFields0.field_5439 view a b c.
 have H5438:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5438 view a b c H5439.
 have H4950:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_4950 view a b c H3622 H5438.
 have H5209:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5209 view a b c H3604.
 have H5204:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5204 view a b c H4950 H5209.
 have H5203:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5203 view a b c H5204 Mode.
 have H5039:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5039 view a b c H5199 H5203.
 have H3608:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_3608 view a b c.
 have H3650:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_3650 view a b c.
 have H5197:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5197 view a b c H3608 H3650.
 have H5196:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5196 view a b c H5197 Mode.
 have H5057:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5057 view a b c H5005 H5196.
 have H5115:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5115 view a b c H5167.
 have H5163:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5163 view a b c.
 have H5142:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5142 view a b c H5163.
 have H5159:=DUTMemoryRequestPipelineReturnFields6.DUTMemoryRequestPipelineReturnFields6.field_5159 view a b c H5142.
 have H5162:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5162 view a b c.
 have H5143:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5143 view a b c H5162.
 have H5161:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5161 view a b c H5143.
 have H5160:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5160 view a b c.
 have H5158:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5158 view a b c H5161 H5160.
 have H5134:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5134 view a b c H5159 H5158.
 have H5133:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5133 view a b c H5134.
 have H5126:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5126 view a b c H5132 H5133.
 have H5114:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5114 view a b c H5116 H5126 Mode.
 have H5107:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5107 view a b c H5109 H5115 H5114.
 have H5099:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5099 view a b c H5005 H5107.
 have H5070:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5070 view a b c H5093 H5099 Mode.
 have H5076:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5076 view a b c Mode.
 have H5091:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5091 view a b c H3608 H3650.
 have H5090:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5090 view a b c H5091 Mode.
 have H5080:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5080 view a b c H5005 H5090.
 have H5082:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5082 view a b c Mode.
 have H3616:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_3616 view a b c.
 have H3700:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_3700 view a b c.
 have H5089:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5089 view a b c H3616 H3700.
 have H5088:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5088 view a b c H5089 H3604.
 have H4288:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_4288 view a b c OutWidth.
 have H5087:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5087 view a b c H5088 H4288.
 have H5085:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5085 view a b c H5087 Mode.
 have H5086:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5086 view a b c Mode.
 have H5084:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5084 view a b c H5086 Mode.
 have H5079:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5079 view a b c H5082 H5085 H5084.
 have H5069:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5069 view a b c H5076 H5080 H5079.
 have H5056:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5056 view a b c H5059 H5070 H5069.
 have H5038:=DUTMemoryRequestPipelineReturnFields7.DUTMemoryRequestPipelineReturnFields7.field_5038 view a b c H5042 H5057 H5056.
 have H4297:=DUTMemoryRequestPipelineReturnFields0.DUTMemoryRequestPipelineReturnFields0.field_4297 view a b c H5017 H5039 H5038.
 repeat split;assumption.
Qed.
Theorem raw_return_no_hit {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 size(Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->size(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->Store.acc 4297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 4 ->Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> NeedWidth OutWidth Mode NoHit Raw.
 have[State[Load[Store Hit]]]:=actual_fields view a b c NeedWidth OutWidth Mode.
 have Clear:(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))=false.
 { case Bit:(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4936_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));last reflexivity. rewrite Hit Bit in NoHit. discriminate NoHit. }
 have Four:DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.is_return4 [::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=true.
 { rewrite State in Raw. change([::(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4297_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4297_1[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view));(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4297_2[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))]=[::false;false;true])in Raw.
   injection Raw as E0 E1 E2. unfold DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.is_return4. by rewrite E0 E1 E2. }
 have Bad:andb(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.is_return4 [::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))(orb (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4301_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)) (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4299_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)))=false.
 { destruct a,b,c.
   - exact(DUTMemoryRequestPipelineReturnCertificate7.DUTMemoryRequestPipelineReturnCertificate7.return_without_fault (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)Clear).
   - exact(DUTMemoryRequestPipelineReturnCertificate3.DUTMemoryRequestPipelineReturnCertificate3.return_without_fault (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)Clear).
   - exact(DUTMemoryRequestPipelineReturnCertificate5.DUTMemoryRequestPipelineReturnCertificate5.return_without_fault (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)Clear).
   - exact(DUTMemoryRequestPipelineReturnCertificate1.DUTMemoryRequestPipelineReturnCertificate1.return_without_fault (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)Clear).
   - exact(DUTMemoryRequestPipelineReturnCertificate6.DUTMemoryRequestPipelineReturnCertificate6.return_without_fault (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)Clear).
   - exact(DUTMemoryRequestPipelineReturnCertificate2.DUTMemoryRequestPipelineReturnCertificate2.return_without_fault (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)Clear).
   - exact(DUTMemoryRequestPipelineReturnCertificate4.DUTMemoryRequestPipelineReturnCertificate4.return_without_fault (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)Clear).
   - exact(DUTMemoryRequestPipelineReturnCertificate0.DUTMemoryRequestPipelineReturnCertificate0.return_without_fault (DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)Clear).
 }
 rewrite Four in Bad.
 have[PL PS]:=(proj1(Bool.orb_false_iff (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4301_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)) (DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4299_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))))Bad.
 split;[by rewrite Load PL|by rewrite Store PS].
Qed.
Lemma three_bits (word:bits):size word= 3 ->exists a b c,word=[::a;b;c].
Proof.
 move=> Width. destruct word as[|a rest];first discriminate Width.
 destruct rest as[|b rest];first discriminate Width.
 destruct rest as[|c rest];first discriminate Width.
 destruct rest as[|d rest];last discriminate Width. by exists a,b,c.
Qed.
Theorem actual_raw_return_no_hit choices p0 phase older old_inputs previous edge_inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older old_inputs previous)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states):
 is_zero(Store.acc 4936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->Store.acc 4297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 4 ->Store.acc 4301%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] /\Store.acc 4299%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> NoHit Raw.
 have NeedWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 phase older old_inputs previous edge_inputs states before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.NeedFlush.
 have OutWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 phase older old_inputs previous edge_inputs states before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.AlreadyOut.
 have WalkWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 phase older old_inputs previous edge_inputs states before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState.
 have[a[b[c Mode]]]:=three_bits _ WalkWidth.
 exact(raw_return_no_hit view a b c NeedWidth OutWidth Mode NoHit Raw).
Qed.
Print Assumptions actual_fields.
Print Assumptions actual_raw_return_no_hit.
End DUTMemoryRequestPipelineReturnActual.
