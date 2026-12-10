From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryRequestPipelineRegisters DUTMemoryRequestPipelineReturnActual.
From NutProof Require DUTMemoryProductiveWalkerMath DUTMemoryRequestPipelineReturnStep DUTMemoryRequestPipelineControl DUTMemoryQueryAlreadyOutObserve DUTLSUPFRoute.
From NutProof Require DUTMemorySuccessfulIdleBindings DUTMemorySuccessfulIdleMath.
From NutProof Require Import LoExpressionFacts.
Module DUTMemorySuccessfulIdleStep.
Theorem actual_writeback_model {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)(a b c:bool):
 size(Store.acc 4286%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->size(Store.acc 4288%num(ActualRegisterLane.ActualRegisterLane.lane_store view))= 1 ->Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::a;b;c] ->
 Store.acc 4947%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4947_0[::a;b;c](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)].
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

 exact H4947.
Qed.
Theorem raw_hits_equal {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 5439%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 5440%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 have N0:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5440%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 5425%num))(DUTMemorySuccessfulIdleBindings.DUTMemorySuccessfulIdleBindings.statement_by_index 0(erefl true)).
 have N1:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5439%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 5425%num))(DUTMemorySuccessfulIdleBindings.DUTMemorySuccessfulIdleBindings.statement_by_index 1(erefl true)).
 have[T0 V0]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 5440%num _ N0(erefl true).
 have[T1 V1]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 5439%num _ N1(erefl true).
 change(TE.vtyp 5440%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T0.
 change(TE.vtyp 5439%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1)in T1.
 by rewrite V0 V1.
Qed.
Theorem successful_idle_next_idle choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 ->
 is_zero(Store.acc 3724%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 0.
Proof.
 move=>Mode Capture.
 have NeedWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.NeedFlush.
 have OutWidth:=DUTMemoryRequestPipelineRegistersCarry.DUTMemoryRequestPipelineRegistersCarry.current_width choices p0 p1 older i0 s0 i1 s1 before view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.AlreadyOut.
 have WBModel:=actual_writeback_model view false false false NeedWidth OutWidth Mode.
 have T4959:TE.vtyp 4959%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
 { apply DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.node_type_1;cbn[DUTMemoryRequestPipelineFaultTypes.DUTMemoryRequestPipelineFaultTypes.targets_1 List.In];tauto. }
 have N4959:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4959%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 4947%num)(@Econst VarOrder.T(Fuint 1)[::false]))(DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statement_by_index 62(erefl true)).
 have N4955:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4955%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 4936%num)(@Eref VarOrder.T 4959%num))(DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statement_by_index 63(erefl true)).
 have N4953:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4953%num(@Eprim_binop VarOrder.T(Bcomp Beq)(@Eref VarOrder.T 4298%num)(@Econst VarOrder.T(Fuint 3)[::false;false;true]))(DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.statement_by_index 61(erefl true)).
 have T4298:TE.vtyp 4298%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 3.
 { apply DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wire_type;cbn[DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wires List.In];tauto. }
 have[_ StateWord]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices p1[::] _ _ 4953%num _ N4953(erefl true).
 rewrite value_binary !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in StateWord.
 cbn[LoFirrtl.type_of_fexpr]in StateWord. rewrite T4298 Mode in StateWord.
 change(Store.acc 4953%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false])in StateWord.
 have NoWB:DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4947_0[::false;false;false](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)=false.
 { case Bit:(DUTMemoryRequestPipelineReturnBooleanModel.DUTMemoryRequestPipelineReturnBooleanModel.field_4947_0[::false;false;false](DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view))in WBModel;last exact Bit.
   have Zero4959:=DUTLSExecMisaligned.DUTLSExecMisaligned.eq_false_of_true choices p1[::] _ _ 4959%num 4947%num(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4947 view)WBModel N4959.
   have Zero4955:=BooleanNodeZero.BooleanNodeZero.and_zero choices p1[::] _ _ 4955%num 4936%num 4959%num(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4936 view)T4959(or_intror Zero4959)N4955.
   have Disabled:=DUTMemoryRequestPipelineFaultChoice.DUTMemoryRequestPipelineFaultChoice.rejected_state_disables_output view Zero4955 StateWord.
   rewrite Disabled in Capture. discriminate Capture. }
 have NHit:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 4936%num(@Eprim_binop VarOrder.T Band(@Eref VarOrder.T 3622%num)(@Eref VarOrder.T 5440%num))(DUTMemoryRequestPipelineReturnBindings.DUTMemoryRequestPipelineReturnBindings.statement_by_index 3(erefl true)).
 have N5440:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 5440%num(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 5425%num))(DUTMemorySuccessfulIdleBindings.DUTMemorySuccessfulIdleBindings.statement_by_index 0(erefl true)).
 have RawWord:=DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.node_one view 5440%positive(@Eprim_unop VarOrder.T Uorr(@Eref VarOrder.T 5425%num))(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5440 view)(erefl true)N5440.
 have RawHit:DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view 5439%positive=true.
 { case Bit:(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view 5440%positive)in RawWord.
   - unfold DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values. by rewrite raw_hits_equal RawWord.
   - have T3622:TE.vtyp 3622%num(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
     { apply DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wire_type;cbn[DUTMemoryRequestPipelineFaultBindings.DUTMemoryRequestPipelineFaultBindings.wires List.In];tauto. }
     have ZeroHit:=BooleanNodeZero.BooleanNodeZero.and_zero choices p1[::] _ _ 4936%num 3622%num 5440%num T3622(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_5440 view)(or_intror RawWord)NHit.
     have Zero4955:=BooleanNodeZero.BooleanNodeZero.and_zero choices p1[::] _ _ 4955%num 4936%num 4959%num(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4936 view)T4959(or_introl ZeroHit)N4955.
     have Disabled:=DUTMemoryRequestPipelineFaultChoice.DUTMemoryRequestPipelineFaultChoice.rejected_state_disables_output view Zero4955 StateWord.
     rewrite Disabled in Capture. discriminate Capture. }
 have[B0[B1 B2]]:=DUTMemorySuccessfulIdleMath.DUTMemorySuccessfulIdleMath.idle_hit_no_writeback(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.actual_values view)NoWB RawHit.
 have[Raw Rest]:=DUTMemoryRequestPipelineReturnActual.DUTMemoryRequestPipelineReturnActual.actual_fields view false false false NeedWidth OutWidth Mode.
 rewrite B0 B1 B2 in Raw.
 have Next:=DUTMemoryRequestPipelineReturnStep.DUTMemoryRequestPipelineReturnStep.next_value view DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.WalkState(DUTMemoryRequestPipelineReturnValueBase.DUTMemoryRequestPipelineReturnValueBase.type_4297 view).
 cbn[DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.reg DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.width DUTMemoryRequestPipelineRegisters.DUTMemoryRequestPipelineRegisters.next_node]in Next.
 rewrite Next Raw.
 by case:(is_zero(Store.acc 3623%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
Print Assumptions successful_idle_next_idle.
End DUTMemorySuccessfulIdleStep.
