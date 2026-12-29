(Sequent ()
   (Comb
      (Const !
         (Tyapp fun
            (Tyapp fun
               (Tyapp list
                  (Tyapp word
                     (Tyapp tybit0 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))
               (Tyapp bool))
            (Tyapp bool)))
      (Abs
         (Var bs
            (Tyapp list
               (Tyapp word
                  (Tyapp tybit0 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))
         (Comb
            (Const !
               (Tyapp fun
                  (Tyapp fun
                     (Tyapp word
                        (Tyapp tybit0
                           (Tyapp tybit0
                              (Tyapp tybit0
                                 (Tyapp tybit0 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                     (Tyapp bool))
                  (Tyapp bool)))
            (Abs
               (Var a
                  (Tyapp word
                     (Tyapp tybit0
                        (Tyapp tybit0
                           (Tyapp tybit0
                              (Tyapp tybit0 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))
               (Comb
                  (Const !
                     (Tyapp fun (Tyapp fun (Tyapp num) (Tyapp bool)) (Tyapp bool)))
                  (Abs (Var pc (Tyapp num))
                     (Comb
                        (Const !
                           (Tyapp fun
                              (Tyapp fun
                                 (Tyapp word
                                    (Tyapp tybit0
                                       (Tyapp tybit0
                                          (Tyapp tybit0
                                             (Tyapp tybit0 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                 (Tyapp bool))
                              (Tyapp bool)))
                        (Abs
                           (Var stack
                              (Tyapp word
                                 (Tyapp tybit0
                                    (Tyapp tybit0
                                       (Tyapp tybit0
                                          (Tyapp tybit0 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))
                           (Comb
                              (Const !
                                 (Tyapp fun
                                    (Tyapp fun
                                       (Tyapp word
                                          (Tyapp tybit0
                                             (Tyapp tybit0
                                                (Tyapp tybit0
                                                   (Tyapp tybit0
                                                      (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                       (Tyapp bool))
                                    (Tyapp bool)))
                              (Abs
                                 (Var ra
                                    (Tyapp word
                                       (Tyapp tybit0
                                          (Tyapp tybit0
                                             (Tyapp tybit0
                                                (Tyapp tybit0
                                                   (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))
                                 (Comb
                                    (Comb
                                       (Const ==>
                                          (Tyapp fun (Tyapp bool)
                                             (Tyapp fun (Tyapp bool) (Tyapp bool))))
                                       (Comb
                                          (Comb
                                             (Const /\
                                                (Tyapp fun (Tyapp bool)
                                                   (Tyapp fun (Tyapp bool) (Tyapp bool))))
                                             (Comb
                                                (Comb
                                                   (Const <
                                                      (Tyapp fun (Tyapp num)
                                                         (Tyapp fun (Tyapp num) (Tyapp bool))))
                                                   (Comb
                                                      (Const LENGTH
                                                         (Tyapp fun
                                                            (Tyapp list
                                                               (Tyapp word
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))
                                                            (Tyapp num)))
                                                      (Var bs
                                                         (Tyapp list
                                                            (Tyapp word
                                                               (Tyapp tybit0
                                                                  (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))
                                                (Comb
                                                   (Comb
                                                      (Const EXP
                                                         (Tyapp fun (Tyapp num)
                                                            (Tyapp fun (Tyapp num) (Tyapp num))))
                                                      (Comb
                                                         (Const NUMERAL
                                                            (Tyapp fun (Tyapp num) (Tyapp num)))
                                                         (Comb
                                                            (Const BIT0 (Tyapp fun (Tyapp num) (Tyapp num)))
                                                            (Comb
                                                               (Const BIT1 (Tyapp fun (Tyapp num) (Tyapp num)))
                                                               (Const _0 (Tyapp num))))))
                                                   (Comb
                                                      (Const NUMERAL (Tyapp fun (Tyapp num) (Tyapp num)))
                                                      (Comb
                                                         (Const BIT0 (Tyapp fun (Tyapp num) (Tyapp num)))
                                                         (Comb
                                                            (Const BIT0 (Tyapp fun (Tyapp num) (Tyapp num)))
                                                            (Comb
                                                               (Const BIT0 (Tyapp fun (Tyapp num) (Tyapp num)))
                                                               (Comb
                                                                  (Const BIT0
                                                                     (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                  (Comb
                                                                     (Const BIT0
                                                                        (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                     (Comb
                                                                        (Const BIT0
                                                                           (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                        (Comb
                                                                           (Const BIT1
                                                                              (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                           (Const _0 (Tyapp num)))))))))))))
                                          (Comb
                                             (Comb
                                                (Const ALL
                                                   (Tyapp fun
                                                      (Tyapp fun
                                                         (Tyapp prod
                                                            (Tyapp word
                                                               (Tyapp tybit0
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                            (Tyapp num))
                                                         (Tyapp bool))
                                                      (Tyapp fun
                                                         (Tyapp list
                                                            (Tyapp prod
                                                               (Tyapp word
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                               (Tyapp num)))
                                                         (Tyapp bool))))
                                                (Comb
                                                   (Const nonoverlapping
                                                      (Tyapp fun
                                                         (Tyapp prod
                                                            (Tyapp word
                                                               (Tyapp tybit0
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                            (Tyapp num))
                                                         (Tyapp fun
                                                            (Tyapp prod
                                                               (Tyapp word
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                               (Tyapp num))
                                                            (Tyapp bool))))
                                                   (Comb
                                                      (Comb
                                                         (Const ,
                                                            (Tyapp fun
                                                               (Tyapp word
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                               (Tyapp fun (Tyapp num)
                                                                  (Tyapp prod
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                     (Tyapp num)))))
                                                         (Comb
                                                            (Comb
                                                               (Const word_sub
                                                                  (Tyapp fun
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                     (Tyapp fun
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                               (Var stack
                                                                  (Tyapp word
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                            (Comb
                                                               (Const word
                                                                  (Tyapp fun (Tyapp num)
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                               (Comb
                                                                  (Const NUMERAL
                                                                     (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                  (Comb
                                                                     (Const BIT0
                                                                        (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                     (Comb
                                                                        (Const BIT0
                                                                           (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                        (Comb
                                                                           (Const BIT0
                                                                              (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                           (Comb
                                                                              (Const BIT1
                                                                                 (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                              (Const _0 (Tyapp num))))))))))
                                                      (Comb
                                                         (Const NUMERAL
                                                            (Tyapp fun (Tyapp num) (Tyapp num)))
                                                         (Comb
                                                            (Const BIT0 (Tyapp fun (Tyapp num) (Tyapp num)))
                                                            (Comb
                                                               (Const BIT0 (Tyapp fun (Tyapp num) (Tyapp num)))
                                                               (Comb
                                                                  (Const BIT0
                                                                     (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                  (Comb
                                                                     (Const BIT1
                                                                        (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                     (Const _0 (Tyapp num))))))))))
                                             (Comb
                                                (Comb
                                                   (Const CONS
                                                      (Tyapp fun
                                                         (Tyapp prod
                                                            (Tyapp word
                                                               (Tyapp tybit0
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                            (Tyapp num))
                                                         (Tyapp fun
                                                            (Tyapp list
                                                               (Tyapp prod
                                                                  (Tyapp word
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                  (Tyapp num)))
                                                            (Tyapp list
                                                               (Tyapp prod
                                                                  (Tyapp word
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                  (Tyapp num))))))
                                                   (Comb
                                                      (Comb
                                                         (Const ,
                                                            (Tyapp fun
                                                               (Tyapp word
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                               (Tyapp fun (Tyapp num)
                                                                  (Tyapp prod
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                     (Tyapp num)))))
                                                         (Comb
                                                            (Const word
                                                               (Tyapp fun (Tyapp num)
                                                                  (Tyapp word
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                            (Var pc (Tyapp num))))
                                                      (Comb
                                                         (Const LENGTH
                                                            (Tyapp fun
                                                               (Tyapp list
                                                                  (Tyapp word
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))
                                                               (Tyapp num)))
                                                         (Const ht_frame_mc
                                                            (Tyapp list
                                                               (Tyapp word
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                (Comb
                                                   (Comb
                                                      (Const CONS
                                                         (Tyapp fun
                                                            (Tyapp prod
                                                               (Tyapp word
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                               (Tyapp num))
                                                            (Tyapp fun
                                                               (Tyapp list
                                                                  (Tyapp prod
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                     (Tyapp num)))
                                                               (Tyapp list
                                                                  (Tyapp prod
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                     (Tyapp num))))))
                                                      (Comb
                                                         (Comb
                                                            (Const ,
                                                               (Tyapp fun
                                                                  (Tyapp word
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                  (Tyapp fun (Tyapp num)
                                                                     (Tyapp prod
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                        (Tyapp num)))))
                                                            (Var a
                                                               (Tyapp word
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                         (Comb
                                                            (Const LENGTH
                                                               (Tyapp fun
                                                                  (Tyapp list
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))
                                                                  (Tyapp num)))
                                                            (Var bs
                                                               (Tyapp list
                                                                  (Tyapp word
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                   (Const NIL
                                                      (Tyapp list
                                                         (Tyapp prod
                                                            (Tyapp word
                                                               (Tyapp tybit0
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                            (Tyapp num)))))))))
                                    (Comb
                                       (Comb
                                          (Comb
                                             (Comb
                                                (Const ensures
                                                   (Tyapp fun
                                                      (Tyapp fun (Tyapp x86state)
                                                         (Tyapp fun (Tyapp x86state) (Tyapp bool)))
                                                      (Tyapp fun
                                                         (Tyapp fun (Tyapp x86state) (Tyapp bool))
                                                         (Tyapp fun
                                                            (Tyapp fun (Tyapp x86state) (Tyapp bool))
                                                            (Tyapp fun
                                                               (Tyapp fun (Tyapp x86state)
                                                                  (Tyapp fun (Tyapp x86state) (Tyapp bool)))
                                                               (Tyapp bool))))))
                                                (Const x86
                                                   (Tyapp fun (Tyapp x86state)
                                                      (Tyapp fun (Tyapp x86state) (Tyapp bool)))))
                                             (Abs (Var s (Tyapp x86state))
                                                (Comb
                                                   (Comb
                                                      (Const /\
                                                         (Tyapp fun (Tyapp bool)
                                                            (Tyapp fun (Tyapp bool) (Tyapp bool))))
                                                      (Comb
                                                         (Comb
                                                            (Comb
                                                               (Const bytes_loaded
                                                                  (Tyapp fun (Tyapp x86state)
                                                                     (Tyapp fun
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                        (Tyapp fun
                                                                           (Tyapp list
                                                                              (Tyapp word
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))
                                                                           (Tyapp bool)))))
                                                               (Var s (Tyapp x86state)))
                                                            (Comb
                                                               (Const word
                                                                  (Tyapp fun (Tyapp num)
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                               (Var pc (Tyapp num))))
                                                         (Const ht_frame_mc
                                                            (Tyapp list
                                                               (Tyapp word
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))
                                                   (Comb
                                                      (Comb
                                                         (Const /\
                                                            (Tyapp fun (Tyapp bool)
                                                               (Tyapp fun (Tyapp bool) (Tyapp bool))))
                                                         (Comb
                                                            (Comb
                                                               (Const =
                                                                  (Tyapp fun
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                     (Tyapp fun
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                        (Tyapp bool))))
                                                               (Comb
                                                                  (Comb
                                                                     (Const read
                                                                        (Tyapp fun
                                                                           (Tyapp component
                                                                              (Tyapp x86state)
                                                                              (Tyapp word
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0 (Tyapp 1)))))))))
                                                                           (Tyapp fun
                                                                              (Tyapp x86state)
                                                                              (Tyapp word
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0 (Tyapp 1)))))))))))
                                                                     (Const RIP
                                                                        (Tyapp component
                                                                           (Tyapp x86state)
                                                                           (Tyapp word
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                                  (Var s (Tyapp x86state))))
                                                            (Comb
                                                               (Const word
                                                                  (Tyapp fun (Tyapp num)
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                               (Var pc (Tyapp num)))))
                                                      (Comb
                                                         (Comb
                                                            (Const /\
                                                               (Tyapp fun (Tyapp bool)
                                                                  (Tyapp fun (Tyapp bool) (Tyapp bool))))
                                                            (Comb
                                                               (Comb
                                                                  (Const =
                                                                     (Tyapp fun
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                        (Tyapp fun
                                                                           (Tyapp word
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                           (Tyapp bool))))
                                                                  (Comb
                                                                     (Comb
                                                                        (Const read
                                                                           (Tyapp fun
                                                                              (Tyapp component
                                                                                 (Tyapp x86state)
                                                                                 (Tyapp word
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0 (Tyapp 1)))))))))
                                                                              (Tyapp fun
                                                                                 (Tyapp x86state)
                                                                                 (Tyapp word
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0 (Tyapp 1)))))))))))
                                                                        (Const RSP
                                                                           (Tyapp component
                                                                              (Tyapp x86state)
                                                                              (Tyapp word
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0 (Tyapp 1)))))))))))
                                                                     (Var s (Tyapp x86state))))
                                                               (Var stack
                                                                  (Tyapp word
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                         (Comb
                                                            (Comb
                                                               (Const /\
                                                                  (Tyapp fun (Tyapp bool)
                                                                     (Tyapp fun (Tyapp bool) (Tyapp bool))))
                                                               (Comb
                                                                  (Comb
                                                                     (Const =
                                                                        (Tyapp fun
                                                                           (Tyapp word
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                           (Tyapp fun
                                                                              (Tyapp word
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0 (Tyapp 1))))))))
                                                                              (Tyapp bool))))
                                                                     (Comb
                                                                        (Comb
                                                                           (Const read
                                                                              (Tyapp fun
                                                                                 (Tyapp component
                                                                                    (Tyapp x86state)
                                                                                    (Tyapp word
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0 (Tyapp 1)))))))))
                                                                                 (Tyapp fun
                                                                                    (Tyapp x86state)
                                                                                    (Tyapp word
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0 (Tyapp 1)))))))))))
                                                                           (Comb
                                                                              (Comb
                                                                                 (Const :>
                                                                                    (Tyapp fun
                                                                                       (Tyapp component
                                                                                          (Tyapp x86state)
                                                                                          (Tyapp fun
                                                                                             (Tyapp word
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0
                                                                                                            (Tyapp tybit0
                                                                                                               (Tyapp tybit0 (Tyapp 1))))))))
                                                                                             (Tyapp word
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0 (Tyapp 1)))))))
                                                                                       (Tyapp fun
                                                                                          (Tyapp component
                                                                                             (Tyapp fun
                                                                                                (Tyapp word
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0
                                                                                                            (Tyapp tybit0
                                                                                                               (Tyapp tybit0
                                                                                                                  (Tyapp tybit0 (Tyapp 1))))))))
                                                                                                (Tyapp word
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0 (Tyapp 1))))))
                                                                                             (Tyapp word
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0
                                                                                                            (Tyapp tybit0
                                                                                                               (Tyapp tybit0 (Tyapp 1)))))))))
                                                                                          (Tyapp component
                                                                                             (Tyapp x86state)
                                                                                             (Tyapp word
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0
                                                                                                            (Tyapp tybit0
                                                                                                               (Tyapp tybit0 (Tyapp 1))))))))))))
                                                                                 (Const memory
                                                                                    (Tyapp component
                                                                                       (Tyapp x86state)
                                                                                       (Tyapp fun
                                                                                          (Tyapp word
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0
                                                                                                            (Tyapp tybit0 (Tyapp 1))))))))
                                                                                          (Tyapp word
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0 (Tyapp 1)))))))))
                                                                              (Comb
                                                                                 (Const bytes64
                                                                                    (Tyapp fun
                                                                                       (Tyapp word
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0 (Tyapp 1))))))))
                                                                                       (Tyapp component
                                                                                          (Tyapp fun
                                                                                             (Tyapp word
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0
                                                                                                            (Tyapp tybit0
                                                                                                               (Tyapp tybit0 (Tyapp 1))))))))
                                                                                             (Tyapp word
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0 (Tyapp 1))))))
                                                                                          (Tyapp word
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0
                                                                                                            (Tyapp tybit0 (Tyapp 1)))))))))))
                                                                                 (Var stack
                                                                                    (Tyapp word
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0 (Tyapp 1))))))))))))
                                                                        (Var s (Tyapp x86state))))
                                                                  (Var ra
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                            (Comb
                                                               (Comb
                                                                  (Const /\
                                                                     (Tyapp fun (Tyapp bool)
                                                                        (Tyapp fun (Tyapp bool) (Tyapp bool))))
                                                                  (Comb
                                                                     (Comb
                                                                        (Const C_ARGUMENTS
                                                                           (Tyapp fun
                                                                              (Tyapp list
                                                                                 (Tyapp word
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0 (Tyapp 1)))))))))
                                                                              (Tyapp fun (Tyapp x86state) (Tyapp bool))))
                                                                        (Comb
                                                                           (Comb
                                                                              (Const CONS
                                                                                 (Tyapp fun
                                                                                    (Tyapp word
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0 (Tyapp 1))))))))
                                                                                    (Tyapp fun
                                                                                       (Tyapp list
                                                                                          (Tyapp word
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0
                                                                                                            (Tyapp tybit0 (Tyapp 1)))))))))
                                                                                       (Tyapp list
                                                                                          (Tyapp word
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0
                                                                                                            (Tyapp tybit0 (Tyapp 1))))))))))))
                                                                              (Var a
                                                                                 (Tyapp word
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0 (Tyapp 1))))))))))
                                                                           (Comb
                                                                              (Comb
                                                                                 (Const CONS
                                                                                    (Tyapp fun
                                                                                       (Tyapp word
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0 (Tyapp 1))))))))
                                                                                       (Tyapp fun
                                                                                          (Tyapp list
                                                                                             (Tyapp word
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0
                                                                                                            (Tyapp tybit0
                                                                                                               (Tyapp tybit0 (Tyapp 1)))))))))
                                                                                          (Tyapp list
                                                                                             (Tyapp word
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0
                                                                                                            (Tyapp tybit0
                                                                                                               (Tyapp tybit0 (Tyapp 1))))))))))))
                                                                                 (Comb
                                                                                    (Const word
                                                                                       (Tyapp fun (Tyapp num)
                                                                                          (Tyapp word
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0
                                                                                                            (Tyapp tybit0 (Tyapp 1))))))))))
                                                                                    (Comb
                                                                                       (Const LENGTH
                                                                                          (Tyapp fun
                                                                                             (Tyapp list
                                                                                                (Tyapp word
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0 (Tyapp 1))))))
                                                                                             (Tyapp num)))
                                                                                       (Var bs
                                                                                          (Tyapp list
                                                                                             (Tyapp word
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0 (Tyapp 1))))))))))
                                                                              (Const NIL
                                                                                 (Tyapp list
                                                                                    (Tyapp word
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0 (Tyapp 1)))))))))))))
                                                                     (Var s (Tyapp x86state))))
                                                               (Comb
                                                                  (Comb
                                                                     (Comb
                                                                        (Const ht_input
                                                                           (Tyapp fun
                                                                              (Tyapp x86state)
                                                                              (Tyapp fun
                                                                                 (Tyapp word
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0 (Tyapp 1))))))))
                                                                                 (Tyapp fun
                                                                                    (Tyapp list
                                                                                       (Tyapp word
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0 (Tyapp 1))))))
                                                                                    (Tyapp bool)))))
                                                                        (Var s (Tyapp x86state)))
                                                                     (Var a
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                                  (Var bs
                                                                     (Tyapp list
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))))))
                                          (Abs (Var s (Tyapp x86state))
                                             (Comb
                                                (Comb
                                                   (Const /\
                                                      (Tyapp fun (Tyapp bool)
                                                         (Tyapp fun (Tyapp bool) (Tyapp bool))))
                                                   (Comb
                                                      (Comb
                                                         (Const =
                                                            (Tyapp fun
                                                               (Tyapp word
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                               (Tyapp fun
                                                                  (Tyapp word
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                  (Tyapp bool))))
                                                         (Comb
                                                            (Comb
                                                               (Const read
                                                                  (Tyapp fun
                                                                     (Tyapp component
                                                                        (Tyapp x86state)
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))
                                                                     (Tyapp fun (Tyapp x86state)
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                               (Const RIP
                                                                  (Tyapp component
                                                                     (Tyapp x86state)
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                            (Var s (Tyapp x86state))))
                                                      (Var ra
                                                         (Tyapp word
                                                            (Tyapp tybit0
                                                               (Tyapp tybit0
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                (Comb
                                                   (Comb
                                                      (Const /\
                                                         (Tyapp fun (Tyapp bool)
                                                            (Tyapp fun (Tyapp bool) (Tyapp bool))))
                                                      (Comb
                                                         (Comb
                                                            (Const =
                                                               (Tyapp fun
                                                                  (Tyapp word
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                  (Tyapp fun
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                     (Tyapp bool))))
                                                            (Comb
                                                               (Comb
                                                                  (Const read
                                                                     (Tyapp fun
                                                                        (Tyapp component
                                                                           (Tyapp x86state)
                                                                           (Tyapp word
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))
                                                                        (Tyapp fun (Tyapp x86state)
                                                                           (Tyapp word
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                                  (Const RSP
                                                                     (Tyapp component
                                                                        (Tyapp x86state)
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                               (Var s (Tyapp x86state))))
                                                         (Comb
                                                            (Comb
                                                               (Const word_add
                                                                  (Tyapp fun
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                     (Tyapp fun
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                               (Var stack
                                                                  (Tyapp word
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                            (Comb
                                                               (Const word
                                                                  (Tyapp fun (Tyapp num)
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                               (Comb
                                                                  (Const NUMERAL
                                                                     (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                  (Comb
                                                                     (Const BIT0
                                                                        (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                     (Comb
                                                                        (Const BIT0
                                                                           (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                        (Comb
                                                                           (Const BIT0
                                                                              (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                           (Comb
                                                                              (Const BIT1
                                                                                 (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                              (Const _0 (Tyapp num)))))))))))
                                                   (Comb
                                                      (Comb
                                                         (Comb
                                                            (Const ht_record_result
                                                               (Tyapp fun
                                                                  (Tyapp word
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                  (Tyapp fun
                                                                     (Tyapp option
                                                                        (Tyapp prod
                                                                           (Tyapp word
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))
                                                                           (Tyapp prod
                                                                              (Tyapp list
                                                                                 (Tyapp word
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))
                                                                              (Tyapp list
                                                                                 (Tyapp word
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))
                                                                     (Tyapp fun (Tyapp x86state) (Tyapp bool)))))
                                                            (Var a
                                                               (Tyapp word
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                         (Comb
                                                            (Const ht_take_record
                                                               (Tyapp fun
                                                                  (Tyapp list
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))
                                                                  (Tyapp option
                                                                     (Tyapp prod
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))
                                                                        (Tyapp prod
                                                                           (Tyapp list
                                                                              (Tyapp word
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))
                                                                           (Tyapp list
                                                                              (Tyapp word
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                            (Var bs
                                                               (Tyapp list
                                                                  (Tyapp word
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))
                                                      (Var s (Tyapp x86state)))))))
                                       (Comb
                                          (Comb
                                             (Const ,,
                                                (Tyapp fun
                                                   (Tyapp fun (Tyapp x86state)
                                                      (Tyapp fun (Tyapp x86state) (Tyapp bool)))
                                                   (Tyapp fun
                                                      (Tyapp fun (Tyapp x86state)
                                                         (Tyapp fun (Tyapp x86state) (Tyapp bool)))
                                                      (Tyapp fun (Tyapp x86state)
                                                         (Tyapp fun (Tyapp x86state) (Tyapp bool))))))
                                             (Comb
                                                (Const MAYCHANGE
                                                   (Tyapp fun
                                                      (Tyapp list
                                                         (Tyapp component
                                                            (Tyapp x86state)
                                                            (Tyapp word
                                                               (Tyapp tybit0
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                      (Tyapp fun (Tyapp x86state)
                                                         (Tyapp fun (Tyapp x86state) (Tyapp bool)))))
                                                (Comb
                                                   (Comb
                                                      (Const CONS
                                                         (Tyapp fun
                                                            (Tyapp component
                                                               (Tyapp x86state)
                                                               (Tyapp word
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))
                                                            (Tyapp fun
                                                               (Tyapp list
                                                                  (Tyapp component
                                                                     (Tyapp x86state)
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                               (Tyapp list
                                                                  (Tyapp component
                                                                     (Tyapp x86state)
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))))
                                                      (Const RIP
                                                         (Tyapp component
                                                            (Tyapp x86state)
                                                            (Tyapp word
                                                               (Tyapp tybit0
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                   (Comb
                                                      (Comb
                                                         (Const CONS
                                                            (Tyapp fun
                                                               (Tyapp component
                                                                  (Tyapp x86state)
                                                                  (Tyapp word
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))
                                                               (Tyapp fun
                                                                  (Tyapp list
                                                                     (Tyapp component
                                                                        (Tyapp x86state)
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                                  (Tyapp list
                                                                     (Tyapp component
                                                                        (Tyapp x86state)
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))))
                                                         (Const RSP
                                                            (Tyapp component
                                                               (Tyapp x86state)
                                                               (Tyapp word
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                      (Comb
                                                         (Comb
                                                            (Const CONS
                                                               (Tyapp fun
                                                                  (Tyapp component
                                                                     (Tyapp x86state)
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))
                                                                  (Tyapp fun
                                                                     (Tyapp list
                                                                        (Tyapp component
                                                                           (Tyapp x86state)
                                                                           (Tyapp word
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                                     (Tyapp list
                                                                        (Tyapp component
                                                                           (Tyapp x86state)
                                                                           (Tyapp word
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))))
                                                            (Const RAX
                                                               (Tyapp component
                                                                  (Tyapp x86state)
                                                                  (Tyapp word
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                         (Comb
                                                            (Comb
                                                               (Const CONS
                                                                  (Tyapp fun
                                                                     (Tyapp component
                                                                        (Tyapp x86state)
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))
                                                                     (Tyapp fun
                                                                        (Tyapp list
                                                                           (Tyapp component
                                                                              (Tyapp x86state)
                                                                              (Tyapp word
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0 (Tyapp 1))))))))))
                                                                        (Tyapp list
                                                                           (Tyapp component
                                                                              (Tyapp x86state)
                                                                              (Tyapp word
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0 (Tyapp 1)))))))))))))
                                                               (Const RDX
                                                                  (Tyapp component
                                                                     (Tyapp x86state)
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                            (Comb
                                                               (Comb
                                                                  (Const CONS
                                                                     (Tyapp fun
                                                                        (Tyapp component
                                                                           (Tyapp x86state)
                                                                           (Tyapp word
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))
                                                                        (Tyapp fun
                                                                           (Tyapp list
                                                                              (Tyapp component
                                                                                 (Tyapp x86state)
                                                                                 (Tyapp word
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0 (Tyapp 1))))))))))
                                                                           (Tyapp list
                                                                              (Tyapp component
                                                                                 (Tyapp x86state)
                                                                                 (Tyapp word
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0 (Tyapp 1)))))))))))))
                                                                  (Const RCX
                                                                     (Tyapp component
                                                                        (Tyapp x86state)
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                               (Comb
                                                                  (Comb
                                                                     (Const CONS
                                                                        (Tyapp fun
                                                                           (Tyapp component
                                                                              (Tyapp x86state)
                                                                              (Tyapp word
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0 (Tyapp 1)))))))))
                                                                           (Tyapp fun
                                                                              (Tyapp list
                                                                                 (Tyapp component
                                                                                    (Tyapp x86state)
                                                                                    (Tyapp word
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0 (Tyapp 1))))))))))
                                                                              (Tyapp list
                                                                                 (Tyapp component
                                                                                    (Tyapp x86state)
                                                                                    (Tyapp word
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0 (Tyapp 1)))))))))))))
                                                                     (Const RDI
                                                                        (Tyapp component
                                                                           (Tyapp x86state)
                                                                           (Tyapp word
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                                  (Comb
                                                                     (Comb
                                                                        (Const CONS
                                                                           (Tyapp fun
                                                                              (Tyapp component
                                                                                 (Tyapp x86state)
                                                                                 (Tyapp word
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0 (Tyapp 1)))))))))
                                                                              (Tyapp fun
                                                                                 (Tyapp list
                                                                                    (Tyapp component
                                                                                       (Tyapp x86state)
                                                                                       (Tyapp word
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0 (Tyapp 1))))))))))
                                                                                 (Tyapp list
                                                                                    (Tyapp component
                                                                                       (Tyapp x86state)
                                                                                       (Tyapp word
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0 (Tyapp 1)))))))))))))
                                                                        (Const RSI
                                                                           (Tyapp component
                                                                              (Tyapp x86state)
                                                                              (Tyapp word
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0 (Tyapp 1)))))))))))
                                                                     (Comb
                                                                        (Comb
                                                                           (Const CONS
                                                                              (Tyapp fun
                                                                                 (Tyapp component
                                                                                    (Tyapp x86state)
                                                                                    (Tyapp word
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0 (Tyapp 1)))))))))
                                                                                 (Tyapp fun
                                                                                    (Tyapp list
                                                                                       (Tyapp component
                                                                                          (Tyapp x86state)
                                                                                          (Tyapp word
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0
                                                                                                            (Tyapp tybit0 (Tyapp 1))))))))))
                                                                                    (Tyapp list
                                                                                       (Tyapp component
                                                                                          (Tyapp x86state)
                                                                                          (Tyapp word
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0
                                                                                                      (Tyapp tybit0
                                                                                                         (Tyapp tybit0
                                                                                                            (Tyapp tybit0 (Tyapp 1)))))))))))))
                                                                           (Const R8
                                                                              (Tyapp component
                                                                                 (Tyapp x86state)
                                                                                 (Tyapp word
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0 (Tyapp 1)))))))))))
                                                                        (Const NIL
                                                                           (Tyapp list
                                                                              (Tyapp component
                                                                                 (Tyapp x86state)
                                                                                 (Tyapp word
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0
                                                                                                   (Tyapp tybit0 (Tyapp 1)))))))))))))))))))))
                                          (Comb
                                             (Comb
                                                (Const ,,
                                                   (Tyapp fun
                                                      (Tyapp fun (Tyapp x86state)
                                                         (Tyapp fun (Tyapp x86state) (Tyapp bool)))
                                                      (Tyapp fun
                                                         (Tyapp fun (Tyapp x86state)
                                                            (Tyapp fun (Tyapp x86state) (Tyapp bool)))
                                                         (Tyapp fun (Tyapp x86state)
                                                            (Tyapp fun (Tyapp x86state) (Tyapp bool))))))
                                                (Comb
                                                   (Const MAYCHANGE
                                                      (Tyapp fun
                                                         (Tyapp list
                                                            (Tyapp component (Tyapp x86state) (Tyapp bool)))
                                                         (Tyapp fun (Tyapp x86state)
                                                            (Tyapp fun (Tyapp x86state) (Tyapp bool)))))
                                                   (Const SOME_FLAGS
                                                      (Tyapp list
                                                         (Tyapp component (Tyapp x86state) (Tyapp bool))))))
                                             (Comb
                                                (Comb
                                                   (Const ,,
                                                      (Tyapp fun
                                                         (Tyapp fun (Tyapp x86state)
                                                            (Tyapp fun (Tyapp x86state) (Tyapp bool)))
                                                         (Tyapp fun
                                                            (Tyapp fun (Tyapp x86state)
                                                               (Tyapp fun (Tyapp x86state) (Tyapp bool)))
                                                            (Tyapp fun (Tyapp x86state)
                                                               (Tyapp fun (Tyapp x86state) (Tyapp bool))))))
                                                   (Comb
                                                      (Const MAYCHANGE
                                                         (Tyapp fun
                                                            (Tyapp list
                                                               (Tyapp component
                                                                  (Tyapp x86state)
                                                                  (Tyapp list
                                                                     (Tyapp address_uarch_event
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                            (Tyapp fun (Tyapp x86state)
                                                               (Tyapp fun (Tyapp x86state) (Tyapp bool)))))
                                                      (Comb
                                                         (Comb
                                                            (Const CONS
                                                               (Tyapp fun
                                                                  (Tyapp component
                                                                     (Tyapp x86state)
                                                                     (Tyapp list
                                                                        (Tyapp address_uarch_event
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                                  (Tyapp fun
                                                                     (Tyapp list
                                                                        (Tyapp component
                                                                           (Tyapp x86state)
                                                                           (Tyapp list
                                                                              (Tyapp
                                                                                 address_uarch_event
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0 (Tyapp 1)))))))))))
                                                                     (Tyapp list
                                                                        (Tyapp component
                                                                           (Tyapp x86state)
                                                                           (Tyapp list
                                                                              (Tyapp
                                                                                 address_uarch_event
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0 (Tyapp 1))))))))))))))
                                                            (Const events
                                                               (Tyapp component
                                                                  (Tyapp x86state)
                                                                  (Tyapp list
                                                                     (Tyapp address_uarch_event
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))))
                                                         (Const NIL
                                                            (Tyapp list
                                                               (Tyapp component
                                                                  (Tyapp x86state)
                                                                  (Tyapp list
                                                                     (Tyapp address_uarch_event
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))))))
                                                (Comb
                                                   (Const MAYCHANGE
                                                      (Tyapp fun
                                                         (Tyapp list
                                                            (Tyapp component
                                                               (Tyapp x86state)
                                                               (Tyapp word
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                         (Tyapp fun (Tyapp x86state)
                                                            (Tyapp fun (Tyapp x86state) (Tyapp bool)))))
                                                   (Comb
                                                      (Comb
                                                         (Const CONS
                                                            (Tyapp fun
                                                               (Tyapp component
                                                                  (Tyapp x86state)
                                                                  (Tyapp word
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))
                                                               (Tyapp fun
                                                                  (Tyapp list
                                                                     (Tyapp component
                                                                        (Tyapp x86state)
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                                  (Tyapp list
                                                                     (Tyapp component
                                                                        (Tyapp x86state)
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))))
                                                         (Comb
                                                            (Comb
                                                               (Const :>
                                                                  (Tyapp fun
                                                                     (Tyapp component
                                                                        (Tyapp x86state)
                                                                        (Tyapp fun
                                                                           (Tyapp word
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                           (Tyapp word
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))
                                                                     (Tyapp fun
                                                                        (Tyapp component
                                                                           (Tyapp fun
                                                                              (Tyapp word
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0 (Tyapp 1))))))))
                                                                              (Tyapp word
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))
                                                                           (Tyapp word
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))
                                                                        (Tyapp component
                                                                           (Tyapp x86state)
                                                                           (Tyapp word
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))))
                                                               (Const memory
                                                                  (Tyapp component
                                                                     (Tyapp x86state)
                                                                     (Tyapp fun
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))
                                                            (Comb
                                                               (Const bytes64
                                                                  (Tyapp fun
                                                                     (Tyapp word
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                     (Tyapp component
                                                                        (Tyapp fun
                                                                           (Tyapp word
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                           (Tyapp word
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))
                                                               (Comb
                                                                  (Comb
                                                                     (Const word_sub
                                                                        (Tyapp fun
                                                                           (Tyapp word
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))
                                                                           (Tyapp fun
                                                                              (Tyapp word
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0 (Tyapp 1))))))))
                                                                              (Tyapp word
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0
                                                                                             (Tyapp tybit0
                                                                                                (Tyapp tybit0 (Tyapp 1)))))))))))
                                                                     (Var stack
                                                                        (Tyapp word
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                                  (Comb
                                                                     (Const word
                                                                        (Tyapp fun (Tyapp num)
                                                                           (Tyapp word
                                                                              (Tyapp tybit0
                                                                                 (Tyapp tybit0
                                                                                    (Tyapp tybit0
                                                                                       (Tyapp tybit0
                                                                                          (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1))))))))))
                                                                     (Comb
                                                                        (Const NUMERAL
                                                                           (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                        (Comb
                                                                           (Const BIT0
                                                                              (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                           (Comb
                                                                              (Const BIT0
                                                                                 (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                              (Comb
                                                                                 (Const BIT0
                                                                                    (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                                 (Comb
                                                                                    (Const BIT1
                                                                                       (Tyapp fun (Tyapp num) (Tyapp num)))
                                                                                    (Const _0 (Tyapp num))))))))))))
                                                      (Const NIL
                                                         (Tyapp list
                                                            (Tyapp component
                                                               (Tyapp x86state)
                                                               (Tyapp word
                                                                  (Tyapp tybit0
                                                                     (Tyapp tybit0
                                                                        (Tyapp tybit0
                                                                           (Tyapp tybit0
                                                                              (Tyapp tybit0 (Tyapp tybit0 (Tyapp 1)))))))))))))))))))))))))))))

(NewAxiom
   (Comb
      (Const ?
         (Tyapp fun
            (Tyapp fun (Tyapp fun (Tyapp ind) (Tyapp ind)) (Tyapp bool))
            (Tyapp bool)))
      (Abs (Var f (Tyapp fun (Tyapp ind) (Tyapp ind)))
         (Comb
            (Comb
               (Const /\
                  (Tyapp fun (Tyapp bool) (Tyapp fun (Tyapp bool) (Tyapp bool))))
               (Comb
                  (Const ONE_ONE
                     (Tyapp fun (Tyapp fun (Tyapp ind) (Tyapp ind)) (Tyapp bool)))
                  (Var f (Tyapp fun (Tyapp ind) (Tyapp ind)))))
            (Comb
               (Const ~ (Tyapp fun (Tyapp bool) (Tyapp bool)))
               (Comb
                  (Const ONTO
                     (Tyapp fun (Tyapp fun (Tyapp ind) (Tyapp ind)) (Tyapp bool)))
                  (Var f (Tyapp fun (Tyapp ind) (Tyapp ind)))))))))

(NewAxiom
   (Comb
      (Const !
         (Tyapp fun
            (Tyapp fun (Tyapp fun (Tyvar A) (Tyapp bool)) (Tyapp bool))
            (Tyapp bool)))
      (Abs (Var P (Tyapp fun (Tyvar A) (Tyapp bool)))
         (Comb
            (Const !
               (Tyapp fun (Tyapp fun (Tyvar A) (Tyapp bool)) (Tyapp bool)))
            (Abs (Var x (Tyvar A))
               (Comb
                  (Comb
                     (Const ==>
                        (Tyapp fun (Tyapp bool)
                           (Tyapp fun (Tyapp bool) (Tyapp bool))))
                     (Comb
                        (Var P (Tyapp fun (Tyvar A) (Tyapp bool)))
                        (Var x (Tyvar A))))
                  (Comb
                     (Var P (Tyapp fun (Tyvar A) (Tyapp bool)))
                     (Comb
                        (Const @
                           (Tyapp fun (Tyapp fun (Tyvar A) (Tyapp bool)) (Tyvar A)))
                        (Var P (Tyapp fun (Tyvar A) (Tyapp bool)))))))))))

(NewAxiom
   (Comb
      (Const !
         (Tyapp fun
            (Tyapp fun (Tyapp fun (Tyvar A) (Tyvar B)) (Tyapp bool))
            (Tyapp bool)))
      (Abs (Var t (Tyapp fun (Tyvar A) (Tyvar B)))
         (Comb
            (Comb
               (Const =
                  (Tyapp fun (Tyapp fun (Tyvar A) (Tyvar B))
                     (Tyapp fun (Tyapp fun (Tyvar A) (Tyvar B)) (Tyapp bool))))
               (Abs (Var x (Tyvar A))
                  (Comb
                     (Var t (Tyapp fun (Tyvar A) (Tyvar B)))
                     (Var x (Tyvar A)))))
            (Var t (Tyapp fun (Tyvar A) (Tyvar B)))))))
