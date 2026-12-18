(Sequent ()
   (Comb
      (Const !
         (Tyapp fun (Tyapp fun (Tyapp num) (Tyapp bool)) (Tyapp bool)))
      (Abs (Var n (Tyapp num))
         (Comb
            (Const !
               (Tyapp fun (Tyapp fun (Tyapp num) (Tyapp bool)) (Tyapp bool)))
            (Abs (Var x (Tyapp num))
               (Comb
                  (Const !
                     (Tyapp fun (Tyapp fun (Tyapp num) (Tyapp bool)) (Tyapp bool)))
                  (Abs (Var y (Tyapp num))
                     (Comb
                        (Const !
                           (Tyapp fun
                              (Tyapp fun (Tyapp num) (Tyapp bool))
                              (Tyapp bool)))
                        (Abs (Var z (Tyapp num))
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
                                             (Const <=
                                                (Tyapp fun (Tyapp num)
                                                   (Tyapp fun (Tyapp num) (Tyapp bool))))
                                             (Comb
                                                (Const NUMERAL (Tyapp fun (Tyapp num) (Tyapp num)))
                                                (Comb
                                                   (Const BIT1 (Tyapp fun (Tyapp num) (Tyapp num)))
                                                   (Comb
                                                      (Const BIT1 (Tyapp fun (Tyapp num) (Tyapp num)))
                                                      (Const _0 (Tyapp num))))))
                                          (Var n (Tyapp num))))
                                    (Comb
                                       (Comb
                                          (Const /\
                                             (Tyapp fun (Tyapp bool)
                                                (Tyapp fun (Tyapp bool) (Tyapp bool))))
                                          (Comb
                                             (Const ~ (Tyapp fun (Tyapp bool) (Tyapp bool)))
                                             (Comb
                                                (Comb
                                                   (Const =
                                                      (Tyapp fun (Tyapp num)
                                                         (Tyapp fun (Tyapp num) (Tyapp bool))))
                                                   (Var x (Tyapp num)))
                                                (Comb
                                                   (Const NUMERAL (Tyapp fun (Tyapp num) (Tyapp num)))
                                                   (Const _0 (Tyapp num))))))
                                       (Comb
                                          (Comb
                                             (Const /\
                                                (Tyapp fun (Tyapp bool)
                                                   (Tyapp fun (Tyapp bool) (Tyapp bool))))
                                             (Comb
                                                (Const ~ (Tyapp fun (Tyapp bool) (Tyapp bool)))
                                                (Comb
                                                   (Comb
                                                      (Const =
                                                         (Tyapp fun (Tyapp num)
                                                            (Tyapp fun (Tyapp num) (Tyapp bool))))
                                                      (Var y (Tyapp num)))
                                                   (Comb
                                                      (Const NUMERAL (Tyapp fun (Tyapp num) (Tyapp num)))
                                                      (Const _0 (Tyapp num))))))
                                          (Comb
                                             (Const ~ (Tyapp fun (Tyapp bool) (Tyapp bool)))
                                             (Comb
                                                (Comb
                                                   (Const =
                                                      (Tyapp fun (Tyapp num)
                                                         (Tyapp fun (Tyapp num) (Tyapp bool))))
                                                   (Var z (Tyapp num)))
                                                (Comb
                                                   (Const NUMERAL (Tyapp fun (Tyapp num) (Tyapp num)))
                                                   (Const _0 (Tyapp num)))))))))
                              (Comb
                                 (Const ~ (Tyapp fun (Tyapp bool) (Tyapp bool)))
                                 (Comb
                                    (Comb
                                       (Const =
                                          (Tyapp fun (Tyapp num)
                                             (Tyapp fun (Tyapp num) (Tyapp bool))))
                                       (Comb
                                          (Comb
                                             (Const +
                                                (Tyapp fun (Tyapp num)
                                                   (Tyapp fun (Tyapp num) (Tyapp num))))
                                             (Comb
                                                (Comb
                                                   (Const EXP
                                                      (Tyapp fun (Tyapp num)
                                                         (Tyapp fun (Tyapp num) (Tyapp num))))
                                                   (Var x (Tyapp num)))
                                                (Var n (Tyapp num))))
                                          (Comb
                                             (Comb
                                                (Const EXP
                                                   (Tyapp fun (Tyapp num)
                                                      (Tyapp fun (Tyapp num) (Tyapp num))))
                                                (Var y (Tyapp num)))
                                             (Var n (Tyapp num)))))
                                    (Comb
                                       (Comb
                                          (Const EXP
                                             (Tyapp fun (Tyapp num)
                                                (Tyapp fun (Tyapp num) (Tyapp num))))
                                          (Var z (Tyapp num)))
                                       (Var n (Tyapp num)))))))))))))))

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
