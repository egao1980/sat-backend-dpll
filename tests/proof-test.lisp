(in-package #:sat-backend-dpll/tests)

;;; DRAT proofs (0.2.0, egao1980/sat-backend-dpll#2): one clause per refuted
;;; branch, RAT clauses for pure literals, deletions on backtrack.

(defun dpll-proof (cnf backend &rest args)
  "Solve CNF with a proof collector. Returns (values sat record)."
  (let ((c (make-proof-collector)))
    (let ((sat (nth-value 1 (apply #'solve cnf :backend backend :proof c args))))
      (values sat (car (last (proof-records c)))))))

(defun adds (record)
  (loop for line in (proof-record-lines record) when (eq :add (car line)) collect (cdr line)))

(defun deletes (record)
  (loop for line in (proof-record-lines record) when (eq :delete (car line)) collect (cdr line)))

(deftest proof-feature
  (ok (member :proof (backend-features (make-instance 'dpll-backend))))
  (ok (member :proof (backend-features (make-instance 'dpll-backend :heuristic :first
                                                                    :pure-literals nil)))))

(deftest-parametrize proof-checks-run
    ((backend)
     :ids ("dlis-pure" "first-no-pure")
     ((make-instance 'dpll-backend))
     ((make-instance 'dpll-backend :heuristic :first :pure-literals nil)))
  (let ((results (sat-protocol/conformance:run-proof-checks backend)))
    (ok (plusp (length results)))
    (ok (every (lambda (r) (eq r :passed)) results) "every proof check ran and passed")))

(deftest-parametrize proof-larger-unsat
    ((file pure)
     :ids ("unsat-1" "unsat-2" "unsat-3" "unsat-1-no-pure")
     ("rand3-50-218-unsat-1.cnf" t) ("rand3-50-218-unsat-2.cnf" t)
     ("rand3-50-218-unsat-3.cnf" t) ("rand3-50-218-unsat-1.cnf" nil))
  (let ((cnf (read-dimacs (backend-fixture file)))
        (b (make-instance 'dpll-backend :pure-literals pure)))
    (multiple-value-bind (sat r) (dpll-proof cnf b)
      (ok (null sat))
      (ok (eq :unsat (proof-record-status r)))
      (ok (eq t (check-unsat-proof (proof-record-cnf r) (proof-record-lines r)))
          "the DRAT proof checks")
      (ok (null (car (last (adds r)))) "the last lemma is the empty clause")
      (ok (deletes r) "refuted subtrees' clauses are deleted"))))

(deftest proof-pure-literals-rat
  ;; Pure literals fire inside the search on these instances; their clauses
  ;; are RAT, and the proof still checks.
  (let ((pure-seen nil))
    (dolist (file '("rand3-50-218-unsat-1.cnf" "rand3-50-218-unsat-2.cnf" "rand3-50-218-unsat-3.cnf"))
      (let ((b (make-instance 'dpll-backend)))
        (multiple-value-bind (sat r) (dpll-proof (read-dimacs (backend-fixture file)) b)
          (ok (null sat))
          (when (plusp (stats b :pure-literals)) (setf pure-seen t))
          (ok (eq t (check-unsat-proof (proof-record-cnf r) (proof-record-lines r)))))))
    (ok pure-seen "pure-literal elimination ran under a proof")))

(deftest proof-pigeonhole
  (multiple-value-bind (clauses n) (pigeonhole 5 4)
    (multiple-value-bind (sat r) (dpll-proof (clauses->cnf clauses n) (make-instance 'dpll-backend))
      (ok (null sat))
      (ok (eq t (check-unsat-proof (proof-record-cnf r) (proof-record-lines r)))))))

(deftest proof-assumption-conflicts
  ;; Contradicting assumptions, and an input conflict under assumptions.
  (let ((cnf (clauses->cnf '((1 2)) 2)))
    (let ((c (make-proof-collector)))
      (ok (null (nth-value 1 (solve cnf :backend (make-instance 'dpll-backend)
                                        :assumptions (list (lit-formula 1) (lit-formula -1))
                                        :proof c))))
      (let ((r (car (last (proof-records c)))))
        (ok (eq t (check-unsat-proof (proof-record-cnf r) (proof-record-lines r)
                                     :assumptions (proof-record-assumptions r)))))))
  (let ((cnf (clauses->cnf '((-1 2) (-2 3)) 3)) (c (make-proof-collector)))
    (ok (null (nth-value 1 (solve cnf :backend (make-instance 'dpll-backend)
                                      :assumptions (list (lit-formula 1) (lit-formula -3))
                                      :proof c))))
    (let ((r (car (last (proof-records c)))))
      (ok (equal '((-1 3)) (mapcar (lambda (c) (sort (copy-list c) #'<)) (adds r)))
          "one clause: the negated assumptions")
      (ok (eq t (check-unsat-proof (proof-record-cnf r) (proof-record-lines r)
                                   :assumptions '(1 -3)))))))

(deftest proof-search-unchanged
  ;; A sink changes nothing about the search: same answer, same counters.
  (dolist (file '("rand3-50-218-sat-1.cnf" "rand3-50-218-unsat-1.cnf"))
    (let ((cnf (read-dimacs (backend-fixture file)))
          (plain (make-instance 'dpll-backend))
          (logged (make-instance 'dpll-backend)))
      (let ((m1 (multiple-value-list (solve cnf :backend plain)))
            (m2 (multiple-value-list (solve cnf :backend logged :proof (make-proof-collector)))))
        (ok (equal m1 m2) (format nil "~A: same answer" file))
        (ok (equal (dpll-backend-statistics plain) (dpll-backend-statistics logged))
            (format nil "~A: same statistics" file))))))

(deftest proof-drat-text
  (multiple-value-bind (clauses n) (pigeonhole 4 3)
    (let* ((cnf (clauses->cnf clauses n))
           (text (with-output-to-string (s)
                   (solve cnf :backend (make-instance 'dpll-backend) :proof s))))
      (ok (search "c search" text))
      (ok (eq t (check-unsat-proof cnf text)) "the DRAT text checks"))))

(defun best-time (thunk &optional (runs 3))
  "Least wall time of RUNS calls of THUNK, in milliseconds."
  (loop repeat runs
        minimize (let ((start (get-internal-real-time)))
                   (funcall thunk)
                   (round (* 1000 (- (get-internal-real-time) start))
                          internal-time-units-per-second))))

(deftest proof-timing
  ;; Prints solve times without a sink, with a collector, and with a DRAT
  ;; stream (best of 3). Only correctness is asserted.
  (dolist (instance (list (list "php-8-7" (multiple-value-call #'clauses->cnf (pigeonhole 8 7)))
                          (list "php-9-8" (multiple-value-call #'clauses->cnf (pigeonhole 9 8)))))
    (destructuring-bind (name cnf) instance
      (let* ((b (make-instance 'dpll-backend))
             (plain (best-time (lambda () (solve cnf :backend b))))
             (collect (best-time (lambda () (solve cnf :backend b :proof (make-proof-collector)))))
             (drat (best-time (lambda () (solve cnf :backend b :proof (make-broadcast-stream))))))
        (format t "~&;; proof timing ~A: no sink ~D ms, collector ~D ms, DRAT stream ~D ms (~D decisions)~%"
                name plain collect drat (stats b :decisions))
        (ok (null (nth-value 1 (solve cnf :backend b))) (format nil "~A: UNSAT" name))))))
