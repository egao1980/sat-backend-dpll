(defsystem "sat-backend-dpll"
  :version "0.2.0"
  :description "sat-protocol backend: DPLL with unit propagation, pure-literal elimination and decision heuristics"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ((:version "sat-protocol" "0.4.0"))
  :serial t
  :pathname "src"
  :components ((:file "package")
               (:file "dpll"))
  :in-order-to ((test-op (test-op "sat-backend-dpll/tests"))))

(defsystem "sat-backend-dpll/tests"
  ;; sat-protocol 0.6: the conformance suite replays the session model's traces
  :depends-on ("sat-backend-dpll" (:version "sat-protocol" "0.6.0") "sat-protocol/conformance"
               (:version "rove" "0.15.1") (:version "rove-fixtures" "0.1.2"))
  :pathname "tests"
  :serial t
  :components ((:file "package")
               (:file "dpll-test")
               (:file "oracle-test")
               (:file "proof-test"))
  :perform (test-op (o c)
             (unless (symbol-call :sat-backend-dpll/tests :run-with-dpll)
               (error "tests failed for ~A" (component-name c)))))
