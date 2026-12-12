;;;; oracle.lisp — heddle's answers, as JSON, for the Swift tests to replay
;;;; (Tests/HeddleTests/Oracle/*.json). heddle is the oracle: what it answers,
;;;; swift-heddle must.
;;;;
;;;;   sbcl --non-interactive --eval '(load "~/quicklisp/setup.lisp")' \
;;;;        --eval '(ql:quickload "heddle/fuzz" :silent t)' \
;;;;        --load Tools/oracle.lisp
;;;;
;;;; Run from the package root, after Tools/suite-cases.py. The corpora:
;;;;   qt3.json    — the QT3 regex calls the regex baseline replays
;;;;   suite.json  — the XSLT 3.0 suite's regex-syntax, -xslt20 and -classes
;;;;                 patterns with their match and non-match strings
;;;;   fuzz.json   — heddle's own fuzzer's patterns and inputs (tests/fuzz.lisp)
;;;;   fuzz40.json — 4.0's constructs: look-arounds, \b, named groups, classes
;;;;                 with subtraction and properties, case pairs past ASCII
;;;;   digits.json — a digit past ASCII where the grammar says [0-9]: `$٣',
;;;;                 `(a)\١', `a{٣}' and kin, each beside its ASCII control
;;;;                 (plan-1053; heddle reads them as the spec does from cc753ed)
;;;; ORACLE_CORPORA, if set, names the corpora to write ("digits" or
;;;; "qt3,suite"); unset, all five. The heddle loaded, its directory and its
;;;; git HEAD are printed first: record with the heddle you mean.
;;;; Oracle/PROVENANCE says which heddle wrote each corpus: a line a corpus,
;;;; its name, heddle's git HEAD (with "-dirty" when that checkout had
;;;; uncommitted changes) and the date, tab-separated. A run rewrites the
;;;; lines of the corpora it writes and keeps the others. The tests never
;;;; read it; the corpora stay bare JSON arrays (plan-1054).
;;;; Each case also says whether its pattern compiles under each dialect tier.
;;;; Offsets are UTF-8 byte offsets, as the Swift side reads them.

(defpackage #:swift-heddle-oracle (:use #:cl))
(in-package #:swift-heddle-oracle)

(defparameter *qt3-calls*
  (merge-pathnames "git/swift-xml-vocabularies-regexbench/Benchmarks/RegexBaseline/qt3-regex-calls.json"
                   (user-homedir-pathname)))

;;; -------------------------------------------------------------------
;;; JSON, the little needed
;;; -------------------------------------------------------------------

(defun write-json-string (s out)
  (write-char #\" out)
  (loop for c across s
        do (case c
             (#\" (write-string "\\\"" out))
             (#\\ (write-string "\\\\" out))
             (#\Newline (write-string "\\n" out))
             (#\Return (write-string "\\r" out))
             (#\Tab (write-string "\\t" out))
             (t (if (< (char-code c) 32)
                    (format out "\\u~4,'0x" (char-code c))
                    (write-char c out)))))
  (write-char #\" out))

(defun write-json (x out)
  (cond ((eq x :null) (write-string "null" out))
        ((eq x :true) (write-string "true" out))
        ((eq x :false) (write-string "false" out))
        ((stringp x) (write-json-string x out))
        ((integerp x) (format out "~d" x))
        ((and (consp x) (eq (car x) :object))
         (write-char #\{ out)
         (loop for ((k . v) . more) on (cdr x)
               do (write-json-string k out) (write-char #\: out) (write-json v out)
                  (when more (write-char #\, out)))
         (write-char #\} out))
        ((listp x)
         (write-char #\[ out)
         (loop for (v . more) on x
               do (write-json v out) (when more (write-char #\, out)))
         (write-char #\] out))
        (t (error "no JSON for ~s" x))))

;;; Reading the QT3 calls: a JSON array of arrays of strings, all this needs.
(defun read-json-string-array-of-arrays (path)
  (let ((text (with-open-file (in path :external-format :utf-8)
                (let ((s (make-string (file-length in))))
                  (subseq s 0 (read-sequence s in)))))
        (i 0) (result '()))
    (labels ((skip () (loop while (and (< i (length text)) (member (char text i) '(#\Space #\Newline #\Tab #\Return #\,))) do (incf i)))
             (str ()
               (incf i)                  ; the opening quote
               (with-output-to-string (o)
                 (loop for c = (char text i)
                       do (incf i)
                          (cond ((char= c #\") (return))
                                ((char= c #\\)
                                 (let ((e (char text i)))
                                   (incf i)
                                   (case e
                                     (#\n (write-char #\Newline o))
                                     (#\r (write-char #\Return o))
                                     (#\t (write-char #\Tab o))
                                     (#\b (write-char (code-char 8) o))
                                     (#\f (write-char (code-char 12) o))
                                     (#\u (let ((code (parse-integer text :start i :end (+ i 4) :radix 16)))
                                            (incf i 4)
                                            ;; a surrogate pair
                                            (if (and (<= #xD800 code #xDBFF) (char= (char text i) #\\))
                                                (let ((low (parse-integer text :start (+ i 2) :end (+ i 6) :radix 16)))
                                                  (incf i 6)
                                                  (write-char (code-char (+ #x10000 (ash (- code #xD800) 10) (- low #xDC00))) o))
                                                (write-char (code-char code) o))))
                                     (t (write-char e o)))))
                                (t (write-char c o)))))))
      (skip) (incf i)                   ; [
      (loop (skip)
            (when (char= (char text i) #\]) (return))
            (incf i)                    ; inner [
            (let ((row '()))
              (loop (skip)
                    (when (char= (char text i) #\]) (incf i) (return))
                    (push (str) row))
              (push (nreverse row) result)))
      (nreverse result))))

;;; -------------------------------------------------------------------
;;; heddle's answers for one case
;;; -------------------------------------------------------------------

(defun utf8-offsets (s)
  "A vector: the UTF-8 offset of each character position 0..(length s)."
  (let ((v (make-array (1+ (length s)))) (o 0))
    (loop for i from 0 below (length s)
          do (setf (aref v i) o)
             (let ((c (char-code (char s i))))
               (incf o (cond ((< c #x80) 1) ((< c #x800) 2) ((< c #x10000) 3) (t 4)))))
    (setf (aref v (length s)) o)
    v))

(defun flag-keys (flags)
  (list :case-insensitive (and (find #\i flags) t)
        :multiline (and (find #\m flags) t)
        :single-line (and (find #\s flags) t)
        :extended (and (find #\x flags) t)
        :quote (and (find #\q flags) t)
        :comments (and (find #\c flags) t)))

(defun error-kind (e)
  (if (typep e 'heddle:regex-backtrack-limit-exceeded) "limit" "error"))

(defmacro answer (form &optional (key "error"))
  `(handler-case ,form
     (heddle:regex-backtrack-limit-exceeded () "limit")
     (error () ,key)))

(defparameter *tiers* '(:xpath-2.0 :xpath-3.0 :xpath-4.0 :maximal))

(defun tiers-json (pattern flags)
  "Whether PATTERN compiles under each dialect tier, lowest first."
  (loop for tier in *tiers*
        collect (let ((heddle::*regex-dialect* tier))
                  (handler-case (progn (apply #'heddle:compile-xpath-regex pattern (flag-keys flags)) "ok")
                    (error () "error")))))

(defun case-json (pattern flags input replacement)
  "heddle's answers for PATTERN under FLAGS over INPUT, as a JSON object."
  (let ((offsets (utf8-offsets input))
        (fields (list (cons "pattern" pattern) (cons "flags" flags) (cons "input" input)
                      (cons "tiers" (tiers-json pattern flags)))))
    (when replacement (push (cons "replacement" replacement) (cdr (last fields))))
    (let ((cr (handler-case (apply #'heddle:compile-xpath-regex pattern (flag-keys flags))
                (error () nil))))
      (if (null cr)
          (append (list :object) fields (list (cons "compile" "error")))
          (append
           (list :object) fields
           (list (cons "compile" "ok")
                 (cons "matches" (answer (if (heddle:xpath-regex-match-p cr input) :true :false)))
                 (cons "all"
                       (answer
                        (mapcar (lambda (m)
                                  (list* (aref offsets (heddle:match-result-start m))
                                         (aref offsets (heddle:match-result-end m))
                                         (loop for n from 1 below (length (heddle:match-result-groups m))
                                               for g = (svref (heddle:match-result-groups m) n)
                                               collect (if (and g (car g) (cdr g))
                                                           (list (aref offsets (car g)) (aref offsets (cdr g)))
                                                           :null))))
                                (heddle:xpath-regex-scan-all cr input))))
                 (cons "replace" (answer (heddle:xpath-regex-replace-all cr input (or replacement "[$1]"))))
                 (cons "tokenize" (answer (heddle:xpath-regex-split cr input)))))))))

;;; -------------------------------------------------------------------
;;; The corpora
;;; -------------------------------------------------------------------

(defun flag-string-p (s) (and (< (length s) 7) (every (lambda (c) (find c "imsxqc")) s)))

(defun qt3-cases ()
  "Each QT3 call as (pattern flags input replacement): [input pattern],
   [input pattern flags], [input pattern replacement], [input pattern
   replacement flags]."
  (remove-duplicates
   (loop for call in (read-json-string-array-of-arrays *qt3-calls*)
         collect (destructuring-bind (input pattern &optional third fourth) call
                   (cond (fourth (list pattern fourth input third))
                         ((and third (flag-string-p third)) (list pattern third input nil))
                         (t (list pattern "" input third)))))
   :test #'equal))

(defun fuzz-cases (seeds per-seed inputs)
  (loop for seed in seeds
        append (let ((heddle-fuzz::*rs* (sb-ext:seed-random-state seed)))
                 (loop repeat per-seed
                       for pattern = (heddle-fuzz::pattern-string (heddle-fuzz::generate-pattern))
                       for flags = (heddle-fuzz::random-flags)
                       for flag-string = (format nil "~{~(~a~)~}" flags)
                       append (loop repeat inputs
                                    collect (list pattern flag-string (heddle-fuzz::generate-input flags) nil))))))

;;; 4.0's constructs, in the fuzzer's tree shape: heddle-fuzz's GEN with more
;;; atoms. (:look kind tree) for a look-around, (:named n tree) and (:kref n)
;;; for 4.0's names; a lookbehind holds alternatives of single characters.

(defparameter +literals-40+ '("a" "b" "x" " " "\\." "é" "É" "σ" "Σ" "ς" "ß" "\\n"))

(defparameter +classes-40+ '("[a-c]" "[^a]" "\\d" "\\w" "\\W" "\\s" "\\S" "\\i" "\\c" "\\I" "\\C"
                             "\\p{Lu}" "\\P{L}" "\\p{Ll}" "\\p{IsGreek}" "\\p{Nd}" "[a-z-[aeiou]]"
                             "[\\p{L}-[a-z]]" "[é-ê]" "[σ-ω]" "." "[^\\p{IsBasicLatin}]"))

(defvar *names* 0)

(defun gen-40 (depth closed names)
  "A tree; CLOSED the groups closed before it, NAMES the named groups closed
   before it. Returns (values tree closed names)."
  (let ((rs heddle-fuzz::*rs*))
    (flet ((pick (seq) (elt seq (random (length seq) rs)))
           (chance (n) (zerop (random n rs))))
      (case (random (if (<= depth 0) 7 15) rs)
        ((0 1) (values (list :lit (pick +literals-40+)) closed names))
        ((2 3) (values (list :raw (pick +classes-40+)) closed names))
        (4 (values (list :raw (pick '("^" "$" "\\b" "\\B"))) closed names))
        (5 (cond ((and names (chance 2)) (values (list :raw (format nil "\\k<~a>" (pick names))) closed names))
                 ((plusp closed) (values (list :backref (1+ (random (min closed 9) rs))) closed names))
                 (t (values (list :lit "a") closed names))))
        (6 (values (list :raw (format nil "(?<~a~a)" (if (chance 2) "=" "!")
                                      (pick '("a" "b|c" "\\d" "é|ab" "[a-c]x" ""))))
                   closed names))
        ((7 8) (let ((kids '()) (c closed) (n names))
                 (dotimes (i (+ 2 (random 3 rs)))
                   (multiple-value-bind (k c2 n2) (gen-40 (1- depth) c n) (push k kids) (setf c c2 n n2)))
                 (values (cons :seq (nreverse kids)) c n)))
        (9 (let ((kids '()) (c closed) (n names))
             (dotimes (i (+ 2 (random 2 rs)))
               (multiple-value-bind (k c2 n2) (gen-40 (1- depth) c n) (push k kids) (setf c c2 n n2)))
             (values (cons :alt (nreverse kids)) c n)))
        (10 (multiple-value-bind (k c n) (gen-40 (1- depth) closed names)
              (values (list :group k) (1+ c) n)))
        (11 (multiple-value-bind (k c n) (gen-40 (1- depth) closed names)
              (let ((name (format nil "n~d" (incf *names*))))
                (values (list :seq (list :raw (format nil "(?<~a>" name)) k (list :raw ")"))
                        (1+ c) (cons name n)))))
        (12 (multiple-value-bind (k c n) (gen-40 (1- depth) closed names)
              (values (list :seq (list :raw (if (chance 2) "(?=" "(?!")) k (list :raw ")")) c n)))
        (t (multiple-value-bind (k c n) (gen-40 (1- depth) closed names)
             (let* ((kind (random 6 rs))
                    (min (case kind (0 0) (1 1) (2 0) (t (random 3 rs))))
                    (max (case kind (0 nil) (1 nil) (2 1) (3 min) (4 (+ min (random 3 rs))) (t nil))))
               (values (list :quant (list :nc k) min max (chance 4)) c n))))))))

(defun fuzz-40-cases (seeds per-seed inputs)
  (loop for seed in seeds
        append (let ((heddle-fuzz::*rs* (sb-ext:seed-random-state seed)) (*names* 0))
                 (loop repeat per-seed
                       for pattern = (heddle-fuzz::pattern-string (values (gen-40 4 0 '())))
                       for flags = (remove nil (list (and (heddle-fuzz::chance 3) :i) (and (heddle-fuzz::chance 5) :m)
                                                     (and (heddle-fuzz::chance 6) :s) (and (heddle-fuzz::chance 8) :x)))
                       for flag-string = (format nil "~{~(~a~)~}" flags)
                       append (loop repeat inputs
                                    collect (list pattern flag-string
                                                  (coerce (loop repeat (random 14 heddle-fuzz::*rs*)
                                                                collect (heddle-fuzz::pick "abcxAB1 .-éÉσΣςßSS😀
"))
                                                          'string)
                                                  nil))))))

(defun suite-cases ()
  (mapcar (lambda (c) (list (first c) (second c) (third c) nil))
          (read-json-string-array-of-arrays "Tools/suite-cases.json")))

;;; The digits: Arabic-Indic one and three (U+0661, U+0663) where a
;;; replacement's `$N', a back-reference or a quantifier's count is read, each
;;; with the ASCII form it would be mistaken for.

(defparameter +thirteen+ "(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)(k)(l)(m)")

(defun digits-cases ()
  (let* ((one (string (code-char #x661))) (three (string (code-char #x663)))
         (abc13 "abcdefghijklm")
         (a13 (make-string 13 :initial-element #\a))
         (count-inputs (list "a" "aaa" "aaaa" a13 (concatenate 'string "a" three)))
         (cases '()))
    (flet ((add (pattern inputs &optional replacements)
             (dolist (input inputs)
               (push (list pattern "" input nil) cases)
               (dolist (r replacements) (push (list pattern "" input r) cases)))))
      ;; replacements: `$' then a digit, the group named and the next digit
      (add "(b)" (list "abc") (list (concatenate 'string "$" three) "$3"
                                     (concatenate 'string "$1" three) "$13"))
      (add +thirteen+ (list abc13 (concatenate 'string abc13 three))
           (list (concatenate 'string "$1" three) "$13" (concatenate 'string "$" three) "$3"))
      ;; the same strings as patterns: `$' is an anchor there
      (dolist (p (list (concatenate 'string "$" three) "$3" (concatenate 'string "$1" three) "$13"))
        (add p (list "" "3" three "13" (concatenate 'string "1" three))))
      ;; back-references
      (add (concatenate 'string "(a)\\" one) (list "aa" (concatenate 'string "a" one)))
      (add "(a)\\1" (list "aa" (concatenate 'string "a" one)))
      (add (concatenate 'string +thirteen+ "\\1" three)
           (list (concatenate 'string abc13 "a" three) (concatenate 'string abc13 "m") (concatenate 'string abc13 "a3")))
      (add (concatenate 'string +thirteen+ "\\13")
           (list (concatenate 'string abc13 "a" three) (concatenate 'string abc13 "m") (concatenate 'string abc13 "a3")))
      ;; quantifier counts
      (dolist (p (list (concatenate 'string "a{" three "}") "a{3}"
                       (concatenate 'string "a{" three ",}") "a{3,}"
                       (concatenate 'string "a{1," three "}") "a{1,3}"
                       (concatenate 'string "a{1" three "}") "a{13}"))
        (add p count-inputs)))
    (nreverse cases)))

(defun write-corpus (name cases)
  (let ((path (format nil "Tests/HeddleTests/Oracle/~a.json" name)))
    (with-open-file (out path :direction :output :if-exists :supersede :external-format :utf-8)
      (write-char #\[ out)
      (loop for (c . more) on cases
            do (terpri out)
               (write-json (apply #'case-json c) out)
               (when more (write-char #\, out)))
      (format out "~%]~%"))
    (format t "~&~a: ~d cases~%" path (length cases))))

(defun heddle-provenance ()
  "The heddle loaded: its directory and that checkout's git HEAD."
  (let ((dir (asdf:system-source-directory "heddle")))
    (values dir
            (string-trim '(#\Newline)
                         (with-output-to-string (o)
                           (sb-ext:run-program "/usr/bin/env" (list "git" "-C" (namestring dir) "rev-parse" "HEAD")
                                               :output o :error nil))))))

(defun heddle-dirty-p (dir)
  "Whether the heddle checkout at DIR has uncommitted changes."
  (plusp (length (string-trim '(#\Newline #\Space)
                              (with-output-to-string (o)
                                (sb-ext:run-program "/usr/bin/env"
                                                    (list "git" "-C" (namestring dir) "status" "--porcelain"
                                                          "--untracked-files=no")
                                                    :output o :error nil))))))

(defparameter *corpora* '("qt3" "suite" "fuzz" "fuzz40" "digits"))
(defparameter *provenance-path* "Tests/HeddleTests/Oracle/PROVENANCE")

(defun read-provenance ()
  "The PROVENANCE lines there are, as (name . line)."
  (with-open-file (in *provenance-path* :if-does-not-exist nil :external-format :utf-8)
    (when in
      (loop for line = (read-line in nil)
            while line
            for tab = (position #\Tab line)
            when (and tab (not (char= (char line 0) #\#)))
              collect (cons (subseq line 0 tab) line)))))

(defun write-provenance (written head)
  "Rewrite PROVENANCE: the corpora in WRITTEN recorded now with HEAD, the
   others' lines as they were, in *CORPORA*'s order."
  (let* ((old (read-provenance))
         (date (multiple-value-bind (s m h day month year) (get-decoded-time)
                 (declare (ignore s m h))
                 (format nil "~4,'0d-~2,'0d-~2,'0d" year month day))))
    (with-open-file (out *provenance-path* :direction :output :if-exists :supersede
                                           :external-format :utf-8)
      (format out "# corpus~cheddle HEAD~crecorded — written by Tools/oracle.lisp; the tests do not read it~%"
              #\Tab #\Tab)
      (dolist (name *corpora*)
        (cond ((member name written :test #'string=)
               (format out "~a~c~a~c~a~%" name #\Tab head #\Tab date))
              ((assoc name old :test #'string=)
               (format out "~a~%" (cdr (assoc name old :test #'string=)))))))
    (format t "~&~a: ~{~a~^, ~} with ~a~%" *provenance-path* written head)))

(defun wanted-p (name)
  (let ((only (sb-ext:posix-getenv "ORACLE_CORPORA")))
    (or (null only) (string= only "")
        (loop for start = 0 then (1+ comma)
              for comma = (position #\, only :start start)
              thereis (string= name (string-trim " " (subseq only start comma)))
              while comma))))

(multiple-value-bind (dir head) (heddle-provenance)
  (format t "~&heddle: ~a~%heddle HEAD: ~a~%" dir head)
  (when (heddle-dirty-p dir)
    (setf head (concatenate 'string head "-dirty"))
    (format t "~&heddle has uncommitted changes: recorded as ~a~%" head))
  (let ((heddle:*backtrack-step-limit* 1000000)
        (written '()))
    (flet ((corpus (name thunk)
             (when (wanted-p name)
               (write-corpus name (funcall thunk))
               (push name written))))
      (corpus "qt3" #'qt3-cases)
      (corpus "suite" #'suite-cases)
      (corpus "fuzz" (lambda () (fuzz-cases '(1 2 3 4 5) 400 4)))
      (corpus "fuzz40" (lambda () (fuzz-40-cases '(1 2 3 4 5) 400 4)))
      (corpus "digits" #'digits-cases))
    (when written (write-provenance (reverse written) head))))
