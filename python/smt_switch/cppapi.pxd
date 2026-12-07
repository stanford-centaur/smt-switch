from libc.stdint cimport int32_t, int64_t, uint32_t, uint64_t
from libcpp.memory cimport shared_ptr
from libcpp.string cimport string
from libcpp.unordered_map cimport unordered_map
from libcpp.unordered_set cimport unordered_set
from libcpp.vector cimport vector

from .cppenums cimport c_OpKind, c_SortKind

ctypedef shared_ptr[AbsSort] c_Sort
ctypedef shared_ptr[AbsTerm] c_Term
ctypedef shared_ptr[AbsTermBuilder] c_TermBuilder
ctypedef shared_ptr[AbsSmtSolver] c_SmtSolver
ctypedef shared_ptr[AbsSmtInterpolator] c_SmtInterpolator
ctypedef vector[c_Sort] c_SortVec
ctypedef vector[c_Term] c_TermVec
ctypedef unordered_set[c_Term] c_UnorderedTermSet
ctypedef unordered_map[c_Term, c_Term] c_UnorderedTermMap


cdef extern from "<iostream>" namespace "std":
    cdef cppclass ostream:
        pass
    ostream cout


cdef extern from "smt-switch/sort.h" namespace "smt":
    cdef cppclass AbsSort:
        AbsSort() except +
        string to_string() except +
        size_t hash() except +
        uint64_t get_width() except +
        c_Sort get_indexsort() except +
        c_Sort get_elemsort() except +
        c_SortVec get_domain_sorts() except +
        c_Sort get_codomain_sort() except +
        bint compare(const c_Sort sort) except +
        c_SortKind get_kind() except +


cdef extern from "smt-switch/ops.h" namespace "smt":
    cdef cppclass c_OpIndices "smt::Op::Indices":
        size_t size() except +
        uint64_t operator[](size_t i) except +

    cdef cppclass c_Op "smt::Op":
        c_Op() except +
        c_Op(c_OpKind o) except +
        c_Op(c_OpKind o, uint64_t idx0) except +
        c_Op(c_OpKind o, uint64_t idx0, uint64_t idx1) except +
        string to_string() except +
        bint is_null() except +
        c_OpKind kind() except +
        c_OpIndices indices

    bint operator==(c_Op op1, c_Op op2) except +
    bint operator!=(c_Op op1, c_Op op2) except +
    ostream& operator<<(ostream & output, const c_Op o) except +


cdef extern from "smt-switch/term.h" namespace "smt":
    cdef cppclass c_TermIter "smt::TermIter":
        c_TermIter() except +
        c_TermIter& operator++() except +
        c_Term operator*() except +
        bint operator==(const c_TermIter& other) except +
        bint operator!=(const c_TermIter& other) except +

    cdef cppclass AbsTerm:
        AbsTerm() except +
        size_t hash() except +
        bint compare(const c_Term& absterm) except +
        c_Op get_op() except +
        c_Sort get_sort() except +
        string to_string() except +
        string get_symbol_name() except +
        bint is_symbolic_const() except +
        bint is_value() except +
        uint64_t to_int() except +
        int64_t to_signed_int() except +
        c_TermIter begin() except +
        c_TermIter end() except +
        void op_partition(c_OpKind kind, c_TermVec & out) except +
        void conjunctive_partition(c_TermVec & out, bint include_bvand) except +
        void get_free_symbolic_consts(c_UnorderedTermSet & out) except +
        void get_free_symbols(c_UnorderedTermSet & out) except +

    bint operator==(const c_Term& t1, const c_Term& t2) except +
    bint operator!=(const c_Term& t1, const c_Term& t2) except +
    ostream& operator<<(ostream& output, const c_Term t) except +


cdef extern from "smt-switch/result.h" namespace "smt":
    cdef cppclass c_Result "smt::Result":
        bint is_sat() except +
        bint is_unsat() except +
        bint is_unknown() except +
        bint is_null() except +
        string get_explanation() except+
        string to_string() except+


cdef extern from "smt-switch/term_builder.h" namespace "smt":
    cdef cppclass AbsTermBuilder:
        c_Sort make_sort(const string & name, uint64_t arity) except +
        c_Sort make_sort(const c_SortKind sk) except +
        c_Sort make_sort(const c_SortKind sk, uint64_t size) except +
        c_Sort make_sort(const c_SortKind sk, const c_Sort & sort1) except +
        c_Sort make_sort(
            const c_SortKind sk, const c_Sort & sort1, const c_Sort & sort2
        ) except +
        c_Sort make_sort(
            const c_SortKind sk, const c_Sort & sort1, const c_Sort & sort2,
            const c_Sort & sort3
        ) except +
        c_Sort make_sort(const c_SortKind sk, const c_SortVec & sorts) except +
        c_Term make_term(bint b) except +
        c_Term make_term(const string & val, const c_Sort & sort) except +
        c_Term make_term(
            const string & val, const c_Sort & sort, uint64_t base
        ) except +
        c_Term make_term(const c_Term & val, const c_Sort & sort) except +
        c_Term make_symbol(const string & name, const c_Sort & sort) except +
        c_Term make_param(const string & name, const c_Sort & sort) except +
        c_Term make_term(const c_Op op, const c_TermVec & terms) except +
        c_Term substitute(
            const c_Term & term, const c_UnorderedTermMap & substitution_map
        ) except +


cdef extern from "smt-switch/solver.h" namespace "smt":
    cdef cppclass AbsSmtSolver(AbsTermBuilder):
        void set_opt(const string & option, const string & value) except +
        void set_logic(const string & logic) except +
        void assert_formula(const c_Term & t) except +
        c_Result check_sat() except +
        c_Result check_sat_assuming(const c_TermVec & assumptions) except +
        void push(uint64_t num) except +
        void pop(uint64_t num) except +
        uint64_t get_context_level() except +
        void pop_all() except +
        c_Term get_value(c_Term& t) except +
        void get_unsat_assumptions(c_UnorderedTermSet& out) except +
        void reset() except +
        void reset_assertions() except +
        void dump_smt2(string filename) except +


cdef extern from "smt-switch/interpolator.h" namespace "smt":
    cdef cppclass AbsSmtInterpolator(AbsTermBuilder):
        void set_opt(const string & option, const string & value) except +
        void set_logic(const string & logic) except +
        void reset() except +
        void reset_assertions() except +
        c_Result get_interpolant(
            const c_Term & A, const c_Term & B, c_Term & out_I
        ) except +


cdef extern from "smt-switch/sorting_network.h" namespace "smt":
    cdef cppclass c_SortingNetwork "smt::SortingNetwork":
        c_SortingNetwork(const c_SmtSolver & solver) except +
        c_TermVec sorting_network(const c_TermVec & unsorted) except +
