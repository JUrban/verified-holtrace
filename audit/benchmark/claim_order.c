/* Included in an instrumented local copy of the pinned verifier.
   Compare each t independently using its producer-supplied parent claims. */
struct diagnostic {
    num tested, order, collapsed, representative, first, renamed;
};
static struct diagnostic counts[256];
static vector_term_ptr model;
static int model_set;

static int contains_alpha(vector_term_ptr *v,num start,term_ptr t) {
    for (num i = start; i < vector_term_ptr_len(v); ++i)
        if (term_alphaequivalent(t,vector_term_ptr_read(v,i))) return 1;
    return 0;
}

/* Model/syntax.ml TERM_UNION processes the left list from the tail.
   It keeps the rightmost representative of each alpha class in the
   left list unless the class occurs anywhere in the right list. */
static void diagnostic_union(vector_term_ptr *a,vector_term_ptr *b) {
    know(!model_set);
    model_set = 1;
    for (num i = 0; i < vector_term_ptr_len(a); ++i) {
        term_ptr h = vector_term_ptr_read(a,i);
        if (!contains_alpha(a,i+1,h) && !contains_alpha(b,0,h))
            vector_term_ptr_append(&model,h);
    }
    for (num i = 0; i < vector_term_ptr_len(b); ++i)
        vector_term_ptr_append(&model,vector_term_ptr_read(b,i));
}

/* HInst and HType use MAP directly. Save the list before C sorts
   and removes duplicates. C still chooses all fresh names. */
static void diagnostic_map(vector_term_ptr *a) {
    know(!model_set);
    model_set = 1;
    for (num i = 0; i < vector_term_ptr_len(a); ++i)
        vector_term_ptr_append(&model,vector_term_ptr_read(a,i));
}

static void diagnostic_claim(unsigned tag,vector_term_ptr *accepted) {
    struct diagnostic *d = &counts[tag];
    ++d->tested;
    d->renamed += diagnostic_rename;
    diagnostic_rename = 0;
    know(model_set == !!strchr("EPVZST",tag));
    if (!model_set) return;
    num m = vector_term_ptr_len(&model), n = vector_term_ptr_len(accepted);
    int exact = m == n, same_terms = 1;
    for (num i = 0; i < m; ++i) {
        term_ptr t = vector_term_ptr_read(&model,i);
        know(contains_alpha(accepted,0,t));
        if (exact && !term_is(t,vector_term_ptr_read(accepted,i))) exact = 0;
    }
    for (num i = 0; i < n; ++i) {
        term_ptr t = vector_term_ptr_read(accepted,i);
        know(contains_alpha(&model,0,t));
        int found = 0;
        for (num j = 0; j < m; ++j)
            if (term_is(t,vector_term_ptr_read(&model,j))) { found = 1; break; }
        if (!found) same_terms = 0;
    }
    if (!exact) {
        if (!d->first) d->first = curline;
        if (m != n) { know(m > n); ++d->collapsed; }
        else if (same_terms) ++d->order;
        else ++d->representative;
    }
    vector_term_ptr_empty(&model);
    model_set = 0;
}

static void diagnostic_report(void) {
    for (int tag = 0; tag < 256; ++tag) {
        struct diagnostic *d = &counts[tag];
        if (d->tested) printf("%c %lld %lld %lld %lld %lld %lld\n",tag,d->tested,
            d->order,d->collapsed,d->representative,d->first,d->renamed);
    }
}
