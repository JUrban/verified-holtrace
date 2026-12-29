/* Comparison experiment only. Each run of implicit records must feed
   an explicit fixed-arity consumer and its claim. Tombstones reject
   all references to an internal proof after the block is reclaimed. */
static struct {
    int active;
    num first, strings, types, args, terms, frees, hyps;
} scratch;

static void start_block(void) {
    if (scratch.active) return;
    scratch.active=1;
    scratch.first=numthms;
    scratch.strings=vector_uint8_len(&str_collection);
    scratch.types=vector_type_data_len(&type_data_state);
    scratch.args=vector_type_ptr_len(&type_subtype_state);
    scratch.terms=vector_term_data_len(&term_data_state);
    scratch.frees=vector_term_ptr_len(&termfrees_state);
    scratch.hyps=vector_term_ptr_len(&thmdata);
}

static void finish_block(void) {
    if (!scratch.active) return;
    // tag_t has copied the explicit claim from the wire slots.
    // The active range ends immediately before that new theorem.
    for (num i=scratch.first;i<numthms;++i)
        vector_term_ptr_write(&thm2conclusion,i,pos2term(-1));
    num start=vector_num_read(&thm2datapos,numthms);
    num next=scratch.hyps;
    for (num i=start;i<vector_term_ptr_len(&thmdata);++i)
        vector_term_ptr_write(&thmdata,next++,vector_term_ptr_read(&thmdata,i));
    vector_num_write(&thm2datapos,numthms,scratch.hyps);
    vector_term_ptr_trunc(&thmdata,next);
    vector_uint8_trunc(&str_collection,scratch.strings);
    vector_type_data_trunc(&type_data_state,scratch.types);
    vector_type_ptr_trunc(&type_subtype_state,scratch.args);
    vector_term_data_trunc(&term_data_state,scratch.terms);
    vector_term_ptr_trunc(&termfrees_state,scratch.frees);
    scratch.active=0;
}
