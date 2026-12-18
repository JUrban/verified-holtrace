/* Included only by extract.py --inst. Preserve the first-match order,
   including repeated substitution sources before upstream deduplication. */
static vector_num saved_operands;

static void save_operands(char tag) {
    if (tag != 'S' && tag != 'T') return;
    num n = vector_num_len(&inst_pairs);
    know(n % 2 == 0);
    vector_num_append(&saved_operands,tag);
    vector_num_append(&saved_operands,tag == 'S' ? tag_S_th : tag_T_th);
    vector_num_append(&saved_operands,n/2);
    for (num i = 0; i < n; ++i)
        vector_num_append(&saved_operands,vector_num_read(&inst_pairs,i));
    vector_num_empty(&inst_pairs);
}

/* Exact string identities, independent of the instantiated type. */
static void emit_operands(uint32_t *types, uint32_t *ht, size_t mask) {
    emit_word(numtypes);
    memset(ht,0,(mask+1)*sizeof(*ht));
    for (num i = 0; i < numtypes; ++i) {
        type_data t = type2data(pos2type(i));
        size_t k = str_hash(t.name) & mask;
        while (ht[k] && !str_eq(type2data(pos2type(ht[k]-1)).name,t.name)) k = (k+1)&mask;
        if (!ht[k]) ht[k] = i+1;
        emit_word(types[i]); emit_word(ht[k]); emit_word(t.subtypes+1);
        for (num j = 0; j < t.subtypes; ++j)
            emit_word(types[pos2subtype(t.subtypepos+j).pos]);
    }
    memset(ht,0,(mask+1)*sizeof(*ht));
    for (num i = 0; i < numterms; ++i) {
        term_data t = term2data(pos2term(i));
        if (t.tag != 'c' && t.tag != 'd') { emit_word(0); continue; }
        size_t k = str_hash(t.split.name) & mask;
        while (ht[k] && !str_eq(term2data(pos2term(ht[k]-1)).split.name,t.split.name)) k = (k+1)&mask;
        if (!ht[k]) ht[k] = i+1;
        emit_word(ht[k]);
    }
    for (num i = 0; i < vector_num_len(&saved_operands); ++i)
        emit_word(vector_num_read(&saved_operands,i));
}
