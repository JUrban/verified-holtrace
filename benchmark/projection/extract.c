/* Included in a temporary build of the pinned verifier. Emit only explicit
   term declarations, claim operands and the claimed sequents. The trace
   loader is outside the measured region. Never linked to the checker. */
static void emit_word(num x) {
    know(x >= 0 && x <= UINT32_MAX);
    uint32_t v = (uint32_t)x;
    if (fwrite(&v, sizeof(v), 1, stdout) != 1) exit(111);
}

static void emit_claim(char tag, num start, num stop, term_ptr p) {
    num a = 0, b = 0;
    switch(tag) {
        case 'V': a = tag_V_th; b = tag_V_TH; break;
        case 'E': a = tag_E_th; b = tag_E_TH; break;
        case 'Z': a = tag_Z_th; b = tag_Z_TH; break;
        case 'P': a = tag_P_th; b = tag_P_TH; break;
        case 'F': a = tag_F_th; b = tag_F_var.pos; break;
        case 'U': a = tag_U_term.pos; break;
    }
    emit_word(tag); emit_word(a); emit_word(b); emit_word(p.pos);
    emit_word(stop-start);
    for (num i = start; i < stop; i++)
        emit_word(vector_term_ptr_read(&thmdata, i).pos);
}

static void emit_terms(void) {
    know(numterms < (1LL<<30) && numtypes < (1LL<<30));
    know(vector_term_data_len(&term_data_state) == numterms);
    know(vector_type_data_len(&type_data_state) == numtypes);
    emit_word(0); emit_word(numterms); emit_word(numthms);
    size_t mask = 1;
    while (mask <= (size_t)(numterms + numtypes)) mask *= 2;
    uint32_t *ht = calloc(mask,sizeof(*ht));
    uint32_t *types = calloc(numtypes+1,sizeof(*types));
    if (!ht || !types) exit(111);
    --mask;
    for (num i = 0; i < numtypes; ++i) {
        size_t k = type2hash(pos2type(i)) & mask;
        while (ht[k] && !type_is(pos2type(ht[k]-1),pos2type(i))) k = (k+1)&mask;
        if (!ht[k]) ht[k] = i+1;
        types[i] = ht[k]-1;
    }
    memset(ht,0,(mask+1)*sizeof(*ht));
    for (num i = 0; i < numterms; ++i) {
        term_data t = term2data(pos2term(i));
        if (t.tag == 'c' || t.tag == 'd') {
            size_t k = t.hash & mask;
            while (ht[k] && !term_is(pos2term(ht[k]-1),pos2term(i))) k = (k+1)&mask;
            if (!ht[k]) ht[k] = i+1;
            emit_word((t.tag == 'c' ? 0 : 1LL<<30) + ht[k]-1);
            emit_word(types[t.type.pos]);
        } else {
            know(t.tag == 'e' || t.tag == 'f');
            emit_word((t.tag == 'e' ? 2LL<<30 : 3LL<<30) + t.split.terms.v.pos);
            emit_word(t.split.terms.x.pos);
        }
    }
    if (fflush(stdout) != 0) exit(111);
    free(ht); free(types);
}
