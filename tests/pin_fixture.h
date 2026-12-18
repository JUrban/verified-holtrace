/* Only the test adapter can select shorter contexts. */
static const uint16_t truth[]={512,99,340,516};
static const uint16_t omitted[]={514,514,513,516,512,99,340,516,512,99,340,516};
expected.remaining=1;
switch (argv[1][0]) {
case 't':
    expected.goal=truth;
    expected.count=sizeof(truth)/sizeof(*truth);
    break;
case 'o':
    expected.goal=omitted;
    expected.count=sizeof(omitted)/sizeof(*omitted);
    break;
case 'c':
    expected.remaining=2;
    expected.goal=ht_pins[1].claim;
    expected.count=ht_pins[1].claim_words;
    break;
default:
    return 111;
}
