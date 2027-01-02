//! Python value semantics of `cochain::pyval` against reference outputs of
//! CPython 3.13 (repr, str, float(), int(), Fraction(str), ==, <, bool).
//!
//! Copied from omega_codex code/rust/checks/normal_forms/tests/cochain_pyval.rs.
//! AuthorityEffect: None.

use omega_solvers::cert_normal_forms::bqnf_cochain::pyval::{
    float_repr, fraction_str, parse_fraction, parse_py_float, parse_py_int, py_compare, py_eq, py_float, py_index,
    py_int, py_iter, py_key, py_len, py_repr, py_str, str_list_repr, str_repr, truthy, CmpOp, PyErrorKind,
};
use serde_json::{json, Value};

const FLOAT_REPR: &[(u64, &str)] = &[
    (0x7e4328bc0f7dfb8a, "1.6038407446502166e+300"),
    (0xf4a61a7f8fa82e91, "-8.102659436467237e+253"),
    (0xe8155a62cd769fcc, "-2.4355528592803933e+193"),
    (0x45d2b7228043cc2b, "2.3168506113210697e+28"),
    (0x443171d2bea2b9de, "3.217964767305698e+20"),
    (0x236f92074a6d4f55, "5.302154885014058e-138"),
    (0x67237fd0af729e40, "6.787437295840557e+188"),
    (0x52727028c64f128f, "1.4671530546792384e+89"),
    (0xfb37e1b64ebdb572, "-3.551247392284598e+285"),
    (0xb5a94ced5f1df459, "-3.3811137767935305e-50"),
    (0x6ba8cc072fb09bf4, "4.0761096634054503e+210"),
    (0x8f2413662bd4f733, "-9.865651795313487e-236"),
    (0x31a6608157284246, "1.6211095318775627e-69"),
    (0xa2b0a8e19d19e19d, "-1.3661834816871542e-141"),
    (0x3a1283bb58420ce8, "5.842170516326376e-29"),
    (0x102ff344a272de17, "1.028982083648559e-230"),
    (0xe474e7fb9928f45a, "-8.273175350200972e+175"),
    (0x28231ce725351b21, "2.425371680663171e-115"),
    (0x14bee0597067a51c, "9.39180745440124e-209"),
    (0xf5bf313e8dd46b3b, "-1.4987339088033281e+259"),
    (0xf5c8ddb134479fae, "-2.3895270674170874e+259"),
    (0x5ccef742487be4e5, "1.1523677518992431e+139"),
    (0xa0904c6c61055890, "-7.77983876488721e-152"),
    (0x37188e64f817829f, "2.7528483855272746e-43"),
    (0xcd567cbb77e15842, "-3.700284856093806e+64"),
    (0xcc6b80e1cb36c2e9, "-1.3811353957842245e+60"),
    (0x11ba06b178565b44, "2.8125035482855784e-223"),
    (0xc6be3bb344704843, "-6.132022302518435e+32"),
    (0x4c8ba38aa5fc7216, "5.551736803290799e+60"),
    (0x9abf96e1502e792d, "-7.6127863559865675e-180"),
    (0x3b656fd000e12138, "1.4185662863830989e-22"),
    (0x2999e33bc40d2027, "2.7557122972777397e-108"),
    (0x4914e74d3b5c812a, "1.165410306669662e+44"),
    (0xc1ad3416f0300bb1, "-244976504.0938392"),
    (0xbb8ed63b5fab5e6c, "-8.16244450286639e-22"),
    (0x60a8b026d13aae4b, "4.2369689572143726e+157"),
    (0x70f0063290d6597e, "1.0189977395099802e+236"),
    (0x038f6ab641d0be75, "1.574116093979349e-291"),
    (0x1407edc9adae06e0, "3.5539805711816595e-212"),
    (0x6157cad054c7d6af, "8.36244085578739e+160"),
    (0x179cb0fbe9e40f12, "6.141206620033078e-195"),
    (0x3292352f55721579, "4.322323922868162e-65"),
    (0xa6d4044000894e94, "-1.2111895233984632e-121"),
    (0xc2aaee45d9a9bd53, "-14805338215646.662"),
    (0xfe187c584478f5e6, "-2.5621739961423633e+299"),
    (0xa91f55d06985d4bd, "-1.302969449044364e-110"),
    (0x8ed2a4c0d678a988, "-2.863073150555003e-237"),
    (0xeb842f4192dfc637, "-8.294821036768715e+209"),
    (0xc02180a47e15a1fa, "-8.751254978314126"),
    (0x263042955b120041, "9.60826092991687e-125"),
    (0x6a79a0e85986cbbc, "8.035280205778433e+204"),
    (0x116728bcf797955b, "7.820878737239236e-225"),
    (0xa9a57c1aa21be74e, "-4.574066816704145e-108"),
    (0x395a26381674dc05, "2.01446828200628e-32"),
    (0x70f83ab56e01a930, "1.5407707989216332e+236"),
    (0x10c5d197d9910ebf, "7.195527306578343e-228"),
    (0x0ebafd807562d9e2, "1.0362157821824262e-237"),
    (0x97d225418c68ec09, "-6.214303977144586e-194"),
    (0x9f8a7d65c02e75e4, "-9.646982749561676e-157"),
    (0xc285afd719c25663, "-2980621531210.7983"),
    (0xea6b553e930acdb6, "-4.2848354955658504e+204"),
    (0x84cdedcaef48f44d, "-1.5724055078648652e-285"),
    (0x98603866453da5d8, "-2.844146259948369e-191"),
    (0x703ec2e85f3bd047, "4.7757565173198417e+232"),
    (0x6dc27db6ae9156ca, "5.221903627458458e+220"),
    (0x5ee8bf133c93f8d1, "1.5821209315285146e+149"),
    (0x6732bda8e37eed0c, "1.3046883095524895e+189"),
    (0x02e8cd66744c206b, "1.2135760316885916e-294"),
    (0x162262f0cf25491e, "4.69149951893592e-202"),
    (0x808a6b4556b13d95, "-4.702742867311037e-306"),
    (0x3ca8a75335d53f80, "1.7106880799553526e-16"),
    (0x4e98fa4c2de42acf, "4.3097480400626215e+70"),
    (0x52738a8c983ab8b2, "1.5549274733543665e+89"),
    (0x9fc4be0732f44699, "-1.208618134171542e-155"),
    (0x37d4df119e6ad134, "9.583659695564834e-40"),
    (0x4903af9a013b1373, "5.487640174132671e+43"),
    (0xe018088cf35ef986, "-8.055880524461827e+154"),
    (0x87b255eadfe0d7dd, "-1.3557493493061427e-271"),
    (0x105abea51ca51628, "6.890665439635305e-230"),
    (0x17f29b6cabb23e57, "2.548954673136522e-193"),
    (0x11457151af4c9f9a, "1.8103050672735652e-225"),
    (0x0d5889de67aef561, "2.2461172530782252e-244"),
    (0x9587ecc19a58c25c, "-5.9615859067645765e-205"),
    (0xebd52ea190f94f7b, "-2.785525061193492e+211"),
    (0xef336e23e83f7eee, "-4.602934569887567e+227"),
    (0xb8fed67fd30ee325, "-3.711975738584684e-34"),
    (0xb11b0e45a43dc9d0, "-3.828252977484907e-72"),
    (0xbb2d33a7b3722adf, "-1.2077572167701416e-23"),
    (0xd5f62d5f4d88ab82, "-1.2715864706400168e+106"),
    (0x5cea7e06d02d2529, "3.9435516578179313e+139"),
    (0x96db317bc1a36084, "-1.4210347505705768e-198"),
    (0x8c178f426ad4f483, "-2.05660866638079e-250"),
    (0xa389dabb98627956, "-1.7368682382376577e-137"),
    (0xd05c3885c1f67f6d, "-1.3070977390030973e+79"),
    (0xe2fa22b0df63fa78, "-6.164652364602642e+168"),
    (0xd3bc6e0d3d141067, "-2.3721045083962428e+95"),
    (0x3753f4c6c8047c6a, "3.579460324675195e-42"),
    (0x2c32c5d83b9bf5f1, "8.788831760549637e-96"),
    (0x2bba763a82194bac, "4.839286134767966e-98"),
    (0x7f1ec2be7d80228b, "2.1094640213007804e+304"),
    (0x7b98db81f6f788be, "2.3656608773642298e+287"),
    (0xe6b5e6ed2c56ccb5, "-5.956103329345262e+186"),
    (0x3466cf4ab3904820, "2.907040167869464e-56"),
    (0x05f280b8962c0eef, "5.096615662608208e-280"),
    (0x6b1f9687dda9b252, "1.0141432426239709e+208"),
    (0xd7df3d773f6c87b9, "-1.9233166348942078e+115"),
    (0x13f6c3e6df7d23d4, "1.6905784685973043e-212"),
    (0x56880ab01f90f993, "7.057884183898141e+108"),
    (0x82fd206d56424d26, "-2.8503294501186982e-294"),
    (0xd70f17ae3472eafd, "-2.3367060713609961e+111"),
    (0xf09c2842136f52c8, "-2.7977377820692798e+234"),
    (0x5a6be0472a724677, "3.7739833289452824e+127"),
    (0xbc2ba66975b5ed3a, "-7.494560172372146e-19"),
    (0x10038df033d3fa81, "1.574413733529253e-231"),
    (0x5617adda560588fc, "5.43080124193151e+106"),
    (0x545155bc6001999b, "1.4810853473361794e+98"),
    (0x5bb918040e1a668e, "7.124669613866121e+133"),
    (0x1c5621fa6391fa45, "3.57945917692133e-172"),
    (0x7157b84c0961ba70, "9.653607406088172e+237"),
    (0xa539986edc42d6ff, "-2.3078336422161835e-129"),
    (0x6f0827ceae3acd22, "7.15290962459148e+226"),
    (0x6ed5575c404b6e49, "7.899446224364736e+225"),
    (0xd11d62158cdd1b24, "-5.574386193264124e+82"),
    (0x5d55203de6b022a3, "4.025261641233651e+141"),
    (0x470add45726b74f6, "1.7435954124840567e+34"),
    (0x764b5af97e7f1a8d, "6.729593543595563e+261"),
    (0x866da9c091fc1f18, "-1.0458525705633496e-277"),
    (0x227b02f5ed1de087, "1.3844325819947661e-142"),
    (0x809d06223a9df20a, "-1.0332872672806193e-305"),
    (0x2e9ca02278100311, "3.6837885845689735e-84"),
    (0x96d11b55d8a27a4c, "-8.939456319169268e-199"),
    (0x7bca224a64deb4ab, "1.9897150494576625e+288"),
    (0x1a42fbee19b5185e, "3.574231580271583e-182"),
    (0x63ca7d436a096bd5, "5.1184466051377484e+172"),
    (0xf34d6de3468720c0, "-2.5720869146736904e+247"),
    (0x3e15788e7627830f, "1.2497722515018279e-09"),
    (0x28342eb21218fbf2, "5.122176912149367e-115"),
    (0xf978eca706a2d8d9, "-1.3807058091113507e+277"),
    (0xd4d518738de84674, "-4.614117657809772e+100"),
    (0x3dad9ab495b36fb3, "1.3462485187529454e-11"),
    (0xe979e891738af0c6, "-1.2394782070672184e+200"),
    (0x1f580f891f840e1d, "1.0952929384180792e-157"),
    (0xdd36e861d77f5f68, "-1.0911897786928424e+141"),
    (0xb91c015770a7de97, "-1.3484032809786413e-33"),
    (0x63638d156e398ada, "5.902811833281722e+170"),
    (0x812456fa6c490fa1, "-3.707491554424598e-303"),
    (0xbc23ebb323b51f9c, "-5.399517151096327e-19"),
    (0xdf7494ecceb873bb, "-6.737206915873072e+151"),
    (0x377dcb42af149e2e, "2.1376136806516788e-41"),
    (0xa0b3f71eb1462165, "-3.81204736761742e-151"),
    (0xd6db485257157b10, "-2.5629651228703335e+110"),
    (0x635afd054e8b131f, "4.07412259785866e+170"),
    (0x976c807719613ec2, "-7.62579951670437e-196"),
    (0x57f8ba5aca8bc769, "6.089567218434847e+115"),
    (0x5f05cbf32603a5c4, "5.574144062478164e+149"),
    (0x87ad1de2205be0c3, "-1.0764566578247174e-271"),
    (0xbd9264c6f18dc096, "-4.182234224108025e-12"),
    (0xcf3063585f2ac5ad, "-2.8955208422356283e+73"),
    (0x122a833b53ae13b8, "3.667295524695929e-221"),
    (0x789534f422e140a7, "7.170216317252244e+272"),
    (0x48069d5e0d45b7aa, "9.619236515873112e+38"),
    (0xde088a9940b82031, "-9.576510355693392e+144"),
    (0x693e90e0f84278ec, "9.139339471612993e+198"),
    (0x1c24fa46066fd6cb, "4.2408112536830556e-173"),
    (0x4bf6678adcc5f7fe, "8.78969320031236e+57"),
    (0x6f9986ecbb111af5, "3.870235013670795e+229"),
    (0x9a7bd9efc261c960, "-4.1949647832875613e-181"),
    (0xc9a9cca55a5e872f, "-7.364426278466867e+46"),
    (0xdfcbb4ce61709592, "-2.9021906393280267e+153"),
    (0xed1e3bb5585f39f9, "-4.1689003945545197e+217"),
    (0x94852a9e67d43914, "-8.04788316253644e-210"),
    (0x8aa116d4a8aa75d3, "-1.7783408372399603e-257"),
    (0xb68996d565a0e466, "-5.60282778227092e-46"),
    (0x1ba824cddd5c413d, "1.906591068792694e-175"),
    (0x5811ea48b97d3c08, "1.764734313984405e+116"),
    (0x1c8e0f6b03db06b7, "3.8892398496845176e-171"),
    (0xc8e026dc89bf787a, "-1.1256163601907098e+43"),
    (0x720b324081d634c1, "2.266816244905485e+241"),
    (0x1a02b4820e8f863c, "2.201065184969848e-183"),
    (0x1e389983ab25dddb, "4.271806359128716e-163"),
    (0x8ffa5ff1fa9625ce, "-1.0617745046371284e-231"),
    (0x3577ce2ba9735885, "3.976631834711359e-51"),
    (0x52ce9406fb010bb0, "7.786119710772599e+90"),
    (0xa95c2c42a8d2df3f, "-1.8743600518864984e-109"),
    (0x14e17c0ce4e40062, "4.254690802072513e-208"),
    (0xff1b115ba0b63089, "-1.8562166636606375e+304"),
    (0x0110b9dc853f0064, "1.524393261612654e-303"),
    (0x2d2930b98ee02ee3, "3.864427850791017e-91"),
    (0x8dc56a4bfa315c36, "-2.5090890574274853e-242"),
    (0x1f9acf91224180cd, "1.952774840832892e-156"),
    (0x01fd62664f21d858, "4.3877386953026553e-299"),
    (0xa5698b21b5e630c7, "-1.8425190123610995e-128"),
    (0xb7231e199ae3cd4a, "-4.2863092761448985e-43"),
    (0x8e22df60a85c4d51, "-1.415156552133479e-240"),
    (0xf2c0e2ec6621478c, "-5.765063169202603e+244"),
    (0x21c0fbefa23b88eb, "4.250453761292475e-146"),
    (0xe3e2ccb57992279e, "-1.45303859987252e+173"),
    (0x319a334eceb5da15, "9.490504265137206e-70"),
    (0x70493f2caec84200, "7.839215164139789e+232"),
    (0xaa3d893573591b4f, "-3.219532337536528e-105"),
    (0x42f2cdf8cb987f32, "330813627009011.1"),
    (0x9cfde68a4869ab19, "-4.95178279538014e-169"),
    (0x0a91076b1f68fbb4, "8.860379277265091e-258"),
    (0x1a2e2f60817e0bf3, "1.420773260448627e-182"),
    (0x07b02f535aec2806, "1.196721293046272e-271"),
    (0xeb88efa42e43845d, "-1.0247442916084506e+210"),
    (0xf7b8ef3f3e10e8a8, "-5.145621494360382e+268"),
    (0xc85513d88d93bed7, "-2.8689237779625683e+40"),
    (0x55c9223d0d2fb61a, "1.801381476375446e+105"),
    (0x56fd6b2ba94369e1, "1.1054546711461436e+111"),
    (0x475a935c95bcbcdc, "5.5195427146412e+35"),
    (0x672e62a52751d7fb, "1.0576726942286488e+189"),
    (0x359222e8b406fd6e, "1.2118557929050376e-50"),
    (0xb37f4f5a3d619fa5, "-1.2177651625823391e-60"),
    (0xd50a3c0716cc6c50, "-4.590511386304987e+101"),
    (0x43f9cc402da23b5f, "2.974290097498685e+19"),
    (0xf952ee2a3aab1202, "-2.62164730279687e+276"),
    (0xf39d4d4a3892a9a9, "-8.195065362843295e+248"),
    (0x76f8420b96b72b04, "1.2221682643316987e+265"),
    (0x176050628d450d03, "4.364890870166167e-196"),
    (0xce9e5f7b84be47d6, "-5.240664833909775e+70"),
    (0x3227e3c10a0b4bed, "4.430584487037223e-67"),
    (0x93b2b82fe2ff6cf8, "-8.688341521308617e-214"),
    (0x344d1822a1b4b0e7, "9.269971927722494e-57"),
    (0xdf2bef18926032ea, "-2.857462210523524e+150"),
    (0x86976fab85c48a71, "-6.610455663383131e-277"),
    (0x44d6725d1b66e62c, "4.24006802066975e+23"),
    (0x9d2bab69dc49cb0b, "-3.6658531456315603e-168"),
    (0xa5b96d8cbd81a73e, "-5.869388067069401e-127"),
    (0xdbf2d742583fa935, "-8.558914878232504e+134"),
    (0x248bc18a47628aa0, "1.2219939434696582e-132"),
    (0xdd59c5d9959f3f6f, "-4.910666580967151e+141"),
    (0x959683002478b8d2, "-1.121893555664821e-204"),
    (0x78334aa92e8a2c39, "1.0191670026748365e+271"),
    (0xcbd5bee45ace8e54, "-2.1328092956826492e+57"),
    (0x96b493ed2d363213, "-2.688330246438834e-199"),
    (0xa3e1765d95d4bba6, "-7.507840509481984e-136"),
    (0xf21847fb5681d77d, "-4.0476812775263866e+241"),
    (0x4dbabd1c1de26548, "2.815914855568308e+66"),
    (0xa102b4c1db5a06f7, "-1.142917864769585e-149"),
    (0xf4bc7846917243ba, "-2.0872822626746077e+254"),
    (0x648f655cdb58af01, "2.4848551860093987e+176"),
    (0x41621361ac64c37c, "9476877.387300245"),
    (0x532c25aad944621b, "4.5869386506069604e+92"),
    (0xef7a98fc32cf250e, "-1.0081360469843152e+229"),
    (0xcf7f6a0f6258f6c5, "-8.880681420366712e+74"),
    (0xf05b8da8801f9cf0, "-1.7110831219034775e+233"),
    (0x079344dac381277f, "3.5619045131153656e-272"),
    (0x1bf73c29189e73a2, "5.871448156839832e-174"),
    (0x7ce08bf64be932c9, "3.3024624611236516e+293"),
    (0xc7cf30963a9425a4, "-8.291669024213065e+37"),
    (0xa62e8e315a927b23, "-9.027767344789103e-125"),
    (0x538c2b119d9c8376, "2.9378413192511823e+94"),
    (0xa33791a5dcd0270d, "-4.947912484478628e-139"),
    (0x620ef039a1eed198, "2.2270256300263517e+164"),
    (0x4f482ae705d4c107, "8.540086252601984e+73"),
    (0xa8c6ca5cf6a2e88a, "-2.96145486059341e-112"),
    (0x629f7e4d73b8d791, "1.1606913326273875e+167"),
    (0x9cfb6e96853b54cc, "-4.542967902775362e-169"),
    (0x620a189dbca29d2b, "1.8784697622781026e+164"),
    (0x22cebdab09fc76de, "5.041833443203206e-141"),
    (0x3ce2ecc50ef68855, "2.101083959406077e-15"),
    (0xa0adbd767bd8a340, "-2.8391899954955064e-151"),
    (0xde35a89139b8f38f, "-6.761228472812335e+145"),
    (0xa1a3c5c013f94272, "-1.2370660055207486e-146"),
    (0x27da7e02a688bd59, "1.05055833847247e-116"),
    (0xb6979505b42cf0f4, "-1.032674566744922e-45"),
    (0x6c2aa2769cdae833, "1.1208138675111868e+213"),
    (0x3ba597786cc29f46, "2.286108179619988e-21"),
    (0xb2d1a57c1e5f3a9d, "-6.702513019351172e-64"),
    (0x4c8209ce4599b1e8, "3.623304560496766e+60"),
    (0xbf741255deb5df17, "-0.004900298528234057"),
    (0x777f0f34036f215a, "4.005982546395374e+267"),
    (0x6bfd97bed4de0421, "1.5566191619832903e+212"),
    (0x848bcfe3b9af9a1c, "-9.132452714920056e-287"),
    (0xbd02fb85bb057c3b, "-8.429927563243134e-15"),
    (0x91b8973a62569cae, "-2.657386528275113e-223"),
    (0xd8485d0e11a15de5, "-1.9199412347184398e+117"),
    (0xa9a4c1c3c0a29d90, "-4.419100881557181e-108"),
    (0xbb8dff34f4f7a39f, "-7.940113795973939e-22"),
    (0x44ed04fd50a62542, "1.0963253460118659e+24"),
    (0xe523bf65d881cbe9, "-1.6004525774186867e+179"),
    (0x1bb31ed844fdf044, "3.0198230340360306e-175"),
    (0x8652c8d219d07943, "-3.3114838004027945e-278"),
    (0xa7921a5965340f16, "-4.486735811102123e-118"),
    (0xa257710fe4d8122d, "-3.0036562386973885e-143"),
    (0xe836aae252980638, "-1.0341919528521003e+194"),
    (0x4d05786d25ce6127, "1.1040520777926446e+63"),
    (0x52b152411e93ee2a, "2.205257735760565e+90"),
    (0xf444db4cd10134b1, "-1.1946226681980523e+252"),
    (0x061d1c2484c6936c, "3.207341671400252e-279"),
    (0x315ca11caf4dff4b, "6.481453775096876e-71"),
    (0xb5bc94e0546a967e, "-7.639175285516057e-50"),
    (0x2fb243abae227775, "6.161480656860884e-79"),
    (0xba7ba526efd28be0, "-5.582888609547417e-27"),
    (0xf8c001c27c2e37af, "-4.329648086596496e+273"),
    (0x7946db7b16021c12, "1.5827483177467803e+276"),
    (0xc85aa6c6902d5e79, "-3.6276097545136696e+40"),
    (0x5b5e9fa5b9ac2394, "1.3585470412392438e+132"),
    (0x0a6e3f81a5742e53, "1.967303802428636e-258"),
    (0x105201544a1dd2e6, "4.63896491648264e-230"),
    (0xac2fd07ad223adbd, "-7.447230147591148e-96"),
    (0xc163a3e6d5dece88, "-10297142.683448091"),
    (0x7bbd5d12ad2f4737, "1.1178014586477665e+288"),
    (0x6e5ae205a40e4efa, "3.886985257938103e+223"),
    (0x3100e898169b6941, "1.19623898274021e-72"),
    (0x6b01919298c540bc, "2.820234695957425e+207"),
    (0xe20cd7202a9d265b, "-2.076002864668278e+164"),
    (0xa2593023c205644e, "-3.2274278618146934e-143"),
    (0x4a392fa94882d505, "3.680963864204429e+49"),
    (0x0e63187e15fd6e30, "2.291017706736251e-239"),
    (0x3c437e38f08dafbf, "2.113441402168404e-18"),
    (0x1de7ee0e88aa26e2, "1.2985941211382012e-164"),
    (0x7465d62720247509, "5.0029953096364525e+252"),
    (0xd74837dd7e1c8ae4, "-2.9121294885424856e+112"),
    (0xb652c8ead2070763, "-5.141241746279188e-47"),
    (0xd5df47a70feceab6, "-4.483774444591732e+105"),
    (0x2db84953f06b0d4d, "1.907590231429002e-88"),
    (0x1be1744fefa30ad8, "2.2053426084916282e-174"),
    (0x755c3e8369299147, "2.120437517825219e+257"),
    (0x58316b91b51b43ca, "6.863905158531126e+116"),
    (0xabf6a074c065a1d1, "-6.62070424198841e-97"),
    (0x704568656f30a20c, "6.647198669337085e+232"),
    (0x6adb3b028453f16b, "5.4640261956423714e+206"),
    (0x264b76ec2634061e, "3.2458178358711e-124"),
    (0x1e89e353f50b7695, "1.4385694535144854e-161"),
    (0xd3d4fae2faf84480, "-7.002041161317423e+95"),
    (0xccf8013c1d870bcf, "-6.171882270055249e+62"),
    (0x81792c347a7b45b2, "-1.4682964040532632e-301"),
    (0x859314360f400f99, "-8.211425072496306e-282"),
    (0x9a6e515fed742634, "-2.2832386610132e-181"),
    (0x3364573e000a0473, "3.955657677252347e-61"),
    (0x916cf6c7ac4e5686, "-9.781186744213124e-225"),
    (0x009b63e9421730dd, "9.751262644235162e-306"),
    (0xd2dc58232359bb28, "-1.4434582660239122e+91"),
    (0xe43ca507804e3f57, "-7.084691723295539e+174"),
    (0xa4a92d1b0837cc9a, "-4.433655898282166e-132"),
    (0x87daea9ce558de61, "-7.96089318874683e-271"),
    (0x6a90f8a598cdb75c, "2.1283918007103796e+205"),
    (0x2fa344bfea13607b, "3.250126461106266e-79"),
    (0xdc4cf5e565437bee, "-4.209927161123511e+136"),
    (0x59671bf608455c25, "4.7739030423493156e+122"),
    (0xb265521371d80ed0, "-6.32660278326145e-66"),
    (0x5f92d01a88cb4bdf, "2.463279445929889e+152"),
    (0x2fbb15123a927882, "9.136226126336895e-79"),
    (0xac18e4a2a8992e29, "-2.9135367577665443e-96"),
    (0x607129cba217f584, "3.681947835697467e+156"),
    (0x564646bd6e3e2583, "4.0872581917054305e+107"),
    (0x0793f5d1e62f1656, "3.689687271479709e-272"),
    (0x2c42abbd51d1186d, "1.7482182451302285e-95"),
    (0xf7f17879a7b7df78, "-5.768516105835279e+269"),
    (0x621ddf8a5b6e5167, "4.3007031573921887e+164"),
    (0xb568dca7b920e96a, "-2.0765656404427516e-51"),
    (0x694c0ee728ae1ef1, "1.6779042937642144e+199"),
    (0x5cc14a340da180ac, "6.43427196804765e+138"),
    (0x149ac8d76fbc738b, "2.036794318698645e-209"),
    (0xf0a970379cc0c5be, "-5.0551675396394685e+234"),
    (0x6edb1d56a6f985b5, "1.0036447628643941e+226"),
    (0xc4aae84da8f1cd20, "-6.353338458405585e+22"),
    (0xc3cd8437824b6fef, "-4.2537719135532396e+18"),
    (0x434bf70a654cbf52, "1.5742896784899748e+16"),
    (0x24d798758b88d0b9, "3.324236289820926e-131"),
    (0xb4ea717ec5acf8d4, "-8.627542441287982e-54"),
    (0x18a787a849a46a93, "6.601354273440301e-190"),
    (0x589254c925bc2a26, "4.622629312305464e+118"),
    (0xae5aa048c281c3fd, "-2.1415536839615905e-85"),
    (0x6e3913f6b6b277c8, "9.065033587235024e+222"),
    (0x7f9c6216b59ac777, "4.9828330187570065e+306"),
    (0x63471fcd18d39a3a, "1.7453989953540688e+170"),
    (0xfe967b0149de6381, "-6.022009206723806e+301"),
    (0x3bec34057cf0fdfc, "4.777809404388851e-20"),
    (0x57cf72681f702a9b, "9.680242182844678e+114"),
    (0x1f8c1192f378e38e, "1.0221950425536799e-156"),
    (0xcc3d69fd5630f345, "-1.8463480766856933e+59"),
    (0xd7bd04a079da7f70, "-4.4662903067367153e+114"),
    (0x9a6dd8d9343877ff, "-2.2477822843384833e-181"),
    (0x09cfa6e5b4471a22, "2.0103614365880097e-261"),
    (0x90b2cf6d3ba7f749, "-3.1016879709234336e-228"),
    (0x4af5c44c61183024, "1.3030277074857175e+53"),
    (0xd56958c9bd7dd3a3, "-2.8385212720419686e+103"),
    (0xa7ab60ae446291f6, "-1.3570880166262923e-117"),
    (0x4b1f1effdf52338d, "7.452021002144935e+53"),
    (0x1c4ab431dd7e8418, "2.159369468831855e-172"),
    (0x5c0f7736ac24a187, "2.8588091557266754e+135"),
    (0x3ceab1827d8cdf0a, "2.9635624372257158e-15"),
    (0x9e120daeb4a2ac11, "-7.837589332007772e-164"),
    (0xbc446f919d412f4c, "-2.2156555721554775e-18"),
    (0x266bf672098f85ab, "1.32187547707684e-123"),
    (0x3c35078f6978d55e, "1.1400132163935006e-18"),
    (0x7a3951398b34a4d5, "5.744511387371886e+280"),
    (0x5ff6f2afb96725c0, "1.923014336064354e+154"),
    (0xb9017c5ab303640f, "-4.209543347924713e-34"),
    (0x279e6b8fce5e88f2, "7.539512160287891e-118"),
    (0xd3e8a35eb0cfa1d9, "-1.644587439699815e+96"),
    (0xb7fc00e5ac7e9b74, "-5.143431467953242e-39"),
    (0x32c673ac034b60b3, "4.263860011468408e-64"),
    (0x65700d695ccf4dc6, "4.163102367840624e+180"),
    (0x27770f9c2bab671d, "1.4288920321583318e-118"),
    (0x2b23c5154c910468, "7.061467631017506e-101"),
    (0x42ce3537ce9cdf97, "66427836774847.18"),
    (0x0000000000000000, "0.0"),
    (0x8000000000000000, "-0.0"),
    (0x3ff0000000000000, "1.0"),
    (0x3fb999999999999a, "0.1"),
    (0x4341c37937e08000, "1e+16"),
    (0x430c6bf526340000, "1000000000000000.0"),
    (0x437b69b4ba630f35, "1.2345678901234568e+17"),
    (0x3ee4f8b588e368f1, "1e-05"),
    (0x3f1a36e2eb1c432d, "0.0001"),
    (0x3f1a36e2eb1c432d, "0.0001"),
    (0x0000000000000001, "5e-324"),
    (0x8000000000000001, "-5e-324"),
    (0x7fefffffffffffff, "1.7976931348623157e+308"),
    (0x4004000000000000, "2.5"),
    (0x4059000000000000, "100.0"),
    (0x4480f0cf064dd592, "1e+22"),
    (0x444b1ae4d6e2ef50, "1e+21"),
    (0x3fd3333333333334, "0.30000000000000004"),
    (0x4341c37937e07fff, "9999999999999998.0"),
    (0x3eb4b6231abfd271, "1.2345e-06"),
];
const FRACTION_CASES: &[(&str, &str, &str)] = &[
    ("1/2", "ok", "1/2"),
    (" 3 ", "ok", "3"),
    ("-1/2", "ok", "-1/2"),
    ("+3", "ok", "3"),
    ("1_000", "ok", "1000"),
    ("0.25", "ok", "1/4"),
    ("1e-3", "ok", "1/1000"),
    ("1.5e2", "ok", "150"),
    (".5", "ok", "1/2"),
    ("5.", "ok", "5"),
    ("1/0", "ZeroDivisionError", "Fraction(1, 0)"),
    ("-0/5", "ok", "0"),
    ("abc", "ValueError", "Invalid literal for Fraction: 'abc'"),
    ("1/2e3", "ValueError", "Invalid literal for Fraction: '1/2e3'"),
    ("1.5/2", "ValueError", "Invalid literal for Fraction: '1.5/2'"),
    ("1 / 4", "ok", "1/4"),
    ("1__0", "ValueError", "Invalid literal for Fraction: '1__0'"),
    ("_1", "ValueError", "Invalid literal for Fraction: '_1'"),
    ("1_", "ValueError", "Invalid literal for Fraction: '1_'"),
    ("", "ValueError", "Invalid literal for Fraction: ''"),
    (" - 1", "ValueError", "Invalid literal for Fraction: ' - 1'"),
    ("-.5", "ok", "-1/2"),
    ("2E+3", "ok", "2000"),
    ("7e-2", "ok", "7/100"),
    ("0x10", "ValueError", "Invalid literal for Fraction: '0x10'"),
    ("1/-2", "ValueError", "Invalid literal for Fraction: '1/-2'"),
    ("3/06", "ok", "1/2"),
];
const FLOAT_CASES: &[(&str, &str, &str)] = &[
    ("12", "ok", "12.0"),
    (" 1.5 ", "ok", "1.5"),
    ("1_000.5", "ok", "1000.5"),
    ("inf", "ok", "inf"),
    ("-Infinity", "ok", "-inf"),
    ("nan", "ok", "nan"),
    ("1e500", "ok", "inf"),
    ("1.", "ok", "1.0"),
    ("-.5", "ok", "-0.5"),
    ("abc", "ValueError", "could not convert string to float: 'abc'"),
    ("1__0", "ValueError", "could not convert string to float: '1__0'"),
    ("", "ValueError", "could not convert string to float: ''"),
    ("+1e-3", "ok", "0.001"),
    ("1e", "ValueError", "could not convert string to float: '1e'"),
    ("e5", "ValueError", "could not convert string to float: 'e5'"),
    ("0x1", "ValueError", "could not convert string to float: '0x1'"),
    ("\t7\n", "ok", "7.0"),
    ("1_0e1_0", "ok", "100000000000.0"),
];
const INT_CASES: &[(&str, &str, &str)] = &[
    ("7", "ok", "7"),
    (" -3 ", "ok", "-3"),
    ("1_000", "ok", "1000"),
    ("+5", "ok", "5"),
    ("3.5", "ValueError", "invalid literal for int() with base 10: '3.5'"),
    ("", "ValueError", "invalid literal for int() with base 10: ''"),
    ("abc", "ValueError", "invalid literal for int() with base 10: 'abc'"),
    ("1__0", "ValueError", "invalid literal for int() with base 10: '1__0'"),
    ("00012", "ok", "12"),
    ("- 1", "ValueError", "invalid literal for int() with base 10: '- 1'"),
];
const STR_REPR: &[(&str, &str)] = &[
    ("plain", "'plain'"),
    ("it's", "\"it's\""),
    ("say \"hi\"", "'say \"hi\"'"),
    ("both ' and \"", "'both \\' and \"'"),
    ("tab\there", "'tab\\there'"),
    ("nl\n", "'nl\\n'"),
    ("back\\slash", "'back\\\\slash'"),
    ("\u{1}ctl", "'\\x01ctl'"),
    ("nbsp\u{a0}x", "'nbsp\\xa0x'"),
    ("caf\u{e9}", "'caf\u{e9}'"),
    ("\u{2028}sep", "'\\u2028sep'"),
    ("\u{7f}", "'\\x7f'"),
];
const VALUES: &[&str] = &["null", "true", "false", "0", "1", "1.0", "-0.0", "2.5", "\"1\"", "\"a\"", "\"b\"", "[]", "[1,2]", "[1.0,2]", "[1,3]", "{}", "{\"a\":1}", "{\"a\":1.0}", "1e300", "18446744073709551615"];
const STR_OF: &[&str] = &["None", "True", "False", "0", "1", "1.0", "-0.0", "2.5", "1", "a", "b", "[]", "[1, 2]", "[1.0, 2]", "[1, 3]", "{}", "{'a': 1}", "{'a': 1.0}", "1e+300", "18446744073709551615"];
const TRUTHY: &[bool] = &[false, true, false, false, true, true, false, true, true, true, true, false, true, true, true, false, true, true, true, true];
const EQ_MATRIX: &str = "1000000000000000000001001100000000000000001100100000000000000011001000000000000001001100000000000000010011000000000000000011001000000000000000000001000000000000000000001000000000000000000001000000000000000000001000000000000000000001000000000000000000001100000000000000000011000000000000000000001000000000000000000001000000000000000000001100000000000000000011000000000000000000001000000000000000000001";
const LT_MATRIX: &str = "EEEEEEEEEEEEEEEEEEEEE0000001EEEEEEEEEE11E1001101EEEEEEEEEE11E1001101EEEEEEEEEE11E0000001EEEEEEEEEE11E0000001EEEEEEEEEE11E1001101EEEEEEEEEE11E0000000EEEEEEEEEE11EEEEEEEE011EEEEEEEEEEEEEEEEE001EEEEEEEEEEEEEEEEE000EEEEEEEEEEEEEEEEEEEE0111EEEEEEEEEEEEEEEE0001EEEEEEEEEEEEEEEE0001EEEEEEEEEEEEEEEE0000EEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE0000000EEEEEEEEEE00E0000000EEEEEEEEEE10";
const LT_ERR: &str = "'<' not supported between instances of 'str' and 'int'";

fn outcome<T>(r: Result<T, omega_solvers::cert_normal_forms::bqnf_cochain::PyError>, show: impl Fn(T) -> String) -> (String, String) {
    match r {
        Ok(v) => ("ok".into(), show(v)),
        Err(e) => (e.kind.name().into(), e.message),
    }
}

#[test]
fn float_repr_matches_python_on_lcg_bit_patterns() {
    assert!(FLOAT_REPR.len() > 400);
    for (bits, want) in FLOAT_REPR {
        assert_eq!(float_repr(f64::from_bits(*bits)), *want, "bits {bits:#x}");
    }
    assert_eq!(float_repr(f64::NAN), "nan");
    assert_eq!(float_repr(f64::NEG_INFINITY), "-inf");
}

#[test]
fn fraction_parsing_matches_python() {
    for (text, kind, want) in FRACTION_CASES {
        let got = outcome(parse_fraction(text), |q| fraction_str(&q));
        assert_eq!(got, (kind.to_string(), want.to_string()), "Fraction({text:?})");
    }
}

#[test]
fn float_and_int_parsing_match_python() {
    for (text, kind, want) in FLOAT_CASES {
        let got = outcome(parse_py_float(text), float_repr);
        assert_eq!(got, (kind.to_string(), want.to_string()), "float({text:?})");
    }
    for (text, kind, want) in INT_CASES {
        let got = outcome(parse_py_int(text), |i| i.to_string());
        assert_eq!(got, (kind.to_string(), want.to_string()), "int({text:?})");
    }
}

#[test]
fn str_repr_matches_python() {
    for (s, want) in STR_REPR {
        assert_eq!(str_repr(s), *want, "repr({s:?})");
    }
    assert_eq!(str_list_repr(&["amount".to_string(), "it's".to_string()]), "['amount', \"it's\"]");
}

#[test]
fn str_truthiness_equality_and_ordering_match_python() {
    let values: Vec<Value> = VALUES.iter().map(|v| serde_json::from_str(v).unwrap()).collect();
    let n = values.len();
    let eq: Vec<char> = EQ_MATRIX.chars().collect();
    let lt: Vec<char> = LT_MATRIX.chars().collect();
    for (i, a) in values.iter().enumerate() {
        assert_eq!(py_str(a), STR_OF[i], "str({a})");
        assert_eq!(truthy(a), TRUTHY[i], "bool({a})");
        for (j, b) in values.iter().enumerate() {
            let want_eq = eq[i * n + j] == '1';
            assert_eq!(py_eq(a, b), want_eq, "{a} == {b}");
            let got_lt = match py_compare(a, b, CmpOp::Lt) {
                Ok(true) => '1',
                Ok(false) => '0',
                Err(_) => 'E',
            };
            assert_eq!(got_lt, lt[i * n + j], "{a} < {b}");
        }
    }
    let err = py_compare(&json!("a"), &json!(1), CmpOp::Lt).unwrap_err();
    assert_eq!(err.message, LT_ERR);
    assert_eq!(err.kind, PyErrorKind::TypeError);
}

#[test]
fn len_iter_index_key_float_int_follow_python() {
    assert_eq!(py_len(&json!("héllo")).unwrap(), 5);
    assert_eq!(py_len(&json!({"a": 1, "b": 2})).unwrap(), 2);
    assert_eq!(py_len(&json!(3)).unwrap_err().message, "object of type 'int' has no len()");
    assert_eq!(py_iter(&json!("ab")).unwrap(), vec![json!("a"), json!("b")]);
    assert_eq!(py_iter(&json!({"k": 1})).unwrap(), vec![json!("k")]);
    assert_eq!(py_iter(&Value::Null).unwrap_err().message, "'NoneType' object is not iterable");
    assert_eq!(py_index(&json!([7]), 1).unwrap_err().message, "list index out of range");
    assert_eq!(py_index(&json!("xy"), 1).unwrap(), json!("y"));
    assert_eq!(py_index(&json!(5), 0).unwrap_err().message, "'int' object is not subscriptable");
    assert_eq!(py_key(&json!(1)).unwrap(), py_key(&json!(1.0)).unwrap());
    assert_eq!(py_key(&json!(true)).unwrap(), py_key(&json!(1)).unwrap());
    assert_ne!(py_key(&json!("1")).unwrap(), py_key(&json!(1)).unwrap());
    assert_eq!(py_key(&json!([1])).unwrap_err().message, "unhashable type: 'list'");
    assert_eq!(py_float(&json!(true)).unwrap(), 1.0);
    assert_eq!(
        py_float(&Value::Null).unwrap_err().message,
        "float() argument must be a string or a real number, not 'NoneType'"
    );
    assert_eq!(py_int(&json!(-3.9)).unwrap().to_string(), "-3");
    assert_eq!(
        py_int(&json!([1])).unwrap_err().message,
        "int() argument must be a string, a bytes-like object or a real number, not 'list'"
    );
    assert_eq!(py_repr(&json!("x")), "'x'");
    assert_eq!(py_repr(&json!({"a": [1, "b"]})), "{'a': [1, 'b']}");
}

#[test]
fn strip_space_int_conversion_and_constructors_match_python() {
    use omega_solvers::cert_normal_forms::bqnf_cochain::pyval::{
        bigint_to_f64, is_py_space, py_compare_int, py_strip, type_name, view, CmpOp, Py,
    };
    use omega_solvers::cert_normal_forms::bqnf_cochain::{PyError, PyErrorKind};
    use num_bigint::BigInt;
    // Python: [repr(s.strip()) for s in ...]
    assert_eq!(py_strip("\x1c a \u{3000}"), "a");
    assert_eq!(py_strip("\u{200b} x"), "\u{200b} x");
    assert_eq!(py_strip("\u{85}y\u{a0}"), "y");
    assert_eq!(py_strip("\t\n\x0b\x0c\r z \u{2029}"), "z");
    // Python: [c for c in map(chr, range(0x3001)) if c.isspace()]
    let spaces: Vec<u32> = (0u32..0x3001).filter_map(char::from_u32).filter(|&c| is_py_space(c)).map(|c| c as u32).collect();
    let want: Vec<u32> = vec![
        0x9, 0xa, 0xb, 0xc, 0xd, 0x1c, 0x1d, 0x1e, 0x1f, 0x20, 0x85, 0xa0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004,
        0x2005, 0x2006, 0x2007, 0x2008, 0x2009, 0x200a, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000,
    ];
    assert_eq!(spaces, want);
    // Python: float(int) rounds half to even and overflows past the largest float.
    let two = BigInt::from(2);
    assert_eq!(bigint_to_f64(&(two.pow(53) + 1)).unwrap(), 9007199254740992.0);
    assert_eq!(bigint_to_f64(&(two.pow(53) + 3)).unwrap(), 9007199254740996.0);
    assert_eq!(bigint_to_f64(&-two.pow(63)).unwrap(), -9.223372036854776e18);
    assert_eq!(bigint_to_f64(&(two.pow(1024) - two.pow(971))).unwrap(), f64::MAX);
    let e = bigint_to_f64(&(two.pow(1024) - two.pow(970))).unwrap_err();
    assert_eq!((e.kind, e.message.as_str()), (PyErrorKind::OverflowError, "int too large to convert to float"));
    // Python: x >= 2
    let cases = [
        (json!("a"), Err("'>=' not supported between instances of 'str' and 'int'")),
        (json!(null), Err("'>=' not supported between instances of 'NoneType' and 'int'")),
        (json!([1]), Err("'>=' not supported between instances of 'list' and 'int'")),
        (json!(2.5), Ok(true)),
        (json!(true), Ok(false)),
    ];
    for (v, want) in cases {
        let got = py_compare_int(&v, 2, CmpOp::Ge).map_err(|e| e.message);
        assert_eq!(got, want.map_err(str::to_string), "{v}");
    }
    let names: Vec<&str> =
        [json!(null), json!(true), json!(3), json!(3.0), json!("s"), json!([]), json!({})].iter().map(type_name).collect();
    assert_eq!(names, ["NoneType", "bool", "int", "float", "str", "list", "dict"]);
    assert!(matches!(view(&json!(0.5)), Py::Float(_)));
    assert!(matches!(view(&json!(u64::MAX)), Py::Int(i) if i == BigInt::from(u64::MAX)));
    let made = [
        PyError::type_error("t"),
        PyError::value_error("v"),
        PyError::integrity("i"),
        PyError::overflow("o"),
    ];
    let kinds: Vec<(PyErrorKind, &str)> = made.iter().map(|e| (e.kind, e.kind.name())).collect();
    assert_eq!(kinds, [
        (PyErrorKind::TypeError, "TypeError"),
        (PyErrorKind::ValueError, "ValueError"),
        (PyErrorKind::IntegrityError, "IntegrityError"),
        (PyErrorKind::OverflowError, "OverflowError"),
    ]);
}
