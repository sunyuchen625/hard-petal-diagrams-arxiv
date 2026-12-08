// Lean compiler output
// Module: HardPetal.GammaData
// Imports: public import Init public meta import Init public import HardPetal.Basic public import HardPetal.Moves
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_List_drop___redArg(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lp_HardPetal_List_beq___at___00HardPetal_cyclicEqB_spec__0(lean_object*, lean_object*);
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__0 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__0_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__0_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__1 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__1_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__1_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__2 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__2_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__2_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__3 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__3_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__3_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__4 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__4_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__4_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__5 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__5_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__5_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__6 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__6_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__6_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__7 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__7_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__7_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__8 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__8_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__9 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__9_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__9_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__10 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__10_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__10_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__11 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__11_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__11_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__12 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__12_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__12_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__13 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__13_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__13_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__14 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__14_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__14_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__15 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__15_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__15_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__16 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__16_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__16_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__17 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__17_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__18 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__18_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__18_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__19 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__19_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__19_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__20 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__20_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__20_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__21 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__21_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__21_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__22 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__22_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__22_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__23 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__23_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__23_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__24 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__24_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__24_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__25 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__25_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__25_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__26 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__26_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__18_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__27 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__27_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__27_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__28 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__28_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__28_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__29 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__29_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__29_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__30 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__30_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__30_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__31 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__31_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__31_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__32 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__32_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__32_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__33 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__33_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__33_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__34 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__34_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__35 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__35_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__35_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__36 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__36_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__36_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__37 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__37_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__37_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__38 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__38_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__38_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__39 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__39_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__39_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__40 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__40_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__40_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__41 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__41_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__41_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__42 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__42_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__42_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__43 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__43_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__18_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__44 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__44_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__44_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__45 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__45_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__45_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__46 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__46_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__46_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__47 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__47_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__47_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__48 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__48_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__48_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__49 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__49_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__49_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__50 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__50_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__50_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__51 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__51_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__1_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__52 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__52_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__52_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__53 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__53_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__53_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__54 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__54_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__54_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__55 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__55_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__55_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__56 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__56_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__56_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__57 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__57_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__57_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__58 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__58_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__1_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__59 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__59_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__59_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__60 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__60_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__60_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__61 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__61_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__61_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__62 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__62_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__62_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__63 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__63_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__63_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__64 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__64_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__64_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__65 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__65_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__0_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__66 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__66_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__67_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__66_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__67 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__67_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__68_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__67_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__68 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__68_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__69_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__68_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__69 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__69_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__70_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__69_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__70 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__70_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__71_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__70_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__71 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__71_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__72_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__71_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__72 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__72_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__73_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__72_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__73 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__73_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__74_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__44_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__74 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__74_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__75_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__74_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__75 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__75_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__76_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__75_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__76 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__76_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__77_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__76_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__77 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__77_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__78_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__77_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__78 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__78_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__79_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__78_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__79 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__79_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__80_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__79_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__80 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__80_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__81_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__81 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__81_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__82_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__81_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__82 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__82_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__83_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__82_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__83 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__83_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__84_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__83_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__84 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__84_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__85_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__84_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__85 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__85_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__86_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__85_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__86 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__86_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__87_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__86_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__87 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__87_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__88_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__87_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__88 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__88_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__89_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__88_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__89 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__89_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__90_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__0_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__90 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__90_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__91_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__90_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__91 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__91_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__92_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__91_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__92 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__92_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__93_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__92_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__93 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__93_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__94_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__93_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__94 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__94_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__95_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__94_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__95 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__95_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__96_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__95_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__96 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__96_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__97_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__96_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__97 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__97_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__98_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__81_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__98 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__98_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__99_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__98_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__99 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__99_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__100_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__99_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__100 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__100_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__101_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__100_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__101 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__101_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__102_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__101_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__102 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__102_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__103_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__102_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__103 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__103_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__104_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__103_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__104 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__104_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__105_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__104_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__105 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__105_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__106_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__9_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__106 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__106_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__107_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__106_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__107 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__107_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__108_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__107_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__108 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__108_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__109_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__108_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__109 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__109_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__110_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__109_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__110 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__110_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__111_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__110_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__111 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__111_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__112_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__111_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__112 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__112_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__113_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__112_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__113 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__113_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__114_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__35_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__114 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__114_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__115_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__114_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__115 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__115_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__116_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__115_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__116 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__116_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__117_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__116_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__117 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__117_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__118_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__117_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__118 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__118_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__119_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__118_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__119 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__119_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__120_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__119_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__120 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__120_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__121_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__120_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__121 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__121_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__122_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__35_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__122 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__122_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__123_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__122_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__123 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__123_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__124_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__123_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__124 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__124_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__125_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__124_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__125 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__125_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__126_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__125_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__126 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__126_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__127_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__126_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__127 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__127_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__128_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__127_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__128 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__128_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__129_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__128_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__129 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__129_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__130_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__36_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__130 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__130_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__131_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__130_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__131 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__131_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__132_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__131_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__132 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__132_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__133_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__132_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__133 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__133_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__134_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__133_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__134 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__134_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__135_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__134_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__135 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__135_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__136_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__135_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__136 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__136_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__137_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__2_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__137 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__137_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__138_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__137_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__138 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__138_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__139_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__138_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__139 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__139_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__140_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__139_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__140 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__140_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__141_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__140_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__141 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__141_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__142_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__141_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__142 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__142_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__143_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__142_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__143 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__143_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__144_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__136_value),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__143_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__144 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__144_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__145_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__129_value),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__144_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__145 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__145_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__146_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__121_value),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__145_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__146 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__146_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__147_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__113_value),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__146_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__147 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__147_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__148_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__105_value),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__147_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__148 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__148_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__149_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__97_value),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__148_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__149 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__149_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__150_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__89_value),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__149_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__150 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__150_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__151_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__80_value),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__150_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__151 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__151_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__152_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__73_value),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__151_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__152 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__152_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__153_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__65_value),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__152_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__153 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__153_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__154_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__58_value),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__153_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__154 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__154_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__155_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__51_value),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__154_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__155 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__155_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__156_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__43_value),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__155_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__156 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__156_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__157_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__34_value),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__156_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__157 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__157_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__158_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__26_value),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__157_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__158 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__158_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__159_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__17_value),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__158_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__159 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__159_value;
static const lean_ctor_object lp_HardPetal_HardPetal_orbitGamma___closed__160_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__8_value),((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__159_value)}};
static const lean_object* lp_HardPetal_HardPetal_orbitGamma___closed__160 = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__160_value;
LEAN_EXPORT const lean_object* lp_HardPetal_HardPetal_orbitGamma = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__160_value;
LEAN_EXPORT const lean_object* lp_HardPetal_HardPetal_g0Word = (const lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__8_value;
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_g0R_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_g0R_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_g0R(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_g0R___boxed(lean_object*);
static const lean_ctor_object lp_HardPetal_HardPetal_gammaUM18___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__8_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__0 = (const lean_object*)&lp_HardPetal_HardPetal_gammaUM18___closed__0_value;
static const lean_ctor_object lp_HardPetal_HardPetal_gammaUM18___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__8_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__1 = (const lean_object*)&lp_HardPetal_HardPetal_gammaUM18___closed__1_value;
static const lean_ctor_object lp_HardPetal_HardPetal_gammaUM18___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__8_value),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__2 = (const lean_object*)&lp_HardPetal_HardPetal_gammaUM18___closed__2_value;
static const lean_ctor_object lp_HardPetal_HardPetal_gammaUM18___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__8_value),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__3 = (const lean_object*)&lp_HardPetal_HardPetal_gammaUM18___closed__3_value;
static const lean_ctor_object lp_HardPetal_HardPetal_gammaUM18___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__8_value),((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__4 = (const lean_object*)&lp_HardPetal_HardPetal_gammaUM18___closed__4_value;
static const lean_ctor_object lp_HardPetal_HardPetal_gammaUM18___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__8_value),((lean_object*)(((size_t)(5) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__5 = (const lean_object*)&lp_HardPetal_HardPetal_gammaUM18___closed__5_value;
static const lean_ctor_object lp_HardPetal_HardPetal_gammaUM18___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__8_value),((lean_object*)(((size_t)(6) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__6 = (const lean_object*)&lp_HardPetal_HardPetal_gammaUM18___closed__6_value;
static const lean_ctor_object lp_HardPetal_HardPetal_gammaUM18___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__8_value),((lean_object*)(((size_t)(7) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__7 = (const lean_object*)&lp_HardPetal_HardPetal_gammaUM18___closed__7_value;
static const lean_ctor_object lp_HardPetal_HardPetal_gammaUM18___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__8_value),((lean_object*)(((size_t)(8) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__8 = (const lean_object*)&lp_HardPetal_HardPetal_gammaUM18___closed__8_value;
static const lean_ctor_object lp_HardPetal_HardPetal_gammaUM18___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_orbitGamma___closed__8_value),((lean_object*)(((size_t)(9) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__9 = (const lean_object*)&lp_HardPetal_HardPetal_gammaUM18___closed__9_value;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__10;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__11;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__12;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__13;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__14;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__15;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__16;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__17;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__18;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__19;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__20;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__21;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__22;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__23;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__24;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__25;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__26;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__27;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__28;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__29;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__30;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__31;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__32;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__33;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__34;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__35;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__36;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__37;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__38;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__39;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__40;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__41;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__42;
static lean_once_cell_t lp_HardPetal_HardPetal_gammaUM18___closed__43_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_gammaUM18___closed__43;
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_gammaUM18;
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_samePairFast(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_samePairFast___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_pairOKFast(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_pairOKFast___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_tryEdgeAt0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_tryEdgeAt0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_hasXRot5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_hasXRot5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_hasXAnyRot11Ultra(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_hasXAnyRot11Ultra___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_canon9(lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_List_any___at___00HardPetal_memWordFast_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_any___at___00HardPetal_memWordFast_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_memWordFast(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_memWordFast___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_checkTMinusRot_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_checkTMinusRot_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_checkTMinusRot(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_checkTMinusRot___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_checkAllTMinus11(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_checkAllTMinus11___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_tPlusFast_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_tPlusFast_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object lp_HardPetal_HardPetal_tPlusFast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* lp_HardPetal_HardPetal_tPlusFast___closed__0 = (const lean_object*)&lp_HardPetal_HardPetal_tPlusFast___closed__0_value;
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_tPlusFast(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_tPlusFast___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_checkAll18X_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_checkAll18X_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__1___boxed(lean_object*, lean_object*);
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(10) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__0 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__0_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(9) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__0_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__1 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__1_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__1_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__2 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__2_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__2_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__3 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__3_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__3_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__4 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__4_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__4_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__5 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__5_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__5_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__6 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__6_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__6_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__7 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__7_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__7_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__8 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__8_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__8_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__9 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__9_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__9_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__10 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__10_value;
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__3___closed__0 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__3___closed__0_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__3___closed__0_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__3___closed__1 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__3___closed__1_value;
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__0 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__0_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__0_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__1 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__1_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__1_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__2 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__2_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__2_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__3 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__3_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__3_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__4 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__4_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__4_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__5 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__5_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__5_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__6 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__6_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__6_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__7 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__7_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__7_value)}};
static const lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__8 = (const lean_object*)&lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__8_value;
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___boxed(lean_object*);
static lean_once_cell_t lp_HardPetal_HardPetal_checkAll18X___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t lp_HardPetal_HardPetal_checkAll18X___closed__0;
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_checkAll18X;
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__3(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__3___boxed(lean_object*);
static lean_once_cell_t lp_HardPetal_HardPetal_checkAll18TMinus___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t lp_HardPetal_HardPetal_checkAll18TMinus___closed__0;
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_checkAll18TMinus;
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_g0R_spec__0(lean_object* v_r_486_, lean_object* v_a_487_, lean_object* v_a_488_){
_start:
{
if (lean_obj_tag(v_a_487_) == 0)
{
lean_object* v___x_489_; 
v___x_489_ = l_List_reverse___redArg(v_a_488_);
return v___x_489_;
}
else
{
lean_object* v_head_490_; lean_object* v_tail_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_502_; 
v_head_490_ = lean_ctor_get(v_a_487_, 0);
v_tail_491_ = lean_ctor_get(v_a_487_, 1);
v_isSharedCheck_502_ = !lean_is_exclusive(v_a_487_);
if (v_isSharedCheck_502_ == 0)
{
v___x_493_ = v_a_487_;
v_isShared_494_ = v_isSharedCheck_502_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_tail_491_);
lean_inc(v_head_490_);
lean_dec(v_a_487_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_502_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_499_; 
v___x_495_ = lean_nat_add(v_head_490_, v_r_486_);
lean_dec(v_head_490_);
v___x_496_ = lean_unsigned_to_nat(9u);
v___x_497_ = lean_nat_mod(v___x_495_, v___x_496_);
lean_dec(v___x_495_);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 1, v_a_488_);
lean_ctor_set(v___x_493_, 0, v___x_497_);
v___x_499_ = v___x_493_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_501_; 
v_reuseFailAlloc_501_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_501_, 0, v___x_497_);
lean_ctor_set(v_reuseFailAlloc_501_, 1, v_a_488_);
v___x_499_ = v_reuseFailAlloc_501_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
v_a_487_ = v_tail_491_;
v_a_488_ = v___x_499_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_g0R_spec__0___boxed(lean_object* v_r_503_, lean_object* v_a_504_, lean_object* v_a_505_){
_start:
{
lean_object* v_res_506_; 
v_res_506_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_g0R_spec__0(v_r_503_, v_a_504_, v_a_505_);
lean_dec(v_r_503_);
return v_res_506_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_g0R(lean_object* v_r_507_){
_start:
{
lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_508_ = ((lean_object*)(lp_HardPetal_HardPetal_g0Word));
v___x_509_ = lean_box(0);
v___x_510_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_g0R_spec__0(v_r_507_, v___x_508_, v___x_509_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_g0R___boxed(lean_object* v_r_511_){
_start:
{
lean_object* v_res_512_; 
v_res_512_ = lp_HardPetal_HardPetal_g0R(v_r_511_);
lean_dec(v_r_511_);
return v_res_512_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__10(void){
_start:
{
lean_object* v___x_543_; lean_object* v___x_544_; 
v___x_543_ = lean_unsigned_to_nat(1u);
v___x_544_ = lp_HardPetal_HardPetal_g0R(v___x_543_);
return v___x_544_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__11(void){
_start:
{
lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_545_ = lean_unsigned_to_nat(0u);
v___x_546_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__10, &lp_HardPetal_HardPetal_gammaUM18___closed__10_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__10);
v___x_547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_547_, 0, v___x_546_);
lean_ctor_set(v___x_547_, 1, v___x_545_);
return v___x_547_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__12(void){
_start:
{
lean_object* v___x_548_; lean_object* v___x_549_; 
v___x_548_ = lean_unsigned_to_nat(2u);
v___x_549_ = lp_HardPetal_HardPetal_g0R(v___x_548_);
return v___x_549_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__13(void){
_start:
{
lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; 
v___x_550_ = lean_unsigned_to_nat(0u);
v___x_551_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__12, &lp_HardPetal_HardPetal_gammaUM18___closed__12_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__12);
v___x_552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_552_, 0, v___x_551_);
lean_ctor_set(v___x_552_, 1, v___x_550_);
return v___x_552_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__14(void){
_start:
{
lean_object* v___x_553_; lean_object* v___x_554_; 
v___x_553_ = lean_unsigned_to_nat(3u);
v___x_554_ = lp_HardPetal_HardPetal_g0R(v___x_553_);
return v___x_554_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__15(void){
_start:
{
lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; 
v___x_555_ = lean_unsigned_to_nat(0u);
v___x_556_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__14, &lp_HardPetal_HardPetal_gammaUM18___closed__14_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__14);
v___x_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_557_, 0, v___x_556_);
lean_ctor_set(v___x_557_, 1, v___x_555_);
return v___x_557_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__16(void){
_start:
{
lean_object* v___x_558_; lean_object* v___x_559_; 
v___x_558_ = lean_unsigned_to_nat(4u);
v___x_559_ = lp_HardPetal_HardPetal_g0R(v___x_558_);
return v___x_559_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__17(void){
_start:
{
lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; 
v___x_560_ = lean_unsigned_to_nat(0u);
v___x_561_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__16, &lp_HardPetal_HardPetal_gammaUM18___closed__16_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__16);
v___x_562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_562_, 0, v___x_561_);
lean_ctor_set(v___x_562_, 1, v___x_560_);
return v___x_562_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__18(void){
_start:
{
lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_563_ = lean_unsigned_to_nat(5u);
v___x_564_ = lp_HardPetal_HardPetal_g0R(v___x_563_);
return v___x_564_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__19(void){
_start:
{
lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; 
v___x_565_ = lean_unsigned_to_nat(0u);
v___x_566_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__18, &lp_HardPetal_HardPetal_gammaUM18___closed__18_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__18);
v___x_567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_567_, 0, v___x_566_);
lean_ctor_set(v___x_567_, 1, v___x_565_);
return v___x_567_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__20(void){
_start:
{
lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_568_ = lean_unsigned_to_nat(6u);
v___x_569_ = lp_HardPetal_HardPetal_g0R(v___x_568_);
return v___x_569_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__21(void){
_start:
{
lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; 
v___x_570_ = lean_unsigned_to_nat(0u);
v___x_571_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__20, &lp_HardPetal_HardPetal_gammaUM18___closed__20_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__20);
v___x_572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_572_, 0, v___x_571_);
lean_ctor_set(v___x_572_, 1, v___x_570_);
return v___x_572_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__22(void){
_start:
{
lean_object* v___x_573_; lean_object* v___x_574_; 
v___x_573_ = lean_unsigned_to_nat(7u);
v___x_574_ = lp_HardPetal_HardPetal_g0R(v___x_573_);
return v___x_574_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__23(void){
_start:
{
lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; 
v___x_575_ = lean_unsigned_to_nat(0u);
v___x_576_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__22, &lp_HardPetal_HardPetal_gammaUM18___closed__22_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__22);
v___x_577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_577_, 0, v___x_576_);
lean_ctor_set(v___x_577_, 1, v___x_575_);
return v___x_577_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__24(void){
_start:
{
lean_object* v___x_578_; lean_object* v___x_579_; 
v___x_578_ = lean_unsigned_to_nat(8u);
v___x_579_ = lp_HardPetal_HardPetal_g0R(v___x_578_);
return v___x_579_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__25(void){
_start:
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
v___x_580_ = lean_unsigned_to_nat(0u);
v___x_581_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__24, &lp_HardPetal_HardPetal_gammaUM18___closed__24_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__24);
v___x_582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_582_, 0, v___x_581_);
lean_ctor_set(v___x_582_, 1, v___x_580_);
return v___x_582_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__26(void){
_start:
{
lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; 
v___x_583_ = lean_box(0);
v___x_584_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__25, &lp_HardPetal_HardPetal_gammaUM18___closed__25_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__25);
v___x_585_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_585_, 0, v___x_584_);
lean_ctor_set(v___x_585_, 1, v___x_583_);
return v___x_585_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__27(void){
_start:
{
lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; 
v___x_586_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__26, &lp_HardPetal_HardPetal_gammaUM18___closed__26_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__26);
v___x_587_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__23, &lp_HardPetal_HardPetal_gammaUM18___closed__23_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__23);
v___x_588_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_588_, 0, v___x_587_);
lean_ctor_set(v___x_588_, 1, v___x_586_);
return v___x_588_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__28(void){
_start:
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_589_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__27, &lp_HardPetal_HardPetal_gammaUM18___closed__27_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__27);
v___x_590_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__21, &lp_HardPetal_HardPetal_gammaUM18___closed__21_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__21);
v___x_591_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_591_, 0, v___x_590_);
lean_ctor_set(v___x_591_, 1, v___x_589_);
return v___x_591_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__29(void){
_start:
{
lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; 
v___x_592_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__28, &lp_HardPetal_HardPetal_gammaUM18___closed__28_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__28);
v___x_593_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__19, &lp_HardPetal_HardPetal_gammaUM18___closed__19_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__19);
v___x_594_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_594_, 0, v___x_593_);
lean_ctor_set(v___x_594_, 1, v___x_592_);
return v___x_594_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__30(void){
_start:
{
lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; 
v___x_595_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__29, &lp_HardPetal_HardPetal_gammaUM18___closed__29_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__29);
v___x_596_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__17, &lp_HardPetal_HardPetal_gammaUM18___closed__17_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__17);
v___x_597_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_597_, 0, v___x_596_);
lean_ctor_set(v___x_597_, 1, v___x_595_);
return v___x_597_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__31(void){
_start:
{
lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; 
v___x_598_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__30, &lp_HardPetal_HardPetal_gammaUM18___closed__30_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__30);
v___x_599_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__15, &lp_HardPetal_HardPetal_gammaUM18___closed__15_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__15);
v___x_600_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_600_, 0, v___x_599_);
lean_ctor_set(v___x_600_, 1, v___x_598_);
return v___x_600_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__32(void){
_start:
{
lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; 
v___x_601_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__31, &lp_HardPetal_HardPetal_gammaUM18___closed__31_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__31);
v___x_602_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__13, &lp_HardPetal_HardPetal_gammaUM18___closed__13_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__13);
v___x_603_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_603_, 0, v___x_602_);
lean_ctor_set(v___x_603_, 1, v___x_601_);
return v___x_603_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__33(void){
_start:
{
lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_604_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__32, &lp_HardPetal_HardPetal_gammaUM18___closed__32_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__32);
v___x_605_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__11, &lp_HardPetal_HardPetal_gammaUM18___closed__11_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__11);
v___x_606_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_606_, 0, v___x_605_);
lean_ctor_set(v___x_606_, 1, v___x_604_);
return v___x_606_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__34(void){
_start:
{
lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; 
v___x_607_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__33, &lp_HardPetal_HardPetal_gammaUM18___closed__33_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__33);
v___x_608_ = ((lean_object*)(lp_HardPetal_HardPetal_gammaUM18___closed__9));
v___x_609_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_609_, 0, v___x_608_);
lean_ctor_set(v___x_609_, 1, v___x_607_);
return v___x_609_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__35(void){
_start:
{
lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; 
v___x_610_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__34, &lp_HardPetal_HardPetal_gammaUM18___closed__34_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__34);
v___x_611_ = ((lean_object*)(lp_HardPetal_HardPetal_gammaUM18___closed__8));
v___x_612_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_612_, 0, v___x_611_);
lean_ctor_set(v___x_612_, 1, v___x_610_);
return v___x_612_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__36(void){
_start:
{
lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; 
v___x_613_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__35, &lp_HardPetal_HardPetal_gammaUM18___closed__35_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__35);
v___x_614_ = ((lean_object*)(lp_HardPetal_HardPetal_gammaUM18___closed__7));
v___x_615_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_615_, 0, v___x_614_);
lean_ctor_set(v___x_615_, 1, v___x_613_);
return v___x_615_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__37(void){
_start:
{
lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_616_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__36, &lp_HardPetal_HardPetal_gammaUM18___closed__36_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__36);
v___x_617_ = ((lean_object*)(lp_HardPetal_HardPetal_gammaUM18___closed__6));
v___x_618_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_618_, 0, v___x_617_);
lean_ctor_set(v___x_618_, 1, v___x_616_);
return v___x_618_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__38(void){
_start:
{
lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; 
v___x_619_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__37, &lp_HardPetal_HardPetal_gammaUM18___closed__37_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__37);
v___x_620_ = ((lean_object*)(lp_HardPetal_HardPetal_gammaUM18___closed__5));
v___x_621_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_621_, 0, v___x_620_);
lean_ctor_set(v___x_621_, 1, v___x_619_);
return v___x_621_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__39(void){
_start:
{
lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; 
v___x_622_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__38, &lp_HardPetal_HardPetal_gammaUM18___closed__38_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__38);
v___x_623_ = ((lean_object*)(lp_HardPetal_HardPetal_gammaUM18___closed__4));
v___x_624_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_624_, 0, v___x_623_);
lean_ctor_set(v___x_624_, 1, v___x_622_);
return v___x_624_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__40(void){
_start:
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; 
v___x_625_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__39, &lp_HardPetal_HardPetal_gammaUM18___closed__39_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__39);
v___x_626_ = ((lean_object*)(lp_HardPetal_HardPetal_gammaUM18___closed__3));
v___x_627_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_627_, 0, v___x_626_);
lean_ctor_set(v___x_627_, 1, v___x_625_);
return v___x_627_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__41(void){
_start:
{
lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; 
v___x_628_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__40, &lp_HardPetal_HardPetal_gammaUM18___closed__40_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__40);
v___x_629_ = ((lean_object*)(lp_HardPetal_HardPetal_gammaUM18___closed__2));
v___x_630_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_630_, 0, v___x_629_);
lean_ctor_set(v___x_630_, 1, v___x_628_);
return v___x_630_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__42(void){
_start:
{
lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; 
v___x_631_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__41, &lp_HardPetal_HardPetal_gammaUM18___closed__41_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__41);
v___x_632_ = ((lean_object*)(lp_HardPetal_HardPetal_gammaUM18___closed__1));
v___x_633_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_633_, 0, v___x_632_);
lean_ctor_set(v___x_633_, 1, v___x_631_);
return v___x_633_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18___closed__43(void){
_start:
{
lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; 
v___x_634_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__42, &lp_HardPetal_HardPetal_gammaUM18___closed__42_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__42);
v___x_635_ = ((lean_object*)(lp_HardPetal_HardPetal_gammaUM18___closed__0));
v___x_636_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_636_, 0, v___x_635_);
lean_ctor_set(v___x_636_, 1, v___x_634_);
return v___x_636_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_gammaUM18(void){
_start:
{
lean_object* v___x_637_; 
v___x_637_ = lean_obj_once(&lp_HardPetal_HardPetal_gammaUM18___closed__43, &lp_HardPetal_HardPetal_gammaUM18___closed__43_once, _init_lp_HardPetal_HardPetal_gammaUM18___closed__43);
return v___x_637_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_samePairFast(lean_object* v_u_638_, lean_object* v_v_639_, lean_object* v_a_640_, lean_object* v_b_641_){
_start:
{
uint8_t v___x_645_; 
v___x_645_ = lean_nat_dec_eq(v_u_638_, v_a_640_);
if (v___x_645_ == 0)
{
goto v___jp_642_;
}
else
{
uint8_t v___x_646_; 
v___x_646_ = lean_nat_dec_eq(v_v_639_, v_b_641_);
if (v___x_646_ == 0)
{
goto v___jp_642_;
}
else
{
return v___x_646_;
}
}
v___jp_642_:
{
uint8_t v___x_643_; 
v___x_643_ = lean_nat_dec_eq(v_u_638_, v_b_641_);
if (v___x_643_ == 0)
{
return v___x_643_;
}
else
{
uint8_t v___x_644_; 
v___x_644_ = lean_nat_dec_eq(v_v_639_, v_a_640_);
return v___x_644_;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_samePairFast___boxed(lean_object* v_u_647_, lean_object* v_v_648_, lean_object* v_a_649_, lean_object* v_b_650_){
_start:
{
uint8_t v_res_651_; lean_object* v_r_652_; 
v_res_651_ = lp_HardPetal_HardPetal_samePairFast(v_u_647_, v_v_648_, v_a_649_, v_b_650_);
lean_dec(v_b_650_);
lean_dec(v_a_649_);
lean_dec(v_v_648_);
lean_dec(v_u_647_);
v_r_652_ = lean_box(v_res_651_);
return v_r_652_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_pairOKFast(lean_object* v_m2_653_, lean_object* v_w1_654_, lean_object* v_uv_655_){
_start:
{
uint8_t v___y_657_; uint8_t v___y_658_; lean_object* v_fst_660_; lean_object* v_snd_661_; uint8_t v___y_663_; uint8_t v___x_666_; 
v_fst_660_ = lean_ctor_get(v_uv_655_, 0);
v_snd_661_ = lean_ctor_get(v_uv_655_, 1);
v___x_666_ = lean_nat_dec_le(v_m2_653_, v_fst_660_);
if (v___x_666_ == 0)
{
v___y_663_ = v___x_666_;
goto v___jp_662_;
}
else
{
uint8_t v___x_667_; 
v___x_667_ = lean_nat_dec_le(v_fst_660_, v_w1_654_);
v___y_663_ = v___x_667_;
goto v___jp_662_;
}
v___jp_656_:
{
if (v___y_657_ == 0)
{
uint8_t v___x_659_; 
v___x_659_ = 1;
return v___x_659_;
}
else
{
return v___y_658_;
}
}
v___jp_662_:
{
uint8_t v___x_664_; 
v___x_664_ = lean_nat_dec_le(v_m2_653_, v_snd_661_);
if (v___x_664_ == 0)
{
v___y_657_ = v___y_663_;
v___y_658_ = v___x_664_;
goto v___jp_656_;
}
else
{
uint8_t v___x_665_; 
v___x_665_ = lean_nat_dec_le(v_snd_661_, v_w1_654_);
if (v___x_665_ == 0)
{
v___y_657_ = v___y_663_;
v___y_658_ = v___x_665_;
goto v___jp_656_;
}
else
{
return v___y_663_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_pairOKFast___boxed(lean_object* v_m2_668_, lean_object* v_w1_669_, lean_object* v_uv_670_){
_start:
{
uint8_t v_res_671_; lean_object* v_r_672_; 
v_res_671_ = lp_HardPetal_HardPetal_pairOKFast(v_m2_668_, v_w1_669_, v_uv_670_);
lean_dec_ref(v_uv_670_);
lean_dec(v_w1_669_);
lean_dec(v_m2_668_);
v_r_672_ = lean_box(v_res_671_);
return v_r_672_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_tryEdgeAt0(lean_object* v_u_673_, lean_object* v_v_674_, lean_object* v_a2_675_, lean_object* v_b2_676_, lean_object* v_a3_677_, lean_object* v_b3_678_, lean_object* v_a4_679_, lean_object* v_b4_680_, lean_object* v_a5_681_, lean_object* v_b5_682_){
_start:
{
lean_object* v___y_684_; lean_object* v___y_685_; lean_object* v___y_686_; lean_object* v___y_699_; lean_object* v___y_700_; uint8_t v___x_713_; lean_object* v___y_715_; 
v___x_713_ = lean_nat_dec_le(v_u_673_, v_v_674_);
if (v___x_713_ == 0)
{
v___y_715_ = v_v_674_;
goto v___jp_714_;
}
else
{
v___y_715_ = v_u_673_;
goto v___jp_714_;
}
v___jp_683_:
{
lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; uint8_t v___x_691_; 
v___x_687_ = lean_unsigned_to_nat(2u);
v___x_688_ = lean_nat_add(v___y_686_, v___x_687_);
v___x_689_ = lean_nat_sub(v___y_684_, v___y_685_);
lean_dec(v___y_684_);
v___x_690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_690_, 0, v_a2_675_);
lean_ctor_set(v___x_690_, 1, v_b2_676_);
v___x_691_ = lp_HardPetal_HardPetal_pairOKFast(v___x_688_, v___x_689_, v___x_690_);
lean_dec_ref_known(v___x_690_, 2);
if (v___x_691_ == 0)
{
lean_dec(v___x_689_);
lean_dec(v___x_688_);
lean_dec(v_b5_682_);
lean_dec(v_a5_681_);
lean_dec(v_b4_680_);
lean_dec(v_a4_679_);
lean_dec(v_b3_678_);
lean_dec(v_a3_677_);
return v___x_691_;
}
else
{
lean_object* v___x_692_; uint8_t v___x_693_; 
v___x_692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_692_, 0, v_a3_677_);
lean_ctor_set(v___x_692_, 1, v_b3_678_);
v___x_693_ = lp_HardPetal_HardPetal_pairOKFast(v___x_688_, v___x_689_, v___x_692_);
lean_dec_ref_known(v___x_692_, 2);
if (v___x_693_ == 0)
{
lean_dec(v___x_689_);
lean_dec(v___x_688_);
lean_dec(v_b5_682_);
lean_dec(v_a5_681_);
lean_dec(v_b4_680_);
lean_dec(v_a4_679_);
return v___x_693_;
}
else
{
lean_object* v___x_694_; uint8_t v___x_695_; 
v___x_694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_694_, 0, v_a4_679_);
lean_ctor_set(v___x_694_, 1, v_b4_680_);
v___x_695_ = lp_HardPetal_HardPetal_pairOKFast(v___x_688_, v___x_689_, v___x_694_);
lean_dec_ref_known(v___x_694_, 2);
if (v___x_695_ == 0)
{
lean_dec(v___x_689_);
lean_dec(v___x_688_);
lean_dec(v_b5_682_);
lean_dec(v_a5_681_);
return v___x_695_;
}
else
{
lean_object* v___x_696_; uint8_t v___x_697_; 
v___x_696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_696_, 0, v_a5_681_);
lean_ctor_set(v___x_696_, 1, v_b5_682_);
v___x_697_ = lp_HardPetal_HardPetal_pairOKFast(v___x_688_, v___x_689_, v___x_696_);
lean_dec_ref_known(v___x_696_, 2);
lean_dec(v___x_689_);
lean_dec(v___x_688_);
return v___x_697_;
}
}
}
}
v___jp_698_:
{
lean_object* v___x_701_; lean_object* v___x_702_; uint8_t v___x_703_; 
v___x_701_ = lean_unsigned_to_nat(3u);
v___x_702_ = lean_nat_add(v___y_699_, v___x_701_);
v___x_703_ = lean_nat_dec_le(v___x_702_, v___y_700_);
lean_dec(v___x_702_);
if (v___x_703_ == 0)
{
lean_dec(v_b5_682_);
lean_dec(v_a5_681_);
lean_dec(v_b4_680_);
lean_dec(v_a4_679_);
lean_dec(v_b3_678_);
lean_dec(v_a3_677_);
lean_dec(v_b2_676_);
lean_dec(v_a2_675_);
return v___x_703_;
}
else
{
lean_object* v___x_704_; uint8_t v___x_705_; 
v___x_704_ = lean_unsigned_to_nat(10u);
v___x_705_ = lean_nat_dec_le(v___y_700_, v___x_704_);
if (v___x_705_ == 0)
{
lean_dec(v_b5_682_);
lean_dec(v_a5_681_);
lean_dec(v_b4_680_);
lean_dec(v_a4_679_);
lean_dec(v_b3_678_);
lean_dec(v_a3_677_);
lean_dec(v_b2_676_);
lean_dec(v_a2_675_);
return v___x_705_;
}
else
{
lean_object* v___x_706_; lean_object* v_w_707_; lean_object* v___x_708_; uint8_t v___x_709_; 
v___x_706_ = lean_unsigned_to_nat(1u);
v_w_707_ = lean_nat_sub(v___y_700_, v___x_706_);
v___x_708_ = lean_nat_add(v___y_699_, v___x_706_);
v___x_709_ = lp_HardPetal_HardPetal_samePairFast(v_a2_675_, v_b2_676_, v___x_708_, v_w_707_);
if (v___x_709_ == 0)
{
uint8_t v___x_710_; 
v___x_710_ = lp_HardPetal_HardPetal_samePairFast(v_a3_677_, v_b3_678_, v___x_708_, v_w_707_);
if (v___x_710_ == 0)
{
uint8_t v___x_711_; 
v___x_711_ = lp_HardPetal_HardPetal_samePairFast(v_a4_679_, v_b4_680_, v___x_708_, v_w_707_);
if (v___x_711_ == 0)
{
uint8_t v___x_712_; 
v___x_712_ = lp_HardPetal_HardPetal_samePairFast(v_a5_681_, v_b5_682_, v___x_708_, v_w_707_);
lean_dec(v___x_708_);
if (v___x_712_ == 0)
{
lean_dec(v_w_707_);
lean_dec(v_b5_682_);
lean_dec(v_a5_681_);
lean_dec(v_b4_680_);
lean_dec(v_a4_679_);
lean_dec(v_b3_678_);
lean_dec(v_a3_677_);
lean_dec(v_b2_676_);
lean_dec(v_a2_675_);
return v___x_712_;
}
else
{
v___y_684_ = v_w_707_;
v___y_685_ = v___x_706_;
v___y_686_ = v___y_699_;
goto v___jp_683_;
}
}
else
{
lean_dec(v___x_708_);
v___y_684_ = v_w_707_;
v___y_685_ = v___x_706_;
v___y_686_ = v___y_699_;
goto v___jp_683_;
}
}
else
{
lean_dec(v___x_708_);
v___y_684_ = v_w_707_;
v___y_685_ = v___x_706_;
v___y_686_ = v___y_699_;
goto v___jp_683_;
}
}
else
{
lean_dec(v___x_708_);
v___y_684_ = v_w_707_;
v___y_685_ = v___x_706_;
v___y_686_ = v___y_699_;
goto v___jp_683_;
}
}
}
}
v___jp_714_:
{
if (v___x_713_ == 0)
{
v___y_699_ = v___y_715_;
v___y_700_ = v_u_673_;
goto v___jp_698_;
}
else
{
v___y_699_ = v___y_715_;
v___y_700_ = v_v_674_;
goto v___jp_698_;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_tryEdgeAt0___boxed(lean_object* v_u_716_, lean_object* v_v_717_, lean_object* v_a2_718_, lean_object* v_b2_719_, lean_object* v_a3_720_, lean_object* v_b3_721_, lean_object* v_a4_722_, lean_object* v_b4_723_, lean_object* v_a5_724_, lean_object* v_b5_725_){
_start:
{
uint8_t v_res_726_; lean_object* v_r_727_; 
v_res_726_ = lp_HardPetal_HardPetal_tryEdgeAt0(v_u_716_, v_v_717_, v_a2_718_, v_b2_719_, v_a3_720_, v_b3_721_, v_a4_722_, v_b4_723_, v_a5_724_, v_b5_725_);
lean_dec(v_v_717_);
lean_dec(v_u_716_);
v_r_727_ = lean_box(v_res_726_);
return v_r_727_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_hasXRot5(lean_object* v_a1_728_, lean_object* v_b1_729_, lean_object* v_a2_730_, lean_object* v_b2_731_, lean_object* v_a3_732_, lean_object* v_b3_733_, lean_object* v_a4_734_, lean_object* v_b4_735_, lean_object* v_a5_736_, lean_object* v_b5_737_){
_start:
{
uint8_t v___x_738_; 
lean_inc(v_b5_737_);
lean_inc(v_a5_736_);
lean_inc(v_b4_735_);
lean_inc(v_a4_734_);
lean_inc(v_b3_733_);
lean_inc(v_a3_732_);
lean_inc(v_b2_731_);
lean_inc(v_a2_730_);
v___x_738_ = lp_HardPetal_HardPetal_tryEdgeAt0(v_a1_728_, v_b1_729_, v_a2_730_, v_b2_731_, v_a3_732_, v_b3_733_, v_a4_734_, v_b4_735_, v_a5_736_, v_b5_737_);
if (v___x_738_ == 0)
{
uint8_t v___x_739_; 
lean_inc(v_b5_737_);
lean_inc(v_a5_736_);
lean_inc(v_b4_735_);
lean_inc(v_a4_734_);
lean_inc(v_b3_733_);
lean_inc(v_a3_732_);
lean_inc(v_b1_729_);
lean_inc(v_a1_728_);
v___x_739_ = lp_HardPetal_HardPetal_tryEdgeAt0(v_a2_730_, v_b2_731_, v_a1_728_, v_b1_729_, v_a3_732_, v_b3_733_, v_a4_734_, v_b4_735_, v_a5_736_, v_b5_737_);
if (v___x_739_ == 0)
{
uint8_t v___x_740_; 
lean_inc(v_b5_737_);
lean_inc(v_a5_736_);
lean_inc(v_b4_735_);
lean_inc(v_a4_734_);
lean_inc(v_b2_731_);
lean_inc(v_a2_730_);
lean_inc(v_b1_729_);
lean_inc(v_a1_728_);
v___x_740_ = lp_HardPetal_HardPetal_tryEdgeAt0(v_a3_732_, v_b3_733_, v_a1_728_, v_b1_729_, v_a2_730_, v_b2_731_, v_a4_734_, v_b4_735_, v_a5_736_, v_b5_737_);
if (v___x_740_ == 0)
{
uint8_t v___x_741_; 
lean_inc(v_b5_737_);
lean_inc(v_a5_736_);
lean_inc(v_b3_733_);
lean_inc(v_a3_732_);
lean_inc(v_b2_731_);
lean_inc(v_a2_730_);
lean_inc(v_b1_729_);
lean_inc(v_a1_728_);
v___x_741_ = lp_HardPetal_HardPetal_tryEdgeAt0(v_a4_734_, v_b4_735_, v_a1_728_, v_b1_729_, v_a2_730_, v_b2_731_, v_a3_732_, v_b3_733_, v_a5_736_, v_b5_737_);
if (v___x_741_ == 0)
{
uint8_t v___x_742_; 
v___x_742_ = lp_HardPetal_HardPetal_tryEdgeAt0(v_a5_736_, v_b5_737_, v_a1_728_, v_b1_729_, v_a2_730_, v_b2_731_, v_a3_732_, v_b3_733_, v_a4_734_, v_b4_735_);
lean_dec(v_b5_737_);
lean_dec(v_a5_736_);
return v___x_742_;
}
else
{
lean_dec(v_b5_737_);
lean_dec(v_a5_736_);
lean_dec(v_b4_735_);
lean_dec(v_a4_734_);
lean_dec(v_b3_733_);
lean_dec(v_a3_732_);
lean_dec(v_b2_731_);
lean_dec(v_a2_730_);
lean_dec(v_b1_729_);
lean_dec(v_a1_728_);
return v___x_741_;
}
}
else
{
lean_dec(v_b5_737_);
lean_dec(v_a5_736_);
lean_dec(v_b4_735_);
lean_dec(v_a4_734_);
lean_dec(v_b3_733_);
lean_dec(v_a3_732_);
lean_dec(v_b2_731_);
lean_dec(v_a2_730_);
lean_dec(v_b1_729_);
lean_dec(v_a1_728_);
return v___x_740_;
}
}
else
{
lean_dec(v_b5_737_);
lean_dec(v_a5_736_);
lean_dec(v_b4_735_);
lean_dec(v_a4_734_);
lean_dec(v_b3_733_);
lean_dec(v_a3_732_);
lean_dec(v_b2_731_);
lean_dec(v_a2_730_);
lean_dec(v_b1_729_);
lean_dec(v_a1_728_);
return v___x_739_;
}
}
else
{
lean_dec(v_b5_737_);
lean_dec(v_a5_736_);
lean_dec(v_b4_735_);
lean_dec(v_a4_734_);
lean_dec(v_b3_733_);
lean_dec(v_a3_732_);
lean_dec(v_b2_731_);
lean_dec(v_a2_730_);
lean_dec(v_b1_729_);
lean_dec(v_a1_728_);
return v___x_738_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_hasXRot5___boxed(lean_object* v_a1_743_, lean_object* v_b1_744_, lean_object* v_a2_745_, lean_object* v_b2_746_, lean_object* v_a3_747_, lean_object* v_b3_748_, lean_object* v_a4_749_, lean_object* v_b4_750_, lean_object* v_a5_751_, lean_object* v_b5_752_){
_start:
{
uint8_t v_res_753_; lean_object* v_r_754_; 
v_res_753_ = lp_HardPetal_HardPetal_hasXRot5(v_a1_743_, v_b1_744_, v_a2_745_, v_b2_746_, v_a3_747_, v_b3_748_, v_a4_749_, v_b4_750_, v_a5_751_, v_b5_752_);
v_r_754_ = lean_box(v_res_753_);
return v_r_754_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_hasXAnyRot11Ultra(lean_object* v_x_755_){
_start:
{
if (lean_obj_tag(v_x_755_) == 1)
{
lean_object* v_tail_756_; 
v_tail_756_ = lean_ctor_get(v_x_755_, 1);
lean_inc(v_tail_756_);
if (lean_obj_tag(v_tail_756_) == 1)
{
lean_object* v_tail_757_; 
v_tail_757_ = lean_ctor_get(v_tail_756_, 1);
lean_inc(v_tail_757_);
if (lean_obj_tag(v_tail_757_) == 1)
{
lean_object* v_tail_758_; 
v_tail_758_ = lean_ctor_get(v_tail_757_, 1);
lean_inc(v_tail_758_);
if (lean_obj_tag(v_tail_758_) == 1)
{
lean_object* v_tail_759_; 
v_tail_759_ = lean_ctor_get(v_tail_758_, 1);
lean_inc(v_tail_759_);
if (lean_obj_tag(v_tail_759_) == 1)
{
lean_object* v_tail_760_; 
v_tail_760_ = lean_ctor_get(v_tail_759_, 1);
lean_inc(v_tail_760_);
if (lean_obj_tag(v_tail_760_) == 1)
{
lean_object* v_tail_761_; 
v_tail_761_ = lean_ctor_get(v_tail_760_, 1);
lean_inc(v_tail_761_);
if (lean_obj_tag(v_tail_761_) == 1)
{
lean_object* v_tail_762_; 
v_tail_762_ = lean_ctor_get(v_tail_761_, 1);
lean_inc(v_tail_762_);
if (lean_obj_tag(v_tail_762_) == 1)
{
lean_object* v_tail_763_; 
v_tail_763_ = lean_ctor_get(v_tail_762_, 1);
lean_inc(v_tail_763_);
if (lean_obj_tag(v_tail_763_) == 1)
{
lean_object* v_tail_764_; 
v_tail_764_ = lean_ctor_get(v_tail_763_, 1);
lean_inc(v_tail_764_);
if (lean_obj_tag(v_tail_764_) == 1)
{
lean_object* v_tail_765_; 
v_tail_765_ = lean_ctor_get(v_tail_764_, 1);
lean_inc(v_tail_765_);
if (lean_obj_tag(v_tail_765_) == 1)
{
lean_object* v_tail_766_; 
v_tail_766_ = lean_ctor_get(v_tail_765_, 1);
if (lean_obj_tag(v_tail_766_) == 0)
{
lean_object* v_head_767_; lean_object* v_head_768_; lean_object* v_head_769_; lean_object* v_head_770_; lean_object* v_head_771_; lean_object* v_head_772_; lean_object* v_head_773_; lean_object* v_head_774_; lean_object* v_head_775_; lean_object* v_head_776_; lean_object* v_head_777_; uint8_t v___x_778_; 
v_head_767_ = lean_ctor_get(v_x_755_, 0);
lean_inc(v_head_767_);
lean_dec_ref_known(v_x_755_, 2);
v_head_768_ = lean_ctor_get(v_tail_756_, 0);
lean_inc_n(v_head_768_, 2);
lean_dec_ref_known(v_tail_756_, 2);
v_head_769_ = lean_ctor_get(v_tail_757_, 0);
lean_inc_n(v_head_769_, 2);
lean_dec_ref_known(v_tail_757_, 2);
v_head_770_ = lean_ctor_get(v_tail_758_, 0);
lean_inc_n(v_head_770_, 2);
lean_dec_ref_known(v_tail_758_, 2);
v_head_771_ = lean_ctor_get(v_tail_759_, 0);
lean_inc_n(v_head_771_, 2);
lean_dec_ref_known(v_tail_759_, 2);
v_head_772_ = lean_ctor_get(v_tail_760_, 0);
lean_inc_n(v_head_772_, 2);
lean_dec_ref_known(v_tail_760_, 2);
v_head_773_ = lean_ctor_get(v_tail_761_, 0);
lean_inc_n(v_head_773_, 2);
lean_dec_ref_known(v_tail_761_, 2);
v_head_774_ = lean_ctor_get(v_tail_762_, 0);
lean_inc_n(v_head_774_, 2);
lean_dec_ref_known(v_tail_762_, 2);
v_head_775_ = lean_ctor_get(v_tail_763_, 0);
lean_inc_n(v_head_775_, 2);
lean_dec_ref_known(v_tail_763_, 2);
v_head_776_ = lean_ctor_get(v_tail_764_, 0);
lean_inc_n(v_head_776_, 2);
lean_dec_ref_known(v_tail_764_, 2);
v_head_777_ = lean_ctor_get(v_tail_765_, 0);
lean_inc_n(v_head_777_, 2);
lean_dec_ref_known(v_tail_765_, 2);
v___x_778_ = lp_HardPetal_HardPetal_hasXRot5(v_head_768_, v_head_769_, v_head_770_, v_head_771_, v_head_772_, v_head_773_, v_head_774_, v_head_775_, v_head_776_, v_head_777_);
if (v___x_778_ == 0)
{
uint8_t v___x_779_; 
lean_inc(v_head_767_);
lean_inc(v_head_777_);
lean_inc(v_head_776_);
lean_inc(v_head_775_);
lean_inc(v_head_774_);
lean_inc(v_head_773_);
lean_inc(v_head_772_);
lean_inc(v_head_771_);
lean_inc(v_head_770_);
lean_inc(v_head_769_);
v___x_779_ = lp_HardPetal_HardPetal_hasXRot5(v_head_769_, v_head_770_, v_head_771_, v_head_772_, v_head_773_, v_head_774_, v_head_775_, v_head_776_, v_head_777_, v_head_767_);
if (v___x_779_ == 0)
{
uint8_t v___x_780_; 
lean_inc(v_head_768_);
lean_inc(v_head_767_);
lean_inc(v_head_777_);
lean_inc(v_head_776_);
lean_inc(v_head_775_);
lean_inc(v_head_774_);
lean_inc(v_head_773_);
lean_inc(v_head_772_);
lean_inc(v_head_771_);
lean_inc(v_head_770_);
v___x_780_ = lp_HardPetal_HardPetal_hasXRot5(v_head_770_, v_head_771_, v_head_772_, v_head_773_, v_head_774_, v_head_775_, v_head_776_, v_head_777_, v_head_767_, v_head_768_);
if (v___x_780_ == 0)
{
uint8_t v___x_781_; 
lean_inc(v_head_769_);
lean_inc(v_head_768_);
lean_inc(v_head_767_);
lean_inc(v_head_777_);
lean_inc(v_head_776_);
lean_inc(v_head_775_);
lean_inc(v_head_774_);
lean_inc(v_head_773_);
lean_inc(v_head_772_);
lean_inc(v_head_771_);
v___x_781_ = lp_HardPetal_HardPetal_hasXRot5(v_head_771_, v_head_772_, v_head_773_, v_head_774_, v_head_775_, v_head_776_, v_head_777_, v_head_767_, v_head_768_, v_head_769_);
if (v___x_781_ == 0)
{
uint8_t v___x_782_; 
lean_inc(v_head_770_);
lean_inc(v_head_769_);
lean_inc(v_head_768_);
lean_inc(v_head_767_);
lean_inc(v_head_777_);
lean_inc(v_head_776_);
lean_inc(v_head_775_);
lean_inc(v_head_774_);
lean_inc(v_head_773_);
lean_inc(v_head_772_);
v___x_782_ = lp_HardPetal_HardPetal_hasXRot5(v_head_772_, v_head_773_, v_head_774_, v_head_775_, v_head_776_, v_head_777_, v_head_767_, v_head_768_, v_head_769_, v_head_770_);
if (v___x_782_ == 0)
{
uint8_t v___x_783_; 
lean_inc(v_head_771_);
lean_inc(v_head_770_);
lean_inc(v_head_769_);
lean_inc(v_head_768_);
lean_inc(v_head_767_);
lean_inc(v_head_777_);
lean_inc(v_head_776_);
lean_inc(v_head_775_);
lean_inc(v_head_774_);
lean_inc(v_head_773_);
v___x_783_ = lp_HardPetal_HardPetal_hasXRot5(v_head_773_, v_head_774_, v_head_775_, v_head_776_, v_head_777_, v_head_767_, v_head_768_, v_head_769_, v_head_770_, v_head_771_);
if (v___x_783_ == 0)
{
uint8_t v___x_784_; 
lean_inc(v_head_772_);
lean_inc(v_head_771_);
lean_inc(v_head_770_);
lean_inc(v_head_769_);
lean_inc(v_head_768_);
lean_inc(v_head_767_);
lean_inc(v_head_777_);
lean_inc(v_head_776_);
lean_inc(v_head_775_);
lean_inc(v_head_774_);
v___x_784_ = lp_HardPetal_HardPetal_hasXRot5(v_head_774_, v_head_775_, v_head_776_, v_head_777_, v_head_767_, v_head_768_, v_head_769_, v_head_770_, v_head_771_, v_head_772_);
if (v___x_784_ == 0)
{
uint8_t v___x_785_; 
lean_inc(v_head_773_);
lean_inc(v_head_772_);
lean_inc(v_head_771_);
lean_inc(v_head_770_);
lean_inc(v_head_769_);
lean_inc(v_head_768_);
lean_inc(v_head_767_);
lean_inc(v_head_777_);
lean_inc(v_head_776_);
lean_inc(v_head_775_);
v___x_785_ = lp_HardPetal_HardPetal_hasXRot5(v_head_775_, v_head_776_, v_head_777_, v_head_767_, v_head_768_, v_head_769_, v_head_770_, v_head_771_, v_head_772_, v_head_773_);
if (v___x_785_ == 0)
{
uint8_t v___x_786_; 
lean_inc(v_head_774_);
lean_inc(v_head_773_);
lean_inc(v_head_772_);
lean_inc(v_head_771_);
lean_inc(v_head_770_);
lean_inc(v_head_769_);
lean_inc(v_head_768_);
lean_inc(v_head_767_);
lean_inc(v_head_777_);
lean_inc(v_head_776_);
v___x_786_ = lp_HardPetal_HardPetal_hasXRot5(v_head_776_, v_head_777_, v_head_767_, v_head_768_, v_head_769_, v_head_770_, v_head_771_, v_head_772_, v_head_773_, v_head_774_);
if (v___x_786_ == 0)
{
uint8_t v___x_787_; 
lean_inc(v_head_775_);
lean_inc(v_head_774_);
lean_inc(v_head_773_);
lean_inc(v_head_772_);
lean_inc(v_head_771_);
lean_inc(v_head_770_);
lean_inc(v_head_769_);
lean_inc(v_head_768_);
lean_inc(v_head_767_);
v___x_787_ = lp_HardPetal_HardPetal_hasXRot5(v_head_777_, v_head_767_, v_head_768_, v_head_769_, v_head_770_, v_head_771_, v_head_772_, v_head_773_, v_head_774_, v_head_775_);
if (v___x_787_ == 0)
{
uint8_t v___x_788_; 
v___x_788_ = lp_HardPetal_HardPetal_hasXRot5(v_head_767_, v_head_768_, v_head_769_, v_head_770_, v_head_771_, v_head_772_, v_head_773_, v_head_774_, v_head_775_, v_head_776_);
return v___x_788_;
}
else
{
lean_dec(v_head_776_);
lean_dec(v_head_775_);
lean_dec(v_head_774_);
lean_dec(v_head_773_);
lean_dec(v_head_772_);
lean_dec(v_head_771_);
lean_dec(v_head_770_);
lean_dec(v_head_769_);
lean_dec(v_head_768_);
lean_dec(v_head_767_);
return v___x_787_;
}
}
else
{
lean_dec(v_head_777_);
lean_dec(v_head_776_);
lean_dec(v_head_775_);
lean_dec(v_head_774_);
lean_dec(v_head_773_);
lean_dec(v_head_772_);
lean_dec(v_head_771_);
lean_dec(v_head_770_);
lean_dec(v_head_769_);
lean_dec(v_head_768_);
lean_dec(v_head_767_);
return v___x_786_;
}
}
else
{
lean_dec(v_head_777_);
lean_dec(v_head_776_);
lean_dec(v_head_775_);
lean_dec(v_head_774_);
lean_dec(v_head_773_);
lean_dec(v_head_772_);
lean_dec(v_head_771_);
lean_dec(v_head_770_);
lean_dec(v_head_769_);
lean_dec(v_head_768_);
lean_dec(v_head_767_);
return v___x_785_;
}
}
else
{
lean_dec(v_head_777_);
lean_dec(v_head_776_);
lean_dec(v_head_775_);
lean_dec(v_head_774_);
lean_dec(v_head_773_);
lean_dec(v_head_772_);
lean_dec(v_head_771_);
lean_dec(v_head_770_);
lean_dec(v_head_769_);
lean_dec(v_head_768_);
lean_dec(v_head_767_);
return v___x_784_;
}
}
else
{
lean_dec(v_head_777_);
lean_dec(v_head_776_);
lean_dec(v_head_775_);
lean_dec(v_head_774_);
lean_dec(v_head_773_);
lean_dec(v_head_772_);
lean_dec(v_head_771_);
lean_dec(v_head_770_);
lean_dec(v_head_769_);
lean_dec(v_head_768_);
lean_dec(v_head_767_);
return v___x_783_;
}
}
else
{
lean_dec(v_head_777_);
lean_dec(v_head_776_);
lean_dec(v_head_775_);
lean_dec(v_head_774_);
lean_dec(v_head_773_);
lean_dec(v_head_772_);
lean_dec(v_head_771_);
lean_dec(v_head_770_);
lean_dec(v_head_769_);
lean_dec(v_head_768_);
lean_dec(v_head_767_);
return v___x_782_;
}
}
else
{
lean_dec(v_head_777_);
lean_dec(v_head_776_);
lean_dec(v_head_775_);
lean_dec(v_head_774_);
lean_dec(v_head_773_);
lean_dec(v_head_772_);
lean_dec(v_head_771_);
lean_dec(v_head_770_);
lean_dec(v_head_769_);
lean_dec(v_head_768_);
lean_dec(v_head_767_);
return v___x_781_;
}
}
else
{
lean_dec(v_head_777_);
lean_dec(v_head_776_);
lean_dec(v_head_775_);
lean_dec(v_head_774_);
lean_dec(v_head_773_);
lean_dec(v_head_772_);
lean_dec(v_head_771_);
lean_dec(v_head_770_);
lean_dec(v_head_769_);
lean_dec(v_head_768_);
lean_dec(v_head_767_);
return v___x_780_;
}
}
else
{
lean_dec(v_head_777_);
lean_dec(v_head_776_);
lean_dec(v_head_775_);
lean_dec(v_head_774_);
lean_dec(v_head_773_);
lean_dec(v_head_772_);
lean_dec(v_head_771_);
lean_dec(v_head_770_);
lean_dec(v_head_769_);
lean_dec(v_head_768_);
lean_dec(v_head_767_);
return v___x_779_;
}
}
else
{
lean_dec(v_head_777_);
lean_dec(v_head_776_);
lean_dec(v_head_775_);
lean_dec(v_head_774_);
lean_dec(v_head_773_);
lean_dec(v_head_772_);
lean_dec(v_head_771_);
lean_dec(v_head_770_);
lean_dec(v_head_769_);
lean_dec(v_head_768_);
lean_dec(v_head_767_);
return v___x_778_;
}
}
else
{
uint8_t v___x_789_; 
lean_dec_ref_known(v_tail_765_, 2);
lean_dec_ref_known(v_tail_764_, 2);
lean_dec_ref_known(v_tail_763_, 2);
lean_dec_ref_known(v_tail_762_, 2);
lean_dec_ref_known(v_tail_761_, 2);
lean_dec_ref_known(v_tail_760_, 2);
lean_dec_ref_known(v_tail_759_, 2);
lean_dec_ref_known(v_tail_758_, 2);
lean_dec_ref_known(v_tail_757_, 2);
lean_dec_ref_known(v_tail_756_, 2);
lean_dec_ref_known(v_x_755_, 2);
v___x_789_ = 1;
return v___x_789_;
}
}
else
{
uint8_t v___x_790_; 
lean_dec_ref_known(v_tail_764_, 2);
lean_dec(v_tail_765_);
lean_dec_ref_known(v_tail_763_, 2);
lean_dec_ref_known(v_tail_762_, 2);
lean_dec_ref_known(v_tail_761_, 2);
lean_dec_ref_known(v_tail_760_, 2);
lean_dec_ref_known(v_tail_759_, 2);
lean_dec_ref_known(v_tail_758_, 2);
lean_dec_ref_known(v_tail_757_, 2);
lean_dec_ref_known(v_tail_756_, 2);
lean_dec_ref_known(v_x_755_, 2);
v___x_790_ = 1;
return v___x_790_;
}
}
else
{
uint8_t v___x_791_; 
lean_dec_ref_known(v_tail_763_, 2);
lean_dec(v_tail_764_);
lean_dec_ref_known(v_tail_762_, 2);
lean_dec_ref_known(v_tail_761_, 2);
lean_dec_ref_known(v_tail_760_, 2);
lean_dec_ref_known(v_tail_759_, 2);
lean_dec_ref_known(v_tail_758_, 2);
lean_dec_ref_known(v_tail_757_, 2);
lean_dec_ref_known(v_tail_756_, 2);
lean_dec_ref_known(v_x_755_, 2);
v___x_791_ = 1;
return v___x_791_;
}
}
else
{
uint8_t v___x_792_; 
lean_dec(v_tail_763_);
lean_dec_ref_known(v_tail_762_, 2);
lean_dec_ref_known(v_tail_761_, 2);
lean_dec_ref_known(v_tail_760_, 2);
lean_dec_ref_known(v_tail_759_, 2);
lean_dec_ref_known(v_tail_758_, 2);
lean_dec_ref_known(v_tail_757_, 2);
lean_dec_ref_known(v_tail_756_, 2);
lean_dec_ref_known(v_x_755_, 2);
v___x_792_ = 1;
return v___x_792_;
}
}
else
{
uint8_t v___x_793_; 
lean_dec_ref_known(v_tail_761_, 2);
lean_dec(v_tail_762_);
lean_dec_ref_known(v_tail_760_, 2);
lean_dec_ref_known(v_tail_759_, 2);
lean_dec_ref_known(v_tail_758_, 2);
lean_dec_ref_known(v_tail_757_, 2);
lean_dec_ref_known(v_tail_756_, 2);
lean_dec_ref_known(v_x_755_, 2);
v___x_793_ = 1;
return v___x_793_;
}
}
else
{
uint8_t v___x_794_; 
lean_dec(v_tail_761_);
lean_dec_ref_known(v_tail_760_, 2);
lean_dec_ref_known(v_tail_759_, 2);
lean_dec_ref_known(v_tail_758_, 2);
lean_dec_ref_known(v_tail_757_, 2);
lean_dec_ref_known(v_tail_756_, 2);
lean_dec_ref_known(v_x_755_, 2);
v___x_794_ = 1;
return v___x_794_;
}
}
else
{
uint8_t v___x_795_; 
lean_dec(v_tail_760_);
lean_dec_ref_known(v_tail_759_, 2);
lean_dec_ref_known(v_tail_758_, 2);
lean_dec_ref_known(v_tail_757_, 2);
lean_dec_ref_known(v_tail_756_, 2);
lean_dec_ref_known(v_x_755_, 2);
v___x_795_ = 1;
return v___x_795_;
}
}
else
{
uint8_t v___x_796_; 
lean_dec_ref_known(v_tail_758_, 2);
lean_dec(v_tail_759_);
lean_dec_ref_known(v_tail_757_, 2);
lean_dec_ref_known(v_tail_756_, 2);
lean_dec_ref_known(v_x_755_, 2);
v___x_796_ = 1;
return v___x_796_;
}
}
else
{
uint8_t v___x_797_; 
lean_dec(v_tail_758_);
lean_dec_ref_known(v_tail_757_, 2);
lean_dec_ref_known(v_tail_756_, 2);
lean_dec_ref_known(v_x_755_, 2);
v___x_797_ = 1;
return v___x_797_;
}
}
else
{
uint8_t v___x_798_; 
lean_dec(v_tail_757_);
lean_dec_ref_known(v_tail_756_, 2);
lean_dec_ref_known(v_x_755_, 2);
v___x_798_ = 1;
return v___x_798_;
}
}
else
{
uint8_t v___x_799_; 
lean_dec_ref_known(v_x_755_, 2);
lean_dec(v_tail_756_);
v___x_799_ = 1;
return v___x_799_;
}
}
else
{
uint8_t v___x_800_; 
lean_dec(v_x_755_);
v___x_800_ = 1;
return v___x_800_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_hasXAnyRot11Ultra___boxed(lean_object* v_x_801_){
_start:
{
uint8_t v_res_802_; lean_object* v_r_803_; 
v_res_802_ = lp_HardPetal_HardPetal_hasXAnyRot11Ultra(v_x_801_);
v_r_803_ = lean_box(v_res_802_);
return v_r_803_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_canon9(lean_object* v_x_804_){
_start:
{
if (lean_obj_tag(v_x_804_) == 1)
{
lean_object* v_tail_805_; 
v_tail_805_ = lean_ctor_get(v_x_804_, 1);
lean_inc(v_tail_805_);
if (lean_obj_tag(v_tail_805_) == 1)
{
lean_object* v_tail_806_; 
v_tail_806_ = lean_ctor_get(v_tail_805_, 1);
lean_inc(v_tail_806_);
if (lean_obj_tag(v_tail_806_) == 1)
{
lean_object* v_tail_807_; 
v_tail_807_ = lean_ctor_get(v_tail_806_, 1);
lean_inc(v_tail_807_);
if (lean_obj_tag(v_tail_807_) == 1)
{
lean_object* v_tail_808_; 
v_tail_808_ = lean_ctor_get(v_tail_807_, 1);
lean_inc(v_tail_808_);
if (lean_obj_tag(v_tail_808_) == 1)
{
lean_object* v_tail_809_; 
v_tail_809_ = lean_ctor_get(v_tail_808_, 1);
lean_inc(v_tail_809_);
if (lean_obj_tag(v_tail_809_) == 1)
{
lean_object* v_tail_810_; 
v_tail_810_ = lean_ctor_get(v_tail_809_, 1);
lean_inc(v_tail_810_);
if (lean_obj_tag(v_tail_810_) == 1)
{
lean_object* v_tail_811_; 
v_tail_811_ = lean_ctor_get(v_tail_810_, 1);
lean_inc(v_tail_811_);
if (lean_obj_tag(v_tail_811_) == 1)
{
lean_object* v_tail_812_; 
v_tail_812_ = lean_ctor_get(v_tail_811_, 1);
lean_inc(v_tail_812_);
if (lean_obj_tag(v_tail_812_) == 1)
{
lean_object* v_tail_813_; 
v_tail_813_ = lean_ctor_get(v_tail_812_, 1);
lean_inc(v_tail_813_);
if (lean_obj_tag(v_tail_813_) == 0)
{
lean_object* v_head_814_; lean_object* v_head_815_; lean_object* v___x_817_; uint8_t v_isShared_818_; uint8_t v_isSharedCheck_1092_; 
v_head_814_ = lean_ctor_get(v_x_804_, 0);
v_head_815_ = lean_ctor_get(v_tail_805_, 0);
v_isSharedCheck_1092_ = !lean_is_exclusive(v_tail_805_);
if (v_isSharedCheck_1092_ == 0)
{
lean_object* v_unused_1093_; 
v_unused_1093_ = lean_ctor_get(v_tail_805_, 1);
lean_dec(v_unused_1093_);
v___x_817_ = v_tail_805_;
v_isShared_818_ = v_isSharedCheck_1092_;
goto v_resetjp_816_;
}
else
{
lean_inc(v_head_815_);
lean_dec(v_tail_805_);
v___x_817_ = lean_box(0);
v_isShared_818_ = v_isSharedCheck_1092_;
goto v_resetjp_816_;
}
v_resetjp_816_:
{
lean_object* v_head_819_; lean_object* v___x_821_; uint8_t v_isShared_822_; uint8_t v_isSharedCheck_1090_; 
v_head_819_ = lean_ctor_get(v_tail_806_, 0);
v_isSharedCheck_1090_ = !lean_is_exclusive(v_tail_806_);
if (v_isSharedCheck_1090_ == 0)
{
lean_object* v_unused_1091_; 
v_unused_1091_ = lean_ctor_get(v_tail_806_, 1);
lean_dec(v_unused_1091_);
v___x_821_ = v_tail_806_;
v_isShared_822_ = v_isSharedCheck_1090_;
goto v_resetjp_820_;
}
else
{
lean_inc(v_head_819_);
lean_dec(v_tail_806_);
v___x_821_ = lean_box(0);
v_isShared_822_ = v_isSharedCheck_1090_;
goto v_resetjp_820_;
}
v_resetjp_820_:
{
lean_object* v_head_823_; lean_object* v___x_825_; uint8_t v_isShared_826_; uint8_t v_isSharedCheck_1088_; 
v_head_823_ = lean_ctor_get(v_tail_807_, 0);
v_isSharedCheck_1088_ = !lean_is_exclusive(v_tail_807_);
if (v_isSharedCheck_1088_ == 0)
{
lean_object* v_unused_1089_; 
v_unused_1089_ = lean_ctor_get(v_tail_807_, 1);
lean_dec(v_unused_1089_);
v___x_825_ = v_tail_807_;
v_isShared_826_ = v_isSharedCheck_1088_;
goto v_resetjp_824_;
}
else
{
lean_inc(v_head_823_);
lean_dec(v_tail_807_);
v___x_825_ = lean_box(0);
v_isShared_826_ = v_isSharedCheck_1088_;
goto v_resetjp_824_;
}
v_resetjp_824_:
{
lean_object* v_head_827_; lean_object* v___x_829_; uint8_t v_isShared_830_; uint8_t v_isSharedCheck_1086_; 
v_head_827_ = lean_ctor_get(v_tail_808_, 0);
v_isSharedCheck_1086_ = !lean_is_exclusive(v_tail_808_);
if (v_isSharedCheck_1086_ == 0)
{
lean_object* v_unused_1087_; 
v_unused_1087_ = lean_ctor_get(v_tail_808_, 1);
lean_dec(v_unused_1087_);
v___x_829_ = v_tail_808_;
v_isShared_830_ = v_isSharedCheck_1086_;
goto v_resetjp_828_;
}
else
{
lean_inc(v_head_827_);
lean_dec(v_tail_808_);
v___x_829_ = lean_box(0);
v_isShared_830_ = v_isSharedCheck_1086_;
goto v_resetjp_828_;
}
v_resetjp_828_:
{
lean_object* v_head_831_; lean_object* v___x_833_; uint8_t v_isShared_834_; uint8_t v_isSharedCheck_1084_; 
v_head_831_ = lean_ctor_get(v_tail_809_, 0);
v_isSharedCheck_1084_ = !lean_is_exclusive(v_tail_809_);
if (v_isSharedCheck_1084_ == 0)
{
lean_object* v_unused_1085_; 
v_unused_1085_ = lean_ctor_get(v_tail_809_, 1);
lean_dec(v_unused_1085_);
v___x_833_ = v_tail_809_;
v_isShared_834_ = v_isSharedCheck_1084_;
goto v_resetjp_832_;
}
else
{
lean_inc(v_head_831_);
lean_dec(v_tail_809_);
v___x_833_ = lean_box(0);
v_isShared_834_ = v_isSharedCheck_1084_;
goto v_resetjp_832_;
}
v_resetjp_832_:
{
lean_object* v_head_835_; lean_object* v___x_837_; uint8_t v_isShared_838_; uint8_t v_isSharedCheck_1082_; 
v_head_835_ = lean_ctor_get(v_tail_810_, 0);
v_isSharedCheck_1082_ = !lean_is_exclusive(v_tail_810_);
if (v_isSharedCheck_1082_ == 0)
{
lean_object* v_unused_1083_; 
v_unused_1083_ = lean_ctor_get(v_tail_810_, 1);
lean_dec(v_unused_1083_);
v___x_837_ = v_tail_810_;
v_isShared_838_ = v_isSharedCheck_1082_;
goto v_resetjp_836_;
}
else
{
lean_inc(v_head_835_);
lean_dec(v_tail_810_);
v___x_837_ = lean_box(0);
v_isShared_838_ = v_isSharedCheck_1082_;
goto v_resetjp_836_;
}
v_resetjp_836_:
{
lean_object* v_head_839_; lean_object* v___x_841_; uint8_t v_isShared_842_; uint8_t v_isSharedCheck_1080_; 
v_head_839_ = lean_ctor_get(v_tail_811_, 0);
v_isSharedCheck_1080_ = !lean_is_exclusive(v_tail_811_);
if (v_isSharedCheck_1080_ == 0)
{
lean_object* v_unused_1081_; 
v_unused_1081_ = lean_ctor_get(v_tail_811_, 1);
lean_dec(v_unused_1081_);
v___x_841_ = v_tail_811_;
v_isShared_842_ = v_isSharedCheck_1080_;
goto v_resetjp_840_;
}
else
{
lean_inc(v_head_839_);
lean_dec(v_tail_811_);
v___x_841_ = lean_box(0);
v_isShared_842_ = v_isSharedCheck_1080_;
goto v_resetjp_840_;
}
v_resetjp_840_:
{
lean_object* v_head_843_; lean_object* v___x_845_; uint8_t v_isShared_846_; uint8_t v_isSharedCheck_1078_; 
v_head_843_ = lean_ctor_get(v_tail_812_, 0);
v_isSharedCheck_1078_ = !lean_is_exclusive(v_tail_812_);
if (v_isSharedCheck_1078_ == 0)
{
lean_object* v_unused_1079_; 
v_unused_1079_ = lean_ctor_get(v_tail_812_, 1);
lean_dec(v_unused_1079_);
v___x_845_ = v_tail_812_;
v_isShared_846_ = v_isSharedCheck_1078_;
goto v_resetjp_844_;
}
else
{
lean_inc(v_head_843_);
lean_dec(v_tail_812_);
v___x_845_ = lean_box(0);
v_isShared_846_ = v_isSharedCheck_1078_;
goto v_resetjp_844_;
}
v_resetjp_844_:
{
lean_object* v___x_847_; uint8_t v___x_848_; 
v___x_847_ = lean_unsigned_to_nat(0u);
v___x_848_ = lean_nat_dec_eq(v_head_814_, v___x_847_);
if (v___x_848_ == 0)
{
lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_1075_; 
lean_inc(v_head_814_);
v_isSharedCheck_1075_ = !lean_is_exclusive(v_x_804_);
if (v_isSharedCheck_1075_ == 0)
{
lean_object* v_unused_1076_; lean_object* v_unused_1077_; 
v_unused_1076_ = lean_ctor_get(v_x_804_, 1);
lean_dec(v_unused_1076_);
v_unused_1077_ = lean_ctor_get(v_x_804_, 0);
lean_dec(v_unused_1077_);
v___x_850_ = v_x_804_;
v_isShared_851_ = v_isSharedCheck_1075_;
goto v_resetjp_849_;
}
else
{
lean_dec(v_x_804_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_1075_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
uint8_t v___x_852_; 
v___x_852_ = lean_nat_dec_eq(v_head_815_, v___x_847_);
if (v___x_852_ == 0)
{
uint8_t v___x_853_; 
v___x_853_ = lean_nat_dec_eq(v_head_819_, v___x_847_);
if (v___x_853_ == 0)
{
uint8_t v___x_854_; 
v___x_854_ = lean_nat_dec_eq(v_head_823_, v___x_847_);
if (v___x_854_ == 0)
{
uint8_t v___x_855_; 
v___x_855_ = lean_nat_dec_eq(v_head_827_, v___x_847_);
if (v___x_855_ == 0)
{
uint8_t v___x_856_; 
v___x_856_ = lean_nat_dec_eq(v_head_831_, v___x_847_);
if (v___x_856_ == 0)
{
uint8_t v___x_857_; 
v___x_857_ = lean_nat_dec_eq(v_head_835_, v___x_847_);
if (v___x_857_ == 0)
{
uint8_t v___x_858_; 
v___x_858_ = lean_nat_dec_eq(v_head_839_, v___x_847_);
if (v___x_858_ == 0)
{
lean_object* v___x_860_; 
if (v_isShared_846_ == 0)
{
lean_ctor_set(v___x_845_, 0, v_head_839_);
v___x_860_ = v___x_845_;
goto v_reusejp_859_;
}
else
{
lean_object* v_reuseFailAlloc_885_; 
v_reuseFailAlloc_885_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_885_, 0, v_head_839_);
lean_ctor_set(v_reuseFailAlloc_885_, 1, v_tail_813_);
v___x_860_ = v_reuseFailAlloc_885_;
goto v_reusejp_859_;
}
v_reusejp_859_:
{
lean_object* v___x_862_; 
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 1, v___x_860_);
lean_ctor_set(v___x_841_, 0, v_head_835_);
v___x_862_ = v___x_841_;
goto v_reusejp_861_;
}
else
{
lean_object* v_reuseFailAlloc_884_; 
v_reuseFailAlloc_884_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_884_, 0, v_head_835_);
lean_ctor_set(v_reuseFailAlloc_884_, 1, v___x_860_);
v___x_862_ = v_reuseFailAlloc_884_;
goto v_reusejp_861_;
}
v_reusejp_861_:
{
lean_object* v___x_864_; 
if (v_isShared_838_ == 0)
{
lean_ctor_set(v___x_837_, 1, v___x_862_);
lean_ctor_set(v___x_837_, 0, v_head_831_);
v___x_864_ = v___x_837_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_883_; 
v_reuseFailAlloc_883_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_883_, 0, v_head_831_);
lean_ctor_set(v_reuseFailAlloc_883_, 1, v___x_862_);
v___x_864_ = v_reuseFailAlloc_883_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
lean_object* v___x_866_; 
if (v_isShared_834_ == 0)
{
lean_ctor_set(v___x_833_, 1, v___x_864_);
lean_ctor_set(v___x_833_, 0, v_head_827_);
v___x_866_ = v___x_833_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v_head_827_);
lean_ctor_set(v_reuseFailAlloc_882_, 1, v___x_864_);
v___x_866_ = v_reuseFailAlloc_882_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
lean_object* v___x_868_; 
if (v_isShared_830_ == 0)
{
lean_ctor_set(v___x_829_, 1, v___x_866_);
lean_ctor_set(v___x_829_, 0, v_head_823_);
v___x_868_ = v___x_829_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_881_; 
v_reuseFailAlloc_881_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_881_, 0, v_head_823_);
lean_ctor_set(v_reuseFailAlloc_881_, 1, v___x_866_);
v___x_868_ = v_reuseFailAlloc_881_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
lean_object* v___x_870_; 
if (v_isShared_826_ == 0)
{
lean_ctor_set(v___x_825_, 1, v___x_868_);
lean_ctor_set(v___x_825_, 0, v_head_819_);
v___x_870_ = v___x_825_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v_head_819_);
lean_ctor_set(v_reuseFailAlloc_880_, 1, v___x_868_);
v___x_870_ = v_reuseFailAlloc_880_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
lean_object* v___x_872_; 
if (v_isShared_822_ == 0)
{
lean_ctor_set(v___x_821_, 1, v___x_870_);
lean_ctor_set(v___x_821_, 0, v_head_815_);
v___x_872_ = v___x_821_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v_head_815_);
lean_ctor_set(v_reuseFailAlloc_879_, 1, v___x_870_);
v___x_872_ = v_reuseFailAlloc_879_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
lean_object* v___x_874_; 
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 1, v___x_872_);
lean_ctor_set(v___x_817_, 0, v_head_814_);
v___x_874_ = v___x_817_;
goto v_reusejp_873_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v_head_814_);
lean_ctor_set(v_reuseFailAlloc_878_, 1, v___x_872_);
v___x_874_ = v_reuseFailAlloc_878_;
goto v_reusejp_873_;
}
v_reusejp_873_:
{
lean_object* v___x_876_; 
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 1, v___x_874_);
lean_ctor_set(v___x_850_, 0, v_head_843_);
v___x_876_ = v___x_850_;
goto v_reusejp_875_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v_head_843_);
lean_ctor_set(v_reuseFailAlloc_877_, 1, v___x_874_);
v___x_876_ = v_reuseFailAlloc_877_;
goto v_reusejp_875_;
}
v_reusejp_875_:
{
return v___x_876_;
}
}
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_887_; 
if (v_isShared_846_ == 0)
{
lean_ctor_set(v___x_845_, 0, v_head_835_);
v___x_887_ = v___x_845_;
goto v_reusejp_886_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v_head_835_);
lean_ctor_set(v_reuseFailAlloc_912_, 1, v_tail_813_);
v___x_887_ = v_reuseFailAlloc_912_;
goto v_reusejp_886_;
}
v_reusejp_886_:
{
lean_object* v___x_889_; 
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 1, v___x_887_);
lean_ctor_set(v___x_841_, 0, v_head_831_);
v___x_889_ = v___x_841_;
goto v_reusejp_888_;
}
else
{
lean_object* v_reuseFailAlloc_911_; 
v_reuseFailAlloc_911_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_911_, 0, v_head_831_);
lean_ctor_set(v_reuseFailAlloc_911_, 1, v___x_887_);
v___x_889_ = v_reuseFailAlloc_911_;
goto v_reusejp_888_;
}
v_reusejp_888_:
{
lean_object* v___x_891_; 
if (v_isShared_838_ == 0)
{
lean_ctor_set(v___x_837_, 1, v___x_889_);
lean_ctor_set(v___x_837_, 0, v_head_827_);
v___x_891_ = v___x_837_;
goto v_reusejp_890_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v_head_827_);
lean_ctor_set(v_reuseFailAlloc_910_, 1, v___x_889_);
v___x_891_ = v_reuseFailAlloc_910_;
goto v_reusejp_890_;
}
v_reusejp_890_:
{
lean_object* v___x_893_; 
if (v_isShared_834_ == 0)
{
lean_ctor_set(v___x_833_, 1, v___x_891_);
lean_ctor_set(v___x_833_, 0, v_head_823_);
v___x_893_ = v___x_833_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_909_; 
v_reuseFailAlloc_909_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_909_, 0, v_head_823_);
lean_ctor_set(v_reuseFailAlloc_909_, 1, v___x_891_);
v___x_893_ = v_reuseFailAlloc_909_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
lean_object* v___x_895_; 
if (v_isShared_830_ == 0)
{
lean_ctor_set(v___x_829_, 1, v___x_893_);
lean_ctor_set(v___x_829_, 0, v_head_819_);
v___x_895_ = v___x_829_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_908_; 
v_reuseFailAlloc_908_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_908_, 0, v_head_819_);
lean_ctor_set(v_reuseFailAlloc_908_, 1, v___x_893_);
v___x_895_ = v_reuseFailAlloc_908_;
goto v_reusejp_894_;
}
v_reusejp_894_:
{
lean_object* v___x_897_; 
if (v_isShared_826_ == 0)
{
lean_ctor_set(v___x_825_, 1, v___x_895_);
lean_ctor_set(v___x_825_, 0, v_head_815_);
v___x_897_ = v___x_825_;
goto v_reusejp_896_;
}
else
{
lean_object* v_reuseFailAlloc_907_; 
v_reuseFailAlloc_907_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_907_, 0, v_head_815_);
lean_ctor_set(v_reuseFailAlloc_907_, 1, v___x_895_);
v___x_897_ = v_reuseFailAlloc_907_;
goto v_reusejp_896_;
}
v_reusejp_896_:
{
lean_object* v___x_899_; 
if (v_isShared_822_ == 0)
{
lean_ctor_set(v___x_821_, 1, v___x_897_);
lean_ctor_set(v___x_821_, 0, v_head_814_);
v___x_899_ = v___x_821_;
goto v_reusejp_898_;
}
else
{
lean_object* v_reuseFailAlloc_906_; 
v_reuseFailAlloc_906_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_906_, 0, v_head_814_);
lean_ctor_set(v_reuseFailAlloc_906_, 1, v___x_897_);
v___x_899_ = v_reuseFailAlloc_906_;
goto v_reusejp_898_;
}
v_reusejp_898_:
{
lean_object* v___x_901_; 
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 1, v___x_899_);
lean_ctor_set(v___x_817_, 0, v_head_843_);
v___x_901_ = v___x_817_;
goto v_reusejp_900_;
}
else
{
lean_object* v_reuseFailAlloc_905_; 
v_reuseFailAlloc_905_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_905_, 0, v_head_843_);
lean_ctor_set(v_reuseFailAlloc_905_, 1, v___x_899_);
v___x_901_ = v_reuseFailAlloc_905_;
goto v_reusejp_900_;
}
v_reusejp_900_:
{
lean_object* v___x_903_; 
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 1, v___x_901_);
lean_ctor_set(v___x_850_, 0, v_head_839_);
v___x_903_ = v___x_850_;
goto v_reusejp_902_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v_head_839_);
lean_ctor_set(v_reuseFailAlloc_904_, 1, v___x_901_);
v___x_903_ = v_reuseFailAlloc_904_;
goto v_reusejp_902_;
}
v_reusejp_902_:
{
return v___x_903_;
}
}
}
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_914_; 
if (v_isShared_846_ == 0)
{
lean_ctor_set(v___x_845_, 0, v_head_831_);
v___x_914_ = v___x_845_;
goto v_reusejp_913_;
}
else
{
lean_object* v_reuseFailAlloc_939_; 
v_reuseFailAlloc_939_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_939_, 0, v_head_831_);
lean_ctor_set(v_reuseFailAlloc_939_, 1, v_tail_813_);
v___x_914_ = v_reuseFailAlloc_939_;
goto v_reusejp_913_;
}
v_reusejp_913_:
{
lean_object* v___x_916_; 
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 1, v___x_914_);
lean_ctor_set(v___x_841_, 0, v_head_827_);
v___x_916_ = v___x_841_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_938_; 
v_reuseFailAlloc_938_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_938_, 0, v_head_827_);
lean_ctor_set(v_reuseFailAlloc_938_, 1, v___x_914_);
v___x_916_ = v_reuseFailAlloc_938_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
lean_object* v___x_918_; 
if (v_isShared_838_ == 0)
{
lean_ctor_set(v___x_837_, 1, v___x_916_);
lean_ctor_set(v___x_837_, 0, v_head_823_);
v___x_918_ = v___x_837_;
goto v_reusejp_917_;
}
else
{
lean_object* v_reuseFailAlloc_937_; 
v_reuseFailAlloc_937_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_937_, 0, v_head_823_);
lean_ctor_set(v_reuseFailAlloc_937_, 1, v___x_916_);
v___x_918_ = v_reuseFailAlloc_937_;
goto v_reusejp_917_;
}
v_reusejp_917_:
{
lean_object* v___x_920_; 
if (v_isShared_834_ == 0)
{
lean_ctor_set(v___x_833_, 1, v___x_918_);
lean_ctor_set(v___x_833_, 0, v_head_819_);
v___x_920_ = v___x_833_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_936_; 
v_reuseFailAlloc_936_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_936_, 0, v_head_819_);
lean_ctor_set(v_reuseFailAlloc_936_, 1, v___x_918_);
v___x_920_ = v_reuseFailAlloc_936_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
lean_object* v___x_922_; 
if (v_isShared_830_ == 0)
{
lean_ctor_set(v___x_829_, 1, v___x_920_);
lean_ctor_set(v___x_829_, 0, v_head_815_);
v___x_922_ = v___x_829_;
goto v_reusejp_921_;
}
else
{
lean_object* v_reuseFailAlloc_935_; 
v_reuseFailAlloc_935_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_935_, 0, v_head_815_);
lean_ctor_set(v_reuseFailAlloc_935_, 1, v___x_920_);
v___x_922_ = v_reuseFailAlloc_935_;
goto v_reusejp_921_;
}
v_reusejp_921_:
{
lean_object* v___x_924_; 
if (v_isShared_826_ == 0)
{
lean_ctor_set(v___x_825_, 1, v___x_922_);
lean_ctor_set(v___x_825_, 0, v_head_814_);
v___x_924_ = v___x_825_;
goto v_reusejp_923_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v_head_814_);
lean_ctor_set(v_reuseFailAlloc_934_, 1, v___x_922_);
v___x_924_ = v_reuseFailAlloc_934_;
goto v_reusejp_923_;
}
v_reusejp_923_:
{
lean_object* v___x_926_; 
if (v_isShared_822_ == 0)
{
lean_ctor_set(v___x_821_, 1, v___x_924_);
lean_ctor_set(v___x_821_, 0, v_head_843_);
v___x_926_ = v___x_821_;
goto v_reusejp_925_;
}
else
{
lean_object* v_reuseFailAlloc_933_; 
v_reuseFailAlloc_933_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_933_, 0, v_head_843_);
lean_ctor_set(v_reuseFailAlloc_933_, 1, v___x_924_);
v___x_926_ = v_reuseFailAlloc_933_;
goto v_reusejp_925_;
}
v_reusejp_925_:
{
lean_object* v___x_928_; 
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 1, v___x_926_);
lean_ctor_set(v___x_817_, 0, v_head_839_);
v___x_928_ = v___x_817_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v_head_839_);
lean_ctor_set(v_reuseFailAlloc_932_, 1, v___x_926_);
v___x_928_ = v_reuseFailAlloc_932_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
lean_object* v___x_930_; 
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 1, v___x_928_);
lean_ctor_set(v___x_850_, 0, v_head_835_);
v___x_930_ = v___x_850_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v_head_835_);
lean_ctor_set(v_reuseFailAlloc_931_, 1, v___x_928_);
v___x_930_ = v_reuseFailAlloc_931_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
return v___x_930_;
}
}
}
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_941_; 
if (v_isShared_846_ == 0)
{
lean_ctor_set(v___x_845_, 0, v_head_827_);
v___x_941_ = v___x_845_;
goto v_reusejp_940_;
}
else
{
lean_object* v_reuseFailAlloc_966_; 
v_reuseFailAlloc_966_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_966_, 0, v_head_827_);
lean_ctor_set(v_reuseFailAlloc_966_, 1, v_tail_813_);
v___x_941_ = v_reuseFailAlloc_966_;
goto v_reusejp_940_;
}
v_reusejp_940_:
{
lean_object* v___x_943_; 
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 1, v___x_941_);
lean_ctor_set(v___x_841_, 0, v_head_823_);
v___x_943_ = v___x_841_;
goto v_reusejp_942_;
}
else
{
lean_object* v_reuseFailAlloc_965_; 
v_reuseFailAlloc_965_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_965_, 0, v_head_823_);
lean_ctor_set(v_reuseFailAlloc_965_, 1, v___x_941_);
v___x_943_ = v_reuseFailAlloc_965_;
goto v_reusejp_942_;
}
v_reusejp_942_:
{
lean_object* v___x_945_; 
if (v_isShared_838_ == 0)
{
lean_ctor_set(v___x_837_, 1, v___x_943_);
lean_ctor_set(v___x_837_, 0, v_head_819_);
v___x_945_ = v___x_837_;
goto v_reusejp_944_;
}
else
{
lean_object* v_reuseFailAlloc_964_; 
v_reuseFailAlloc_964_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_964_, 0, v_head_819_);
lean_ctor_set(v_reuseFailAlloc_964_, 1, v___x_943_);
v___x_945_ = v_reuseFailAlloc_964_;
goto v_reusejp_944_;
}
v_reusejp_944_:
{
lean_object* v___x_947_; 
if (v_isShared_834_ == 0)
{
lean_ctor_set(v___x_833_, 1, v___x_945_);
lean_ctor_set(v___x_833_, 0, v_head_815_);
v___x_947_ = v___x_833_;
goto v_reusejp_946_;
}
else
{
lean_object* v_reuseFailAlloc_963_; 
v_reuseFailAlloc_963_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_963_, 0, v_head_815_);
lean_ctor_set(v_reuseFailAlloc_963_, 1, v___x_945_);
v___x_947_ = v_reuseFailAlloc_963_;
goto v_reusejp_946_;
}
v_reusejp_946_:
{
lean_object* v___x_949_; 
if (v_isShared_830_ == 0)
{
lean_ctor_set(v___x_829_, 1, v___x_947_);
lean_ctor_set(v___x_829_, 0, v_head_814_);
v___x_949_ = v___x_829_;
goto v_reusejp_948_;
}
else
{
lean_object* v_reuseFailAlloc_962_; 
v_reuseFailAlloc_962_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_962_, 0, v_head_814_);
lean_ctor_set(v_reuseFailAlloc_962_, 1, v___x_947_);
v___x_949_ = v_reuseFailAlloc_962_;
goto v_reusejp_948_;
}
v_reusejp_948_:
{
lean_object* v___x_951_; 
if (v_isShared_826_ == 0)
{
lean_ctor_set(v___x_825_, 1, v___x_949_);
lean_ctor_set(v___x_825_, 0, v_head_843_);
v___x_951_ = v___x_825_;
goto v_reusejp_950_;
}
else
{
lean_object* v_reuseFailAlloc_961_; 
v_reuseFailAlloc_961_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_961_, 0, v_head_843_);
lean_ctor_set(v_reuseFailAlloc_961_, 1, v___x_949_);
v___x_951_ = v_reuseFailAlloc_961_;
goto v_reusejp_950_;
}
v_reusejp_950_:
{
lean_object* v___x_953_; 
if (v_isShared_822_ == 0)
{
lean_ctor_set(v___x_821_, 1, v___x_951_);
lean_ctor_set(v___x_821_, 0, v_head_839_);
v___x_953_ = v___x_821_;
goto v_reusejp_952_;
}
else
{
lean_object* v_reuseFailAlloc_960_; 
v_reuseFailAlloc_960_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_960_, 0, v_head_839_);
lean_ctor_set(v_reuseFailAlloc_960_, 1, v___x_951_);
v___x_953_ = v_reuseFailAlloc_960_;
goto v_reusejp_952_;
}
v_reusejp_952_:
{
lean_object* v___x_955_; 
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 1, v___x_953_);
lean_ctor_set(v___x_817_, 0, v_head_835_);
v___x_955_ = v___x_817_;
goto v_reusejp_954_;
}
else
{
lean_object* v_reuseFailAlloc_959_; 
v_reuseFailAlloc_959_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_959_, 0, v_head_835_);
lean_ctor_set(v_reuseFailAlloc_959_, 1, v___x_953_);
v___x_955_ = v_reuseFailAlloc_959_;
goto v_reusejp_954_;
}
v_reusejp_954_:
{
lean_object* v___x_957_; 
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 1, v___x_955_);
lean_ctor_set(v___x_850_, 0, v_head_831_);
v___x_957_ = v___x_850_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_958_; 
v_reuseFailAlloc_958_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_958_, 0, v_head_831_);
lean_ctor_set(v_reuseFailAlloc_958_, 1, v___x_955_);
v___x_957_ = v_reuseFailAlloc_958_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
return v___x_957_;
}
}
}
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_968_; 
if (v_isShared_846_ == 0)
{
lean_ctor_set(v___x_845_, 0, v_head_823_);
v___x_968_ = v___x_845_;
goto v_reusejp_967_;
}
else
{
lean_object* v_reuseFailAlloc_993_; 
v_reuseFailAlloc_993_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_993_, 0, v_head_823_);
lean_ctor_set(v_reuseFailAlloc_993_, 1, v_tail_813_);
v___x_968_ = v_reuseFailAlloc_993_;
goto v_reusejp_967_;
}
v_reusejp_967_:
{
lean_object* v___x_970_; 
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 1, v___x_968_);
lean_ctor_set(v___x_841_, 0, v_head_819_);
v___x_970_ = v___x_841_;
goto v_reusejp_969_;
}
else
{
lean_object* v_reuseFailAlloc_992_; 
v_reuseFailAlloc_992_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_992_, 0, v_head_819_);
lean_ctor_set(v_reuseFailAlloc_992_, 1, v___x_968_);
v___x_970_ = v_reuseFailAlloc_992_;
goto v_reusejp_969_;
}
v_reusejp_969_:
{
lean_object* v___x_972_; 
if (v_isShared_838_ == 0)
{
lean_ctor_set(v___x_837_, 1, v___x_970_);
lean_ctor_set(v___x_837_, 0, v_head_815_);
v___x_972_ = v___x_837_;
goto v_reusejp_971_;
}
else
{
lean_object* v_reuseFailAlloc_991_; 
v_reuseFailAlloc_991_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_991_, 0, v_head_815_);
lean_ctor_set(v_reuseFailAlloc_991_, 1, v___x_970_);
v___x_972_ = v_reuseFailAlloc_991_;
goto v_reusejp_971_;
}
v_reusejp_971_:
{
lean_object* v___x_974_; 
if (v_isShared_834_ == 0)
{
lean_ctor_set(v___x_833_, 1, v___x_972_);
lean_ctor_set(v___x_833_, 0, v_head_814_);
v___x_974_ = v___x_833_;
goto v_reusejp_973_;
}
else
{
lean_object* v_reuseFailAlloc_990_; 
v_reuseFailAlloc_990_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_990_, 0, v_head_814_);
lean_ctor_set(v_reuseFailAlloc_990_, 1, v___x_972_);
v___x_974_ = v_reuseFailAlloc_990_;
goto v_reusejp_973_;
}
v_reusejp_973_:
{
lean_object* v___x_976_; 
if (v_isShared_830_ == 0)
{
lean_ctor_set(v___x_829_, 1, v___x_974_);
lean_ctor_set(v___x_829_, 0, v_head_843_);
v___x_976_ = v___x_829_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_989_; 
v_reuseFailAlloc_989_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_989_, 0, v_head_843_);
lean_ctor_set(v_reuseFailAlloc_989_, 1, v___x_974_);
v___x_976_ = v_reuseFailAlloc_989_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
lean_object* v___x_978_; 
if (v_isShared_826_ == 0)
{
lean_ctor_set(v___x_825_, 1, v___x_976_);
lean_ctor_set(v___x_825_, 0, v_head_839_);
v___x_978_ = v___x_825_;
goto v_reusejp_977_;
}
else
{
lean_object* v_reuseFailAlloc_988_; 
v_reuseFailAlloc_988_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_988_, 0, v_head_839_);
lean_ctor_set(v_reuseFailAlloc_988_, 1, v___x_976_);
v___x_978_ = v_reuseFailAlloc_988_;
goto v_reusejp_977_;
}
v_reusejp_977_:
{
lean_object* v___x_980_; 
if (v_isShared_822_ == 0)
{
lean_ctor_set(v___x_821_, 1, v___x_978_);
lean_ctor_set(v___x_821_, 0, v_head_835_);
v___x_980_ = v___x_821_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_987_; 
v_reuseFailAlloc_987_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_987_, 0, v_head_835_);
lean_ctor_set(v_reuseFailAlloc_987_, 1, v___x_978_);
v___x_980_ = v_reuseFailAlloc_987_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
lean_object* v___x_982_; 
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 1, v___x_980_);
lean_ctor_set(v___x_817_, 0, v_head_831_);
v___x_982_ = v___x_817_;
goto v_reusejp_981_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v_head_831_);
lean_ctor_set(v_reuseFailAlloc_986_, 1, v___x_980_);
v___x_982_ = v_reuseFailAlloc_986_;
goto v_reusejp_981_;
}
v_reusejp_981_:
{
lean_object* v___x_984_; 
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 1, v___x_982_);
lean_ctor_set(v___x_850_, 0, v_head_827_);
v___x_984_ = v___x_850_;
goto v_reusejp_983_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v_head_827_);
lean_ctor_set(v_reuseFailAlloc_985_, 1, v___x_982_);
v___x_984_ = v_reuseFailAlloc_985_;
goto v_reusejp_983_;
}
v_reusejp_983_:
{
return v___x_984_;
}
}
}
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_995_; 
if (v_isShared_846_ == 0)
{
lean_ctor_set(v___x_845_, 0, v_head_819_);
v___x_995_ = v___x_845_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_1020_; 
v_reuseFailAlloc_1020_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1020_, 0, v_head_819_);
lean_ctor_set(v_reuseFailAlloc_1020_, 1, v_tail_813_);
v___x_995_ = v_reuseFailAlloc_1020_;
goto v_reusejp_994_;
}
v_reusejp_994_:
{
lean_object* v___x_997_; 
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 1, v___x_995_);
lean_ctor_set(v___x_841_, 0, v_head_815_);
v___x_997_ = v___x_841_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_1019_; 
v_reuseFailAlloc_1019_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1019_, 0, v_head_815_);
lean_ctor_set(v_reuseFailAlloc_1019_, 1, v___x_995_);
v___x_997_ = v_reuseFailAlloc_1019_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
lean_object* v___x_999_; 
if (v_isShared_838_ == 0)
{
lean_ctor_set(v___x_837_, 1, v___x_997_);
lean_ctor_set(v___x_837_, 0, v_head_814_);
v___x_999_ = v___x_837_;
goto v_reusejp_998_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v_head_814_);
lean_ctor_set(v_reuseFailAlloc_1018_, 1, v___x_997_);
v___x_999_ = v_reuseFailAlloc_1018_;
goto v_reusejp_998_;
}
v_reusejp_998_:
{
lean_object* v___x_1001_; 
if (v_isShared_834_ == 0)
{
lean_ctor_set(v___x_833_, 1, v___x_999_);
lean_ctor_set(v___x_833_, 0, v_head_843_);
v___x_1001_ = v___x_833_;
goto v_reusejp_1000_;
}
else
{
lean_object* v_reuseFailAlloc_1017_; 
v_reuseFailAlloc_1017_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1017_, 0, v_head_843_);
lean_ctor_set(v_reuseFailAlloc_1017_, 1, v___x_999_);
v___x_1001_ = v_reuseFailAlloc_1017_;
goto v_reusejp_1000_;
}
v_reusejp_1000_:
{
lean_object* v___x_1003_; 
if (v_isShared_830_ == 0)
{
lean_ctor_set(v___x_829_, 1, v___x_1001_);
lean_ctor_set(v___x_829_, 0, v_head_839_);
v___x_1003_ = v___x_829_;
goto v_reusejp_1002_;
}
else
{
lean_object* v_reuseFailAlloc_1016_; 
v_reuseFailAlloc_1016_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1016_, 0, v_head_839_);
lean_ctor_set(v_reuseFailAlloc_1016_, 1, v___x_1001_);
v___x_1003_ = v_reuseFailAlloc_1016_;
goto v_reusejp_1002_;
}
v_reusejp_1002_:
{
lean_object* v___x_1005_; 
if (v_isShared_826_ == 0)
{
lean_ctor_set(v___x_825_, 1, v___x_1003_);
lean_ctor_set(v___x_825_, 0, v_head_835_);
v___x_1005_ = v___x_825_;
goto v_reusejp_1004_;
}
else
{
lean_object* v_reuseFailAlloc_1015_; 
v_reuseFailAlloc_1015_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1015_, 0, v_head_835_);
lean_ctor_set(v_reuseFailAlloc_1015_, 1, v___x_1003_);
v___x_1005_ = v_reuseFailAlloc_1015_;
goto v_reusejp_1004_;
}
v_reusejp_1004_:
{
lean_object* v___x_1007_; 
if (v_isShared_822_ == 0)
{
lean_ctor_set(v___x_821_, 1, v___x_1005_);
lean_ctor_set(v___x_821_, 0, v_head_831_);
v___x_1007_ = v___x_821_;
goto v_reusejp_1006_;
}
else
{
lean_object* v_reuseFailAlloc_1014_; 
v_reuseFailAlloc_1014_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1014_, 0, v_head_831_);
lean_ctor_set(v_reuseFailAlloc_1014_, 1, v___x_1005_);
v___x_1007_ = v_reuseFailAlloc_1014_;
goto v_reusejp_1006_;
}
v_reusejp_1006_:
{
lean_object* v___x_1009_; 
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 1, v___x_1007_);
lean_ctor_set(v___x_817_, 0, v_head_827_);
v___x_1009_ = v___x_817_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1013_; 
v_reuseFailAlloc_1013_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1013_, 0, v_head_827_);
lean_ctor_set(v_reuseFailAlloc_1013_, 1, v___x_1007_);
v___x_1009_ = v_reuseFailAlloc_1013_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
lean_object* v___x_1011_; 
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 1, v___x_1009_);
lean_ctor_set(v___x_850_, 0, v_head_823_);
v___x_1011_ = v___x_850_;
goto v_reusejp_1010_;
}
else
{
lean_object* v_reuseFailAlloc_1012_; 
v_reuseFailAlloc_1012_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1012_, 0, v_head_823_);
lean_ctor_set(v_reuseFailAlloc_1012_, 1, v___x_1009_);
v___x_1011_ = v_reuseFailAlloc_1012_;
goto v_reusejp_1010_;
}
v_reusejp_1010_:
{
return v___x_1011_;
}
}
}
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_1022_; 
if (v_isShared_846_ == 0)
{
lean_ctor_set(v___x_845_, 0, v_head_815_);
v___x_1022_ = v___x_845_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1047_; 
v_reuseFailAlloc_1047_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1047_, 0, v_head_815_);
lean_ctor_set(v_reuseFailAlloc_1047_, 1, v_tail_813_);
v___x_1022_ = v_reuseFailAlloc_1047_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
lean_object* v___x_1024_; 
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 1, v___x_1022_);
lean_ctor_set(v___x_841_, 0, v_head_814_);
v___x_1024_ = v___x_841_;
goto v_reusejp_1023_;
}
else
{
lean_object* v_reuseFailAlloc_1046_; 
v_reuseFailAlloc_1046_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1046_, 0, v_head_814_);
lean_ctor_set(v_reuseFailAlloc_1046_, 1, v___x_1022_);
v___x_1024_ = v_reuseFailAlloc_1046_;
goto v_reusejp_1023_;
}
v_reusejp_1023_:
{
lean_object* v___x_1026_; 
if (v_isShared_838_ == 0)
{
lean_ctor_set(v___x_837_, 1, v___x_1024_);
lean_ctor_set(v___x_837_, 0, v_head_843_);
v___x_1026_ = v___x_837_;
goto v_reusejp_1025_;
}
else
{
lean_object* v_reuseFailAlloc_1045_; 
v_reuseFailAlloc_1045_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1045_, 0, v_head_843_);
lean_ctor_set(v_reuseFailAlloc_1045_, 1, v___x_1024_);
v___x_1026_ = v_reuseFailAlloc_1045_;
goto v_reusejp_1025_;
}
v_reusejp_1025_:
{
lean_object* v___x_1028_; 
if (v_isShared_834_ == 0)
{
lean_ctor_set(v___x_833_, 1, v___x_1026_);
lean_ctor_set(v___x_833_, 0, v_head_839_);
v___x_1028_ = v___x_833_;
goto v_reusejp_1027_;
}
else
{
lean_object* v_reuseFailAlloc_1044_; 
v_reuseFailAlloc_1044_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1044_, 0, v_head_839_);
lean_ctor_set(v_reuseFailAlloc_1044_, 1, v___x_1026_);
v___x_1028_ = v_reuseFailAlloc_1044_;
goto v_reusejp_1027_;
}
v_reusejp_1027_:
{
lean_object* v___x_1030_; 
if (v_isShared_830_ == 0)
{
lean_ctor_set(v___x_829_, 1, v___x_1028_);
lean_ctor_set(v___x_829_, 0, v_head_835_);
v___x_1030_ = v___x_829_;
goto v_reusejp_1029_;
}
else
{
lean_object* v_reuseFailAlloc_1043_; 
v_reuseFailAlloc_1043_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1043_, 0, v_head_835_);
lean_ctor_set(v_reuseFailAlloc_1043_, 1, v___x_1028_);
v___x_1030_ = v_reuseFailAlloc_1043_;
goto v_reusejp_1029_;
}
v_reusejp_1029_:
{
lean_object* v___x_1032_; 
if (v_isShared_826_ == 0)
{
lean_ctor_set(v___x_825_, 1, v___x_1030_);
lean_ctor_set(v___x_825_, 0, v_head_831_);
v___x_1032_ = v___x_825_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1042_; 
v_reuseFailAlloc_1042_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1042_, 0, v_head_831_);
lean_ctor_set(v_reuseFailAlloc_1042_, 1, v___x_1030_);
v___x_1032_ = v_reuseFailAlloc_1042_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
lean_object* v___x_1034_; 
if (v_isShared_822_ == 0)
{
lean_ctor_set(v___x_821_, 1, v___x_1032_);
lean_ctor_set(v___x_821_, 0, v_head_827_);
v___x_1034_ = v___x_821_;
goto v_reusejp_1033_;
}
else
{
lean_object* v_reuseFailAlloc_1041_; 
v_reuseFailAlloc_1041_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1041_, 0, v_head_827_);
lean_ctor_set(v_reuseFailAlloc_1041_, 1, v___x_1032_);
v___x_1034_ = v_reuseFailAlloc_1041_;
goto v_reusejp_1033_;
}
v_reusejp_1033_:
{
lean_object* v___x_1036_; 
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 1, v___x_1034_);
lean_ctor_set(v___x_817_, 0, v_head_823_);
v___x_1036_ = v___x_817_;
goto v_reusejp_1035_;
}
else
{
lean_object* v_reuseFailAlloc_1040_; 
v_reuseFailAlloc_1040_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1040_, 0, v_head_823_);
lean_ctor_set(v_reuseFailAlloc_1040_, 1, v___x_1034_);
v___x_1036_ = v_reuseFailAlloc_1040_;
goto v_reusejp_1035_;
}
v_reusejp_1035_:
{
lean_object* v___x_1038_; 
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 1, v___x_1036_);
lean_ctor_set(v___x_850_, 0, v_head_819_);
v___x_1038_ = v___x_850_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v_head_819_);
lean_ctor_set(v_reuseFailAlloc_1039_, 1, v___x_1036_);
v___x_1038_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
return v___x_1038_;
}
}
}
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_1049_; 
if (v_isShared_846_ == 0)
{
lean_ctor_set(v___x_845_, 0, v_head_814_);
v___x_1049_ = v___x_845_;
goto v_reusejp_1048_;
}
else
{
lean_object* v_reuseFailAlloc_1074_; 
v_reuseFailAlloc_1074_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1074_, 0, v_head_814_);
lean_ctor_set(v_reuseFailAlloc_1074_, 1, v_tail_813_);
v___x_1049_ = v_reuseFailAlloc_1074_;
goto v_reusejp_1048_;
}
v_reusejp_1048_:
{
lean_object* v___x_1051_; 
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 1, v___x_1049_);
lean_ctor_set(v___x_841_, 0, v_head_843_);
v___x_1051_ = v___x_841_;
goto v_reusejp_1050_;
}
else
{
lean_object* v_reuseFailAlloc_1073_; 
v_reuseFailAlloc_1073_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1073_, 0, v_head_843_);
lean_ctor_set(v_reuseFailAlloc_1073_, 1, v___x_1049_);
v___x_1051_ = v_reuseFailAlloc_1073_;
goto v_reusejp_1050_;
}
v_reusejp_1050_:
{
lean_object* v___x_1053_; 
if (v_isShared_838_ == 0)
{
lean_ctor_set(v___x_837_, 1, v___x_1051_);
lean_ctor_set(v___x_837_, 0, v_head_839_);
v___x_1053_ = v___x_837_;
goto v_reusejp_1052_;
}
else
{
lean_object* v_reuseFailAlloc_1072_; 
v_reuseFailAlloc_1072_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1072_, 0, v_head_839_);
lean_ctor_set(v_reuseFailAlloc_1072_, 1, v___x_1051_);
v___x_1053_ = v_reuseFailAlloc_1072_;
goto v_reusejp_1052_;
}
v_reusejp_1052_:
{
lean_object* v___x_1055_; 
if (v_isShared_834_ == 0)
{
lean_ctor_set(v___x_833_, 1, v___x_1053_);
lean_ctor_set(v___x_833_, 0, v_head_835_);
v___x_1055_ = v___x_833_;
goto v_reusejp_1054_;
}
else
{
lean_object* v_reuseFailAlloc_1071_; 
v_reuseFailAlloc_1071_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1071_, 0, v_head_835_);
lean_ctor_set(v_reuseFailAlloc_1071_, 1, v___x_1053_);
v___x_1055_ = v_reuseFailAlloc_1071_;
goto v_reusejp_1054_;
}
v_reusejp_1054_:
{
lean_object* v___x_1057_; 
if (v_isShared_830_ == 0)
{
lean_ctor_set(v___x_829_, 1, v___x_1055_);
lean_ctor_set(v___x_829_, 0, v_head_831_);
v___x_1057_ = v___x_829_;
goto v_reusejp_1056_;
}
else
{
lean_object* v_reuseFailAlloc_1070_; 
v_reuseFailAlloc_1070_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1070_, 0, v_head_831_);
lean_ctor_set(v_reuseFailAlloc_1070_, 1, v___x_1055_);
v___x_1057_ = v_reuseFailAlloc_1070_;
goto v_reusejp_1056_;
}
v_reusejp_1056_:
{
lean_object* v___x_1059_; 
if (v_isShared_826_ == 0)
{
lean_ctor_set(v___x_825_, 1, v___x_1057_);
lean_ctor_set(v___x_825_, 0, v_head_827_);
v___x_1059_ = v___x_825_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1069_; 
v_reuseFailAlloc_1069_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1069_, 0, v_head_827_);
lean_ctor_set(v_reuseFailAlloc_1069_, 1, v___x_1057_);
v___x_1059_ = v_reuseFailAlloc_1069_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
lean_object* v___x_1061_; 
if (v_isShared_822_ == 0)
{
lean_ctor_set(v___x_821_, 1, v___x_1059_);
lean_ctor_set(v___x_821_, 0, v_head_823_);
v___x_1061_ = v___x_821_;
goto v_reusejp_1060_;
}
else
{
lean_object* v_reuseFailAlloc_1068_; 
v_reuseFailAlloc_1068_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1068_, 0, v_head_823_);
lean_ctor_set(v_reuseFailAlloc_1068_, 1, v___x_1059_);
v___x_1061_ = v_reuseFailAlloc_1068_;
goto v_reusejp_1060_;
}
v_reusejp_1060_:
{
lean_object* v___x_1063_; 
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 1, v___x_1061_);
lean_ctor_set(v___x_817_, 0, v_head_819_);
v___x_1063_ = v___x_817_;
goto v_reusejp_1062_;
}
else
{
lean_object* v_reuseFailAlloc_1067_; 
v_reuseFailAlloc_1067_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1067_, 0, v_head_819_);
lean_ctor_set(v_reuseFailAlloc_1067_, 1, v___x_1061_);
v___x_1063_ = v_reuseFailAlloc_1067_;
goto v_reusejp_1062_;
}
v_reusejp_1062_:
{
lean_object* v___x_1065_; 
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 1, v___x_1063_);
lean_ctor_set(v___x_850_, 0, v_head_815_);
v___x_1065_ = v___x_850_;
goto v_reusejp_1064_;
}
else
{
lean_object* v_reuseFailAlloc_1066_; 
v_reuseFailAlloc_1066_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1066_, 0, v_head_815_);
lean_ctor_set(v_reuseFailAlloc_1066_, 1, v___x_1063_);
v___x_1065_ = v_reuseFailAlloc_1066_;
goto v_reusejp_1064_;
}
v_reusejp_1064_:
{
return v___x_1065_;
}
}
}
}
}
}
}
}
}
}
}
}
else
{
lean_del_object(v___x_845_);
lean_dec(v_head_843_);
lean_del_object(v___x_841_);
lean_dec(v_head_839_);
lean_del_object(v___x_837_);
lean_dec(v_head_835_);
lean_del_object(v___x_833_);
lean_dec(v_head_831_);
lean_del_object(v___x_829_);
lean_dec(v_head_827_);
lean_del_object(v___x_825_);
lean_dec(v_head_823_);
lean_del_object(v___x_821_);
lean_dec(v_head_819_);
lean_del_object(v___x_817_);
lean_dec(v_head_815_);
return v_x_804_;
}
}
}
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_tail_812_, 2);
lean_dec(v_tail_813_);
lean_dec_ref_known(v_tail_811_, 2);
lean_dec_ref_known(v_tail_810_, 2);
lean_dec_ref_known(v_tail_809_, 2);
lean_dec_ref_known(v_tail_808_, 2);
lean_dec_ref_known(v_tail_807_, 2);
lean_dec_ref_known(v_tail_806_, 2);
lean_dec_ref_known(v_tail_805_, 2);
return v_x_804_;
}
}
else
{
lean_dec(v_tail_812_);
lean_dec_ref_known(v_tail_811_, 2);
lean_dec_ref_known(v_tail_810_, 2);
lean_dec_ref_known(v_tail_809_, 2);
lean_dec_ref_known(v_tail_808_, 2);
lean_dec_ref_known(v_tail_807_, 2);
lean_dec_ref_known(v_tail_806_, 2);
lean_dec_ref_known(v_tail_805_, 2);
return v_x_804_;
}
}
else
{
lean_dec(v_tail_811_);
lean_dec_ref_known(v_tail_810_, 2);
lean_dec_ref_known(v_tail_809_, 2);
lean_dec_ref_known(v_tail_808_, 2);
lean_dec_ref_known(v_tail_807_, 2);
lean_dec_ref_known(v_tail_806_, 2);
lean_dec_ref_known(v_tail_805_, 2);
return v_x_804_;
}
}
else
{
lean_dec_ref_known(v_tail_809_, 2);
lean_dec(v_tail_810_);
lean_dec_ref_known(v_tail_808_, 2);
lean_dec_ref_known(v_tail_807_, 2);
lean_dec_ref_known(v_tail_806_, 2);
lean_dec_ref_known(v_tail_805_, 2);
return v_x_804_;
}
}
else
{
lean_dec(v_tail_809_);
lean_dec_ref_known(v_tail_808_, 2);
lean_dec_ref_known(v_tail_807_, 2);
lean_dec_ref_known(v_tail_806_, 2);
lean_dec_ref_known(v_tail_805_, 2);
return v_x_804_;
}
}
else
{
lean_dec(v_tail_808_);
lean_dec_ref_known(v_tail_807_, 2);
lean_dec_ref_known(v_tail_806_, 2);
lean_dec_ref_known(v_tail_805_, 2);
return v_x_804_;
}
}
else
{
lean_dec_ref_known(v_tail_806_, 2);
lean_dec(v_tail_807_);
lean_dec_ref_known(v_tail_805_, 2);
return v_x_804_;
}
}
else
{
lean_dec_ref_known(v_tail_805_, 2);
lean_dec(v_tail_806_);
return v_x_804_;
}
}
else
{
lean_dec(v_tail_805_);
return v_x_804_;
}
}
else
{
return v_x_804_;
}
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_any___at___00HardPetal_memWordFast_spec__0(lean_object* v_w_1094_, lean_object* v_x_1095_){
_start:
{
if (lean_obj_tag(v_x_1095_) == 0)
{
uint8_t v___x_1096_; 
v___x_1096_ = 0;
return v___x_1096_;
}
else
{
lean_object* v_head_1097_; lean_object* v_tail_1098_; uint8_t v___x_1099_; 
v_head_1097_ = lean_ctor_get(v_x_1095_, 0);
v_tail_1098_ = lean_ctor_get(v_x_1095_, 1);
v___x_1099_ = lp_HardPetal_List_beq___at___00HardPetal_cyclicEqB_spec__0(v_w_1094_, v_head_1097_);
if (v___x_1099_ == 0)
{
v_x_1095_ = v_tail_1098_;
goto _start;
}
else
{
return v___x_1099_;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_any___at___00HardPetal_memWordFast_spec__0___boxed(lean_object* v_w_1101_, lean_object* v_x_1102_){
_start:
{
uint8_t v_res_1103_; lean_object* v_r_1104_; 
v_res_1103_ = lp_HardPetal_List_any___at___00HardPetal_memWordFast_spec__0(v_w_1101_, v_x_1102_);
lean_dec(v_x_1102_);
lean_dec(v_w_1101_);
v_r_1104_ = lean_box(v_res_1103_);
return v_r_1104_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_memWordFast(lean_object* v_w_1105_, lean_object* v_l_1106_){
_start:
{
uint8_t v___x_1107_; 
v___x_1107_ = lp_HardPetal_List_any___at___00HardPetal_memWordFast_spec__0(v_w_1105_, v_l_1106_);
return v___x_1107_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_memWordFast___boxed(lean_object* v_w_1108_, lean_object* v_l_1109_){
_start:
{
uint8_t v_res_1110_; lean_object* v_r_1111_; 
v_res_1110_ = lp_HardPetal_HardPetal_memWordFast(v_w_1108_, v_l_1109_);
lean_dec(v_l_1109_);
lean_dec(v_w_1108_);
v_r_1111_ = lean_box(v_res_1110_);
return v_r_1111_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_checkTMinusRot_spec__0(lean_object* v___y_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_){
_start:
{
if (lean_obj_tag(v_a_1113_) == 0)
{
lean_object* v___x_1115_; 
v___x_1115_ = l_List_reverse___redArg(v_a_1114_);
return v___x_1115_;
}
else
{
lean_object* v_head_1116_; lean_object* v_tail_1117_; lean_object* v___x_1119_; uint8_t v_isShared_1120_; uint8_t v_isSharedCheck_1130_; 
v_head_1116_ = lean_ctor_get(v_a_1113_, 0);
v_tail_1117_ = lean_ctor_get(v_a_1113_, 1);
v_isSharedCheck_1130_ = !lean_is_exclusive(v_a_1113_);
if (v_isSharedCheck_1130_ == 0)
{
v___x_1119_ = v_a_1113_;
v_isShared_1120_ = v_isSharedCheck_1130_;
goto v_resetjp_1118_;
}
else
{
lean_inc(v_tail_1117_);
lean_inc(v_head_1116_);
lean_dec(v_a_1113_);
v___x_1119_ = lean_box(0);
v_isShared_1120_ = v_isSharedCheck_1130_;
goto v_resetjp_1118_;
}
v_resetjp_1118_:
{
lean_object* v___y_1122_; uint8_t v___x_1127_; 
v___x_1127_ = lean_nat_dec_le(v___y_1112_, v_head_1116_);
if (v___x_1127_ == 0)
{
v___y_1122_ = v_head_1116_;
goto v___jp_1121_;
}
else
{
lean_object* v___x_1128_; lean_object* v___x_1129_; 
v___x_1128_ = lean_unsigned_to_nat(2u);
v___x_1129_ = lean_nat_sub(v_head_1116_, v___x_1128_);
lean_dec(v_head_1116_);
v___y_1122_ = v___x_1129_;
goto v___jp_1121_;
}
v___jp_1121_:
{
lean_object* v___x_1124_; 
if (v_isShared_1120_ == 0)
{
lean_ctor_set(v___x_1119_, 1, v_a_1114_);
lean_ctor_set(v___x_1119_, 0, v___y_1122_);
v___x_1124_ = v___x_1119_;
goto v_reusejp_1123_;
}
else
{
lean_object* v_reuseFailAlloc_1126_; 
v_reuseFailAlloc_1126_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1126_, 0, v___y_1122_);
lean_ctor_set(v_reuseFailAlloc_1126_, 1, v_a_1114_);
v___x_1124_ = v_reuseFailAlloc_1126_;
goto v_reusejp_1123_;
}
v_reusejp_1123_:
{
v_a_1113_ = v_tail_1117_;
v_a_1114_ = v___x_1124_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_checkTMinusRot_spec__0___boxed(lean_object* v___y_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_){
_start:
{
lean_object* v_res_1134_; 
v_res_1134_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_checkTMinusRot_spec__0(v___y_1131_, v_a_1132_, v_a_1133_);
lean_dec(v___y_1131_);
return v_res_1134_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_checkTMinusRot(lean_object* v_a_1135_, lean_object* v_b_1136_, lean_object* v_rest_1137_){
_start:
{
lean_object* v___y_1139_; lean_object* v___x_1147_; lean_object* v___x_1148_; uint8_t v___x_1149_; 
v___x_1147_ = lean_unsigned_to_nat(1u);
v___x_1148_ = lean_nat_add(v_a_1135_, v___x_1147_);
v___x_1149_ = lean_nat_dec_eq(v___x_1148_, v_b_1136_);
lean_dec(v___x_1148_);
if (v___x_1149_ == 0)
{
lean_object* v___x_1150_; uint8_t v___x_1151_; 
v___x_1150_ = lean_nat_add(v_b_1136_, v___x_1147_);
v___x_1151_ = lean_nat_dec_eq(v___x_1150_, v_a_1135_);
lean_dec(v___x_1150_);
if (v___x_1151_ == 0)
{
uint8_t v___x_1152_; 
lean_dec(v_rest_1137_);
v___x_1152_ = 1;
return v___x_1152_;
}
else
{
goto v___jp_1145_;
}
}
else
{
goto v___jp_1145_;
}
v___jp_1138_:
{
lean_object* v___x_1140_; lean_object* v_v_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; uint8_t v___x_1144_; 
v___x_1140_ = lean_box(0);
v_v_1141_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_checkTMinusRot_spec__0(v___y_1139_, v_rest_1137_, v___x_1140_);
v___x_1142_ = lp_HardPetal_HardPetal_canon9(v_v_1141_);
v___x_1143_ = ((lean_object*)(lp_HardPetal_HardPetal_orbitGamma));
v___x_1144_ = lp_HardPetal_List_any___at___00HardPetal_memWordFast_spec__0(v___x_1142_, v___x_1143_);
lean_dec(v___x_1142_);
return v___x_1144_;
}
v___jp_1145_:
{
uint8_t v___x_1146_; 
v___x_1146_ = lean_nat_dec_le(v_a_1135_, v_b_1136_);
if (v___x_1146_ == 0)
{
v___y_1139_ = v_b_1136_;
goto v___jp_1138_;
}
else
{
v___y_1139_ = v_a_1135_;
goto v___jp_1138_;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_checkTMinusRot___boxed(lean_object* v_a_1153_, lean_object* v_b_1154_, lean_object* v_rest_1155_){
_start:
{
uint8_t v_res_1156_; lean_object* v_r_1157_; 
v_res_1156_ = lp_HardPetal_HardPetal_checkTMinusRot(v_a_1153_, v_b_1154_, v_rest_1155_);
lean_dec(v_b_1154_);
lean_dec(v_a_1153_);
v_r_1157_ = lean_box(v_res_1156_);
return v_r_1157_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_checkAllTMinus11(lean_object* v_x_1158_){
_start:
{
if (lean_obj_tag(v_x_1158_) == 1)
{
lean_object* v_tail_1159_; 
v_tail_1159_ = lean_ctor_get(v_x_1158_, 1);
lean_inc(v_tail_1159_);
if (lean_obj_tag(v_tail_1159_) == 1)
{
lean_object* v_tail_1160_; 
v_tail_1160_ = lean_ctor_get(v_tail_1159_, 1);
lean_inc(v_tail_1160_);
if (lean_obj_tag(v_tail_1160_) == 1)
{
lean_object* v_tail_1161_; 
v_tail_1161_ = lean_ctor_get(v_tail_1160_, 1);
lean_inc(v_tail_1161_);
if (lean_obj_tag(v_tail_1161_) == 1)
{
lean_object* v_tail_1162_; 
v_tail_1162_ = lean_ctor_get(v_tail_1161_, 1);
lean_inc(v_tail_1162_);
if (lean_obj_tag(v_tail_1162_) == 1)
{
lean_object* v_tail_1163_; 
v_tail_1163_ = lean_ctor_get(v_tail_1162_, 1);
lean_inc(v_tail_1163_);
if (lean_obj_tag(v_tail_1163_) == 1)
{
lean_object* v_tail_1164_; 
v_tail_1164_ = lean_ctor_get(v_tail_1163_, 1);
lean_inc(v_tail_1164_);
if (lean_obj_tag(v_tail_1164_) == 1)
{
lean_object* v_tail_1165_; 
v_tail_1165_ = lean_ctor_get(v_tail_1164_, 1);
lean_inc(v_tail_1165_);
if (lean_obj_tag(v_tail_1165_) == 1)
{
lean_object* v_tail_1166_; 
v_tail_1166_ = lean_ctor_get(v_tail_1165_, 1);
lean_inc(v_tail_1166_);
if (lean_obj_tag(v_tail_1166_) == 1)
{
lean_object* v_tail_1167_; 
v_tail_1167_ = lean_ctor_get(v_tail_1166_, 1);
lean_inc(v_tail_1167_);
if (lean_obj_tag(v_tail_1167_) == 1)
{
lean_object* v_tail_1168_; 
v_tail_1168_ = lean_ctor_get(v_tail_1167_, 1);
lean_inc(v_tail_1168_);
if (lean_obj_tag(v_tail_1168_) == 1)
{
lean_object* v_tail_1169_; 
v_tail_1169_ = lean_ctor_get(v_tail_1168_, 1);
lean_inc(v_tail_1169_);
if (lean_obj_tag(v_tail_1169_) == 0)
{
lean_object* v_head_1170_; lean_object* v___x_1172_; uint8_t v_isShared_1173_; uint8_t v_isSharedCheck_1350_; 
v_head_1170_ = lean_ctor_get(v_x_1158_, 0);
v_isSharedCheck_1350_ = !lean_is_exclusive(v_x_1158_);
if (v_isSharedCheck_1350_ == 0)
{
lean_object* v_unused_1351_; 
v_unused_1351_ = lean_ctor_get(v_x_1158_, 1);
lean_dec(v_unused_1351_);
v___x_1172_ = v_x_1158_;
v_isShared_1173_ = v_isSharedCheck_1350_;
goto v_resetjp_1171_;
}
else
{
lean_inc(v_head_1170_);
lean_dec(v_x_1158_);
v___x_1172_ = lean_box(0);
v_isShared_1173_ = v_isSharedCheck_1350_;
goto v_resetjp_1171_;
}
v_resetjp_1171_:
{
lean_object* v_head_1174_; lean_object* v___x_1176_; uint8_t v_isShared_1177_; uint8_t v_isSharedCheck_1348_; 
v_head_1174_ = lean_ctor_get(v_tail_1159_, 0);
v_isSharedCheck_1348_ = !lean_is_exclusive(v_tail_1159_);
if (v_isSharedCheck_1348_ == 0)
{
lean_object* v_unused_1349_; 
v_unused_1349_ = lean_ctor_get(v_tail_1159_, 1);
lean_dec(v_unused_1349_);
v___x_1176_ = v_tail_1159_;
v_isShared_1177_ = v_isSharedCheck_1348_;
goto v_resetjp_1175_;
}
else
{
lean_inc(v_head_1174_);
lean_dec(v_tail_1159_);
v___x_1176_ = lean_box(0);
v_isShared_1177_ = v_isSharedCheck_1348_;
goto v_resetjp_1175_;
}
v_resetjp_1175_:
{
lean_object* v_head_1178_; lean_object* v_head_1179_; lean_object* v___x_1181_; uint8_t v_isShared_1182_; uint8_t v_isSharedCheck_1346_; 
v_head_1178_ = lean_ctor_get(v_tail_1160_, 0);
lean_inc(v_head_1178_);
v_head_1179_ = lean_ctor_get(v_tail_1161_, 0);
v_isSharedCheck_1346_ = !lean_is_exclusive(v_tail_1161_);
if (v_isSharedCheck_1346_ == 0)
{
lean_object* v_unused_1347_; 
v_unused_1347_ = lean_ctor_get(v_tail_1161_, 1);
lean_dec(v_unused_1347_);
v___x_1181_ = v_tail_1161_;
v_isShared_1182_ = v_isSharedCheck_1346_;
goto v_resetjp_1180_;
}
else
{
lean_inc(v_head_1179_);
lean_dec(v_tail_1161_);
v___x_1181_ = lean_box(0);
v_isShared_1182_ = v_isSharedCheck_1346_;
goto v_resetjp_1180_;
}
v_resetjp_1180_:
{
lean_object* v_head_1183_; lean_object* v___x_1185_; uint8_t v_isShared_1186_; uint8_t v_isSharedCheck_1344_; 
v_head_1183_ = lean_ctor_get(v_tail_1162_, 0);
v_isSharedCheck_1344_ = !lean_is_exclusive(v_tail_1162_);
if (v_isSharedCheck_1344_ == 0)
{
lean_object* v_unused_1345_; 
v_unused_1345_ = lean_ctor_get(v_tail_1162_, 1);
lean_dec(v_unused_1345_);
v___x_1185_ = v_tail_1162_;
v_isShared_1186_ = v_isSharedCheck_1344_;
goto v_resetjp_1184_;
}
else
{
lean_inc(v_head_1183_);
lean_dec(v_tail_1162_);
v___x_1185_ = lean_box(0);
v_isShared_1186_ = v_isSharedCheck_1344_;
goto v_resetjp_1184_;
}
v_resetjp_1184_:
{
lean_object* v_head_1187_; lean_object* v___x_1189_; uint8_t v_isShared_1190_; uint8_t v_isSharedCheck_1342_; 
v_head_1187_ = lean_ctor_get(v_tail_1163_, 0);
v_isSharedCheck_1342_ = !lean_is_exclusive(v_tail_1163_);
if (v_isSharedCheck_1342_ == 0)
{
lean_object* v_unused_1343_; 
v_unused_1343_ = lean_ctor_get(v_tail_1163_, 1);
lean_dec(v_unused_1343_);
v___x_1189_ = v_tail_1163_;
v_isShared_1190_ = v_isSharedCheck_1342_;
goto v_resetjp_1188_;
}
else
{
lean_inc(v_head_1187_);
lean_dec(v_tail_1163_);
v___x_1189_ = lean_box(0);
v_isShared_1190_ = v_isSharedCheck_1342_;
goto v_resetjp_1188_;
}
v_resetjp_1188_:
{
lean_object* v_head_1191_; lean_object* v___x_1193_; uint8_t v_isShared_1194_; uint8_t v_isSharedCheck_1340_; 
v_head_1191_ = lean_ctor_get(v_tail_1164_, 0);
v_isSharedCheck_1340_ = !lean_is_exclusive(v_tail_1164_);
if (v_isSharedCheck_1340_ == 0)
{
lean_object* v_unused_1341_; 
v_unused_1341_ = lean_ctor_get(v_tail_1164_, 1);
lean_dec(v_unused_1341_);
v___x_1193_ = v_tail_1164_;
v_isShared_1194_ = v_isSharedCheck_1340_;
goto v_resetjp_1192_;
}
else
{
lean_inc(v_head_1191_);
lean_dec(v_tail_1164_);
v___x_1193_ = lean_box(0);
v_isShared_1194_ = v_isSharedCheck_1340_;
goto v_resetjp_1192_;
}
v_resetjp_1192_:
{
lean_object* v_head_1195_; lean_object* v___x_1197_; uint8_t v_isShared_1198_; uint8_t v_isSharedCheck_1338_; 
v_head_1195_ = lean_ctor_get(v_tail_1165_, 0);
v_isSharedCheck_1338_ = !lean_is_exclusive(v_tail_1165_);
if (v_isSharedCheck_1338_ == 0)
{
lean_object* v_unused_1339_; 
v_unused_1339_ = lean_ctor_get(v_tail_1165_, 1);
lean_dec(v_unused_1339_);
v___x_1197_ = v_tail_1165_;
v_isShared_1198_ = v_isSharedCheck_1338_;
goto v_resetjp_1196_;
}
else
{
lean_inc(v_head_1195_);
lean_dec(v_tail_1165_);
v___x_1197_ = lean_box(0);
v_isShared_1198_ = v_isSharedCheck_1338_;
goto v_resetjp_1196_;
}
v_resetjp_1196_:
{
lean_object* v_head_1199_; lean_object* v___x_1201_; uint8_t v_isShared_1202_; uint8_t v_isSharedCheck_1336_; 
v_head_1199_ = lean_ctor_get(v_tail_1166_, 0);
v_isSharedCheck_1336_ = !lean_is_exclusive(v_tail_1166_);
if (v_isSharedCheck_1336_ == 0)
{
lean_object* v_unused_1337_; 
v_unused_1337_ = lean_ctor_get(v_tail_1166_, 1);
lean_dec(v_unused_1337_);
v___x_1201_ = v_tail_1166_;
v_isShared_1202_ = v_isSharedCheck_1336_;
goto v_resetjp_1200_;
}
else
{
lean_inc(v_head_1199_);
lean_dec(v_tail_1166_);
v___x_1201_ = lean_box(0);
v_isShared_1202_ = v_isSharedCheck_1336_;
goto v_resetjp_1200_;
}
v_resetjp_1200_:
{
lean_object* v_head_1203_; lean_object* v___x_1205_; uint8_t v_isShared_1206_; uint8_t v_isSharedCheck_1334_; 
v_head_1203_ = lean_ctor_get(v_tail_1167_, 0);
v_isSharedCheck_1334_ = !lean_is_exclusive(v_tail_1167_);
if (v_isSharedCheck_1334_ == 0)
{
lean_object* v_unused_1335_; 
v_unused_1335_ = lean_ctor_get(v_tail_1167_, 1);
lean_dec(v_unused_1335_);
v___x_1205_ = v_tail_1167_;
v_isShared_1206_ = v_isSharedCheck_1334_;
goto v_resetjp_1204_;
}
else
{
lean_inc(v_head_1203_);
lean_dec(v_tail_1167_);
v___x_1205_ = lean_box(0);
v_isShared_1206_ = v_isSharedCheck_1334_;
goto v_resetjp_1204_;
}
v_resetjp_1204_:
{
lean_object* v_head_1207_; lean_object* v___x_1209_; uint8_t v_isShared_1210_; uint8_t v_isSharedCheck_1332_; 
v_head_1207_ = lean_ctor_get(v_tail_1168_, 0);
v_isSharedCheck_1332_ = !lean_is_exclusive(v_tail_1168_);
if (v_isSharedCheck_1332_ == 0)
{
lean_object* v_unused_1333_; 
v_unused_1333_ = lean_ctor_get(v_tail_1168_, 1);
lean_dec(v_unused_1333_);
v___x_1209_ = v_tail_1168_;
v_isShared_1210_ = v_isSharedCheck_1332_;
goto v_resetjp_1208_;
}
else
{
lean_inc(v_head_1207_);
lean_dec(v_tail_1168_);
v___x_1209_ = lean_box(0);
v_isShared_1210_ = v_isSharedCheck_1332_;
goto v_resetjp_1208_;
}
v_resetjp_1208_:
{
uint8_t v___x_1211_; 
v___x_1211_ = lp_HardPetal_HardPetal_checkTMinusRot(v_head_1170_, v_head_1174_, v_tail_1160_);
if (v___x_1211_ == 0)
{
lean_del_object(v___x_1209_);
lean_dec(v_head_1207_);
lean_del_object(v___x_1205_);
lean_dec(v_head_1203_);
lean_del_object(v___x_1201_);
lean_dec(v_head_1199_);
lean_del_object(v___x_1197_);
lean_dec(v_head_1195_);
lean_del_object(v___x_1193_);
lean_dec(v_head_1191_);
lean_del_object(v___x_1189_);
lean_dec(v_head_1187_);
lean_del_object(v___x_1185_);
lean_dec(v_head_1183_);
lean_del_object(v___x_1181_);
lean_dec(v_head_1179_);
lean_dec(v_head_1178_);
lean_del_object(v___x_1176_);
lean_dec(v_head_1174_);
lean_del_object(v___x_1172_);
lean_dec(v_head_1170_);
return v___x_1211_;
}
else
{
lean_object* v___x_1213_; 
lean_inc(v_head_1170_);
if (v_isShared_1210_ == 0)
{
lean_ctor_set(v___x_1209_, 0, v_head_1170_);
v___x_1213_ = v___x_1209_;
goto v_reusejp_1212_;
}
else
{
lean_object* v_reuseFailAlloc_1331_; 
v_reuseFailAlloc_1331_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1331_, 0, v_head_1170_);
lean_ctor_set(v_reuseFailAlloc_1331_, 1, v_tail_1169_);
v___x_1213_ = v_reuseFailAlloc_1331_;
goto v_reusejp_1212_;
}
v_reusejp_1212_:
{
lean_object* v___x_1215_; 
lean_inc(v_head_1207_);
if (v_isShared_1206_ == 0)
{
lean_ctor_set(v___x_1205_, 1, v___x_1213_);
lean_ctor_set(v___x_1205_, 0, v_head_1207_);
v___x_1215_ = v___x_1205_;
goto v_reusejp_1214_;
}
else
{
lean_object* v_reuseFailAlloc_1330_; 
v_reuseFailAlloc_1330_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1330_, 0, v_head_1207_);
lean_ctor_set(v_reuseFailAlloc_1330_, 1, v___x_1213_);
v___x_1215_ = v_reuseFailAlloc_1330_;
goto v_reusejp_1214_;
}
v_reusejp_1214_:
{
lean_object* v___x_1217_; 
lean_inc(v_head_1203_);
if (v_isShared_1202_ == 0)
{
lean_ctor_set(v___x_1201_, 1, v___x_1215_);
lean_ctor_set(v___x_1201_, 0, v_head_1203_);
v___x_1217_ = v___x_1201_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1329_; 
v_reuseFailAlloc_1329_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1329_, 0, v_head_1203_);
lean_ctor_set(v_reuseFailAlloc_1329_, 1, v___x_1215_);
v___x_1217_ = v_reuseFailAlloc_1329_;
goto v_reusejp_1216_;
}
v_reusejp_1216_:
{
lean_object* v___x_1219_; 
lean_inc(v_head_1199_);
if (v_isShared_1198_ == 0)
{
lean_ctor_set(v___x_1197_, 1, v___x_1217_);
lean_ctor_set(v___x_1197_, 0, v_head_1199_);
v___x_1219_ = v___x_1197_;
goto v_reusejp_1218_;
}
else
{
lean_object* v_reuseFailAlloc_1328_; 
v_reuseFailAlloc_1328_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1328_, 0, v_head_1199_);
lean_ctor_set(v_reuseFailAlloc_1328_, 1, v___x_1217_);
v___x_1219_ = v_reuseFailAlloc_1328_;
goto v_reusejp_1218_;
}
v_reusejp_1218_:
{
lean_object* v___x_1221_; 
lean_inc(v_head_1195_);
if (v_isShared_1194_ == 0)
{
lean_ctor_set(v___x_1193_, 1, v___x_1219_);
lean_ctor_set(v___x_1193_, 0, v_head_1195_);
v___x_1221_ = v___x_1193_;
goto v_reusejp_1220_;
}
else
{
lean_object* v_reuseFailAlloc_1327_; 
v_reuseFailAlloc_1327_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1327_, 0, v_head_1195_);
lean_ctor_set(v_reuseFailAlloc_1327_, 1, v___x_1219_);
v___x_1221_ = v_reuseFailAlloc_1327_;
goto v_reusejp_1220_;
}
v_reusejp_1220_:
{
lean_object* v___x_1223_; 
lean_inc(v_head_1191_);
if (v_isShared_1190_ == 0)
{
lean_ctor_set(v___x_1189_, 1, v___x_1221_);
lean_ctor_set(v___x_1189_, 0, v_head_1191_);
v___x_1223_ = v___x_1189_;
goto v_reusejp_1222_;
}
else
{
lean_object* v_reuseFailAlloc_1326_; 
v_reuseFailAlloc_1326_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1326_, 0, v_head_1191_);
lean_ctor_set(v_reuseFailAlloc_1326_, 1, v___x_1221_);
v___x_1223_ = v_reuseFailAlloc_1326_;
goto v_reusejp_1222_;
}
v_reusejp_1222_:
{
lean_object* v___x_1225_; 
lean_inc(v_head_1187_);
if (v_isShared_1186_ == 0)
{
lean_ctor_set(v___x_1185_, 1, v___x_1223_);
lean_ctor_set(v___x_1185_, 0, v_head_1187_);
v___x_1225_ = v___x_1185_;
goto v_reusejp_1224_;
}
else
{
lean_object* v_reuseFailAlloc_1325_; 
v_reuseFailAlloc_1325_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1325_, 0, v_head_1187_);
lean_ctor_set(v_reuseFailAlloc_1325_, 1, v___x_1223_);
v___x_1225_ = v_reuseFailAlloc_1325_;
goto v_reusejp_1224_;
}
v_reusejp_1224_:
{
lean_object* v___x_1227_; 
lean_inc(v_head_1183_);
if (v_isShared_1182_ == 0)
{
lean_ctor_set(v___x_1181_, 1, v___x_1225_);
lean_ctor_set(v___x_1181_, 0, v_head_1183_);
v___x_1227_ = v___x_1181_;
goto v_reusejp_1226_;
}
else
{
lean_object* v_reuseFailAlloc_1324_; 
v_reuseFailAlloc_1324_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1324_, 0, v_head_1183_);
lean_ctor_set(v_reuseFailAlloc_1324_, 1, v___x_1225_);
v___x_1227_ = v_reuseFailAlloc_1324_;
goto v_reusejp_1226_;
}
v_reusejp_1226_:
{
lean_object* v___x_1229_; 
lean_inc(v_head_1179_);
if (v_isShared_1177_ == 0)
{
lean_ctor_set(v___x_1176_, 1, v___x_1227_);
lean_ctor_set(v___x_1176_, 0, v_head_1179_);
v___x_1229_ = v___x_1176_;
goto v_reusejp_1228_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v_head_1179_);
lean_ctor_set(v_reuseFailAlloc_1323_, 1, v___x_1227_);
v___x_1229_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1228_;
}
v_reusejp_1228_:
{
uint8_t v___x_1230_; 
v___x_1230_ = lp_HardPetal_HardPetal_checkTMinusRot(v_head_1174_, v_head_1178_, v___x_1229_);
if (v___x_1230_ == 0)
{
lean_dec(v_head_1207_);
lean_dec(v_head_1203_);
lean_dec(v_head_1199_);
lean_dec(v_head_1195_);
lean_dec(v_head_1191_);
lean_dec(v_head_1187_);
lean_dec(v_head_1183_);
lean_dec(v_head_1179_);
lean_dec(v_head_1178_);
lean_dec(v_head_1174_);
lean_del_object(v___x_1172_);
lean_dec(v_head_1170_);
return v___x_1230_;
}
else
{
lean_object* v___x_1232_; 
lean_inc(v_head_1174_);
if (v_isShared_1173_ == 0)
{
lean_ctor_set(v___x_1172_, 1, v_tail_1169_);
lean_ctor_set(v___x_1172_, 0, v_head_1174_);
v___x_1232_ = v___x_1172_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1322_; 
v_reuseFailAlloc_1322_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1322_, 0, v_head_1174_);
lean_ctor_set(v_reuseFailAlloc_1322_, 1, v_tail_1169_);
v___x_1232_ = v_reuseFailAlloc_1322_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; uint8_t v___x_1241_; 
lean_inc(v_head_1170_);
v___x_1233_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1233_, 0, v_head_1170_);
lean_ctor_set(v___x_1233_, 1, v___x_1232_);
lean_inc(v_head_1207_);
v___x_1234_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1234_, 0, v_head_1207_);
lean_ctor_set(v___x_1234_, 1, v___x_1233_);
lean_inc(v_head_1203_);
v___x_1235_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1235_, 0, v_head_1203_);
lean_ctor_set(v___x_1235_, 1, v___x_1234_);
lean_inc(v_head_1199_);
v___x_1236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1236_, 0, v_head_1199_);
lean_ctor_set(v___x_1236_, 1, v___x_1235_);
lean_inc(v_head_1195_);
v___x_1237_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1237_, 0, v_head_1195_);
lean_ctor_set(v___x_1237_, 1, v___x_1236_);
lean_inc(v_head_1191_);
v___x_1238_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1238_, 0, v_head_1191_);
lean_ctor_set(v___x_1238_, 1, v___x_1237_);
lean_inc(v_head_1187_);
v___x_1239_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1239_, 0, v_head_1187_);
lean_ctor_set(v___x_1239_, 1, v___x_1238_);
lean_inc(v_head_1183_);
v___x_1240_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1240_, 0, v_head_1183_);
lean_ctor_set(v___x_1240_, 1, v___x_1239_);
v___x_1241_ = lp_HardPetal_HardPetal_checkTMinusRot(v_head_1178_, v_head_1179_, v___x_1240_);
if (v___x_1241_ == 0)
{
lean_dec(v_head_1207_);
lean_dec(v_head_1203_);
lean_dec(v_head_1199_);
lean_dec(v_head_1195_);
lean_dec(v_head_1191_);
lean_dec(v_head_1187_);
lean_dec(v_head_1183_);
lean_dec(v_head_1179_);
lean_dec(v_head_1178_);
lean_dec(v_head_1174_);
lean_dec(v_head_1170_);
return v___x_1241_;
}
else
{
lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; uint8_t v___x_1251_; 
lean_inc(v_head_1178_);
v___x_1242_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1242_, 0, v_head_1178_);
lean_ctor_set(v___x_1242_, 1, v_tail_1169_);
lean_inc(v_head_1174_);
v___x_1243_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1243_, 0, v_head_1174_);
lean_ctor_set(v___x_1243_, 1, v___x_1242_);
lean_inc(v_head_1170_);
v___x_1244_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1244_, 0, v_head_1170_);
lean_ctor_set(v___x_1244_, 1, v___x_1243_);
lean_inc(v_head_1207_);
v___x_1245_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1245_, 0, v_head_1207_);
lean_ctor_set(v___x_1245_, 1, v___x_1244_);
lean_inc(v_head_1203_);
v___x_1246_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1246_, 0, v_head_1203_);
lean_ctor_set(v___x_1246_, 1, v___x_1245_);
lean_inc(v_head_1199_);
v___x_1247_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1247_, 0, v_head_1199_);
lean_ctor_set(v___x_1247_, 1, v___x_1246_);
lean_inc(v_head_1195_);
v___x_1248_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1248_, 0, v_head_1195_);
lean_ctor_set(v___x_1248_, 1, v___x_1247_);
lean_inc(v_head_1191_);
v___x_1249_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1249_, 0, v_head_1191_);
lean_ctor_set(v___x_1249_, 1, v___x_1248_);
lean_inc(v_head_1187_);
v___x_1250_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1250_, 0, v_head_1187_);
lean_ctor_set(v___x_1250_, 1, v___x_1249_);
v___x_1251_ = lp_HardPetal_HardPetal_checkTMinusRot(v_head_1179_, v_head_1183_, v___x_1250_);
if (v___x_1251_ == 0)
{
lean_dec(v_head_1207_);
lean_dec(v_head_1203_);
lean_dec(v_head_1199_);
lean_dec(v_head_1195_);
lean_dec(v_head_1191_);
lean_dec(v_head_1187_);
lean_dec(v_head_1183_);
lean_dec(v_head_1179_);
lean_dec(v_head_1178_);
lean_dec(v_head_1174_);
lean_dec(v_head_1170_);
return v___x_1251_;
}
else
{
lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; uint8_t v___x_1261_; 
lean_inc(v_head_1179_);
v___x_1252_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1252_, 0, v_head_1179_);
lean_ctor_set(v___x_1252_, 1, v_tail_1169_);
lean_inc(v_head_1178_);
v___x_1253_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1253_, 0, v_head_1178_);
lean_ctor_set(v___x_1253_, 1, v___x_1252_);
lean_inc(v_head_1174_);
v___x_1254_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1254_, 0, v_head_1174_);
lean_ctor_set(v___x_1254_, 1, v___x_1253_);
lean_inc(v_head_1170_);
v___x_1255_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1255_, 0, v_head_1170_);
lean_ctor_set(v___x_1255_, 1, v___x_1254_);
lean_inc(v_head_1207_);
v___x_1256_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1256_, 0, v_head_1207_);
lean_ctor_set(v___x_1256_, 1, v___x_1255_);
lean_inc(v_head_1203_);
v___x_1257_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1257_, 0, v_head_1203_);
lean_ctor_set(v___x_1257_, 1, v___x_1256_);
lean_inc(v_head_1199_);
v___x_1258_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1258_, 0, v_head_1199_);
lean_ctor_set(v___x_1258_, 1, v___x_1257_);
lean_inc(v_head_1195_);
v___x_1259_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1259_, 0, v_head_1195_);
lean_ctor_set(v___x_1259_, 1, v___x_1258_);
lean_inc(v_head_1191_);
v___x_1260_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1260_, 0, v_head_1191_);
lean_ctor_set(v___x_1260_, 1, v___x_1259_);
v___x_1261_ = lp_HardPetal_HardPetal_checkTMinusRot(v_head_1183_, v_head_1187_, v___x_1260_);
if (v___x_1261_ == 0)
{
lean_dec(v_head_1207_);
lean_dec(v_head_1203_);
lean_dec(v_head_1199_);
lean_dec(v_head_1195_);
lean_dec(v_head_1191_);
lean_dec(v_head_1187_);
lean_dec(v_head_1183_);
lean_dec(v_head_1179_);
lean_dec(v_head_1178_);
lean_dec(v_head_1174_);
lean_dec(v_head_1170_);
return v___x_1261_;
}
else
{
lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; uint8_t v___x_1271_; 
lean_inc(v_head_1183_);
v___x_1262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1262_, 0, v_head_1183_);
lean_ctor_set(v___x_1262_, 1, v_tail_1169_);
lean_inc(v_head_1179_);
v___x_1263_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1263_, 0, v_head_1179_);
lean_ctor_set(v___x_1263_, 1, v___x_1262_);
lean_inc(v_head_1178_);
v___x_1264_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1264_, 0, v_head_1178_);
lean_ctor_set(v___x_1264_, 1, v___x_1263_);
lean_inc(v_head_1174_);
v___x_1265_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1265_, 0, v_head_1174_);
lean_ctor_set(v___x_1265_, 1, v___x_1264_);
lean_inc(v_head_1170_);
v___x_1266_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1266_, 0, v_head_1170_);
lean_ctor_set(v___x_1266_, 1, v___x_1265_);
lean_inc(v_head_1207_);
v___x_1267_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1267_, 0, v_head_1207_);
lean_ctor_set(v___x_1267_, 1, v___x_1266_);
lean_inc(v_head_1203_);
v___x_1268_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1268_, 0, v_head_1203_);
lean_ctor_set(v___x_1268_, 1, v___x_1267_);
lean_inc(v_head_1199_);
v___x_1269_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1269_, 0, v_head_1199_);
lean_ctor_set(v___x_1269_, 1, v___x_1268_);
lean_inc(v_head_1195_);
v___x_1270_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1270_, 0, v_head_1195_);
lean_ctor_set(v___x_1270_, 1, v___x_1269_);
v___x_1271_ = lp_HardPetal_HardPetal_checkTMinusRot(v_head_1187_, v_head_1191_, v___x_1270_);
if (v___x_1271_ == 0)
{
lean_dec(v_head_1207_);
lean_dec(v_head_1203_);
lean_dec(v_head_1199_);
lean_dec(v_head_1195_);
lean_dec(v_head_1191_);
lean_dec(v_head_1187_);
lean_dec(v_head_1183_);
lean_dec(v_head_1179_);
lean_dec(v_head_1178_);
lean_dec(v_head_1174_);
lean_dec(v_head_1170_);
return v___x_1271_;
}
else
{
lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; uint8_t v___x_1281_; 
lean_inc(v_head_1187_);
v___x_1272_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1272_, 0, v_head_1187_);
lean_ctor_set(v___x_1272_, 1, v_tail_1169_);
lean_inc(v_head_1183_);
v___x_1273_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1273_, 0, v_head_1183_);
lean_ctor_set(v___x_1273_, 1, v___x_1272_);
lean_inc(v_head_1179_);
v___x_1274_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1274_, 0, v_head_1179_);
lean_ctor_set(v___x_1274_, 1, v___x_1273_);
lean_inc(v_head_1178_);
v___x_1275_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1275_, 0, v_head_1178_);
lean_ctor_set(v___x_1275_, 1, v___x_1274_);
lean_inc(v_head_1174_);
v___x_1276_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1276_, 0, v_head_1174_);
lean_ctor_set(v___x_1276_, 1, v___x_1275_);
lean_inc(v_head_1170_);
v___x_1277_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1277_, 0, v_head_1170_);
lean_ctor_set(v___x_1277_, 1, v___x_1276_);
lean_inc(v_head_1207_);
v___x_1278_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1278_, 0, v_head_1207_);
lean_ctor_set(v___x_1278_, 1, v___x_1277_);
lean_inc(v_head_1203_);
v___x_1279_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1279_, 0, v_head_1203_);
lean_ctor_set(v___x_1279_, 1, v___x_1278_);
lean_inc(v_head_1199_);
v___x_1280_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1280_, 0, v_head_1199_);
lean_ctor_set(v___x_1280_, 1, v___x_1279_);
v___x_1281_ = lp_HardPetal_HardPetal_checkTMinusRot(v_head_1191_, v_head_1195_, v___x_1280_);
if (v___x_1281_ == 0)
{
lean_dec(v_head_1207_);
lean_dec(v_head_1203_);
lean_dec(v_head_1199_);
lean_dec(v_head_1195_);
lean_dec(v_head_1191_);
lean_dec(v_head_1187_);
lean_dec(v_head_1183_);
lean_dec(v_head_1179_);
lean_dec(v_head_1178_);
lean_dec(v_head_1174_);
lean_dec(v_head_1170_);
return v___x_1281_;
}
else
{
lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; uint8_t v___x_1291_; 
lean_inc(v_head_1191_);
v___x_1282_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1282_, 0, v_head_1191_);
lean_ctor_set(v___x_1282_, 1, v_tail_1169_);
lean_inc(v_head_1187_);
v___x_1283_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1283_, 0, v_head_1187_);
lean_ctor_set(v___x_1283_, 1, v___x_1282_);
lean_inc(v_head_1183_);
v___x_1284_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1284_, 0, v_head_1183_);
lean_ctor_set(v___x_1284_, 1, v___x_1283_);
lean_inc(v_head_1179_);
v___x_1285_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1285_, 0, v_head_1179_);
lean_ctor_set(v___x_1285_, 1, v___x_1284_);
lean_inc(v_head_1178_);
v___x_1286_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1286_, 0, v_head_1178_);
lean_ctor_set(v___x_1286_, 1, v___x_1285_);
lean_inc(v_head_1174_);
v___x_1287_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1287_, 0, v_head_1174_);
lean_ctor_set(v___x_1287_, 1, v___x_1286_);
lean_inc(v_head_1170_);
v___x_1288_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1288_, 0, v_head_1170_);
lean_ctor_set(v___x_1288_, 1, v___x_1287_);
lean_inc(v_head_1207_);
v___x_1289_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1289_, 0, v_head_1207_);
lean_ctor_set(v___x_1289_, 1, v___x_1288_);
lean_inc(v_head_1203_);
v___x_1290_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1290_, 0, v_head_1203_);
lean_ctor_set(v___x_1290_, 1, v___x_1289_);
v___x_1291_ = lp_HardPetal_HardPetal_checkTMinusRot(v_head_1195_, v_head_1199_, v___x_1290_);
if (v___x_1291_ == 0)
{
lean_dec(v_head_1207_);
lean_dec(v_head_1203_);
lean_dec(v_head_1199_);
lean_dec(v_head_1195_);
lean_dec(v_head_1191_);
lean_dec(v_head_1187_);
lean_dec(v_head_1183_);
lean_dec(v_head_1179_);
lean_dec(v_head_1178_);
lean_dec(v_head_1174_);
lean_dec(v_head_1170_);
return v___x_1291_;
}
else
{
lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; uint8_t v___x_1301_; 
lean_inc(v_head_1195_);
v___x_1292_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1292_, 0, v_head_1195_);
lean_ctor_set(v___x_1292_, 1, v_tail_1169_);
lean_inc(v_head_1191_);
v___x_1293_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1293_, 0, v_head_1191_);
lean_ctor_set(v___x_1293_, 1, v___x_1292_);
lean_inc(v_head_1187_);
v___x_1294_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1294_, 0, v_head_1187_);
lean_ctor_set(v___x_1294_, 1, v___x_1293_);
lean_inc(v_head_1183_);
v___x_1295_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1295_, 0, v_head_1183_);
lean_ctor_set(v___x_1295_, 1, v___x_1294_);
lean_inc(v_head_1179_);
v___x_1296_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1296_, 0, v_head_1179_);
lean_ctor_set(v___x_1296_, 1, v___x_1295_);
lean_inc(v_head_1178_);
v___x_1297_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1297_, 0, v_head_1178_);
lean_ctor_set(v___x_1297_, 1, v___x_1296_);
lean_inc(v_head_1174_);
v___x_1298_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1298_, 0, v_head_1174_);
lean_ctor_set(v___x_1298_, 1, v___x_1297_);
lean_inc(v_head_1170_);
v___x_1299_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1299_, 0, v_head_1170_);
lean_ctor_set(v___x_1299_, 1, v___x_1298_);
lean_inc(v_head_1207_);
v___x_1300_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1300_, 0, v_head_1207_);
lean_ctor_set(v___x_1300_, 1, v___x_1299_);
v___x_1301_ = lp_HardPetal_HardPetal_checkTMinusRot(v_head_1199_, v_head_1203_, v___x_1300_);
if (v___x_1301_ == 0)
{
lean_dec(v_head_1207_);
lean_dec(v_head_1203_);
lean_dec(v_head_1199_);
lean_dec(v_head_1195_);
lean_dec(v_head_1191_);
lean_dec(v_head_1187_);
lean_dec(v_head_1183_);
lean_dec(v_head_1179_);
lean_dec(v_head_1178_);
lean_dec(v_head_1174_);
lean_dec(v_head_1170_);
return v___x_1301_;
}
else
{
lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; uint8_t v___x_1311_; 
lean_inc(v_head_1199_);
v___x_1302_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1302_, 0, v_head_1199_);
lean_ctor_set(v___x_1302_, 1, v_tail_1169_);
lean_inc(v_head_1195_);
v___x_1303_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1303_, 0, v_head_1195_);
lean_ctor_set(v___x_1303_, 1, v___x_1302_);
lean_inc(v_head_1191_);
v___x_1304_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1304_, 0, v_head_1191_);
lean_ctor_set(v___x_1304_, 1, v___x_1303_);
lean_inc(v_head_1187_);
v___x_1305_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1305_, 0, v_head_1187_);
lean_ctor_set(v___x_1305_, 1, v___x_1304_);
lean_inc(v_head_1183_);
v___x_1306_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1306_, 0, v_head_1183_);
lean_ctor_set(v___x_1306_, 1, v___x_1305_);
lean_inc(v_head_1179_);
v___x_1307_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1307_, 0, v_head_1179_);
lean_ctor_set(v___x_1307_, 1, v___x_1306_);
lean_inc(v_head_1178_);
v___x_1308_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1308_, 0, v_head_1178_);
lean_ctor_set(v___x_1308_, 1, v___x_1307_);
lean_inc(v_head_1174_);
v___x_1309_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1309_, 0, v_head_1174_);
lean_ctor_set(v___x_1309_, 1, v___x_1308_);
lean_inc(v_head_1170_);
v___x_1310_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1310_, 0, v_head_1170_);
lean_ctor_set(v___x_1310_, 1, v___x_1309_);
v___x_1311_ = lp_HardPetal_HardPetal_checkTMinusRot(v_head_1203_, v_head_1207_, v___x_1310_);
if (v___x_1311_ == 0)
{
lean_dec(v_head_1207_);
lean_dec(v_head_1203_);
lean_dec(v_head_1199_);
lean_dec(v_head_1195_);
lean_dec(v_head_1191_);
lean_dec(v_head_1187_);
lean_dec(v_head_1183_);
lean_dec(v_head_1179_);
lean_dec(v_head_1178_);
lean_dec(v_head_1174_);
lean_dec(v_head_1170_);
return v___x_1311_;
}
else
{
lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; uint8_t v___x_1321_; 
v___x_1312_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1312_, 0, v_head_1203_);
lean_ctor_set(v___x_1312_, 1, v_tail_1169_);
v___x_1313_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1313_, 0, v_head_1199_);
lean_ctor_set(v___x_1313_, 1, v___x_1312_);
v___x_1314_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1314_, 0, v_head_1195_);
lean_ctor_set(v___x_1314_, 1, v___x_1313_);
v___x_1315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1315_, 0, v_head_1191_);
lean_ctor_set(v___x_1315_, 1, v___x_1314_);
v___x_1316_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1316_, 0, v_head_1187_);
lean_ctor_set(v___x_1316_, 1, v___x_1315_);
v___x_1317_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1317_, 0, v_head_1183_);
lean_ctor_set(v___x_1317_, 1, v___x_1316_);
v___x_1318_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1318_, 0, v_head_1179_);
lean_ctor_set(v___x_1318_, 1, v___x_1317_);
v___x_1319_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1319_, 0, v_head_1178_);
lean_ctor_set(v___x_1319_, 1, v___x_1318_);
v___x_1320_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1320_, 0, v_head_1174_);
lean_ctor_set(v___x_1320_, 1, v___x_1319_);
v___x_1321_ = lp_HardPetal_HardPetal_checkTMinusRot(v_head_1207_, v_head_1170_, v___x_1320_);
lean_dec(v_head_1170_);
lean_dec(v_head_1207_);
return v___x_1321_;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
else
{
uint8_t v___x_1352_; 
lean_dec(v_tail_1169_);
lean_dec_ref_known(v_tail_1168_, 2);
lean_dec_ref_known(v_tail_1167_, 2);
lean_dec_ref_known(v_tail_1166_, 2);
lean_dec_ref_known(v_tail_1165_, 2);
lean_dec_ref_known(v_tail_1164_, 2);
lean_dec_ref_known(v_tail_1163_, 2);
lean_dec_ref_known(v_tail_1162_, 2);
lean_dec_ref_known(v_tail_1161_, 2);
lean_dec_ref_known(v_tail_1160_, 2);
lean_dec_ref_known(v_tail_1159_, 2);
lean_dec_ref_known(v_x_1158_, 2);
v___x_1352_ = 0;
return v___x_1352_;
}
}
else
{
uint8_t v___x_1353_; 
lean_dec(v_tail_1168_);
lean_dec_ref_known(v_tail_1167_, 2);
lean_dec_ref_known(v_tail_1166_, 2);
lean_dec_ref_known(v_tail_1165_, 2);
lean_dec_ref_known(v_tail_1164_, 2);
lean_dec_ref_known(v_tail_1163_, 2);
lean_dec_ref_known(v_tail_1162_, 2);
lean_dec_ref_known(v_tail_1161_, 2);
lean_dec_ref_known(v_tail_1160_, 2);
lean_dec_ref_known(v_tail_1159_, 2);
lean_dec_ref_known(v_x_1158_, 2);
v___x_1353_ = 0;
return v___x_1353_;
}
}
else
{
uint8_t v___x_1354_; 
lean_dec_ref_known(v_tail_1166_, 2);
lean_dec(v_tail_1167_);
lean_dec_ref_known(v_tail_1165_, 2);
lean_dec_ref_known(v_tail_1164_, 2);
lean_dec_ref_known(v_tail_1163_, 2);
lean_dec_ref_known(v_tail_1162_, 2);
lean_dec_ref_known(v_tail_1161_, 2);
lean_dec_ref_known(v_tail_1160_, 2);
lean_dec_ref_known(v_tail_1159_, 2);
lean_dec_ref_known(v_x_1158_, 2);
v___x_1354_ = 0;
return v___x_1354_;
}
}
else
{
uint8_t v___x_1355_; 
lean_dec_ref_known(v_tail_1165_, 2);
lean_dec(v_tail_1166_);
lean_dec_ref_known(v_tail_1164_, 2);
lean_dec_ref_known(v_tail_1163_, 2);
lean_dec_ref_known(v_tail_1162_, 2);
lean_dec_ref_known(v_tail_1161_, 2);
lean_dec_ref_known(v_tail_1160_, 2);
lean_dec_ref_known(v_tail_1159_, 2);
lean_dec_ref_known(v_x_1158_, 2);
v___x_1355_ = 0;
return v___x_1355_;
}
}
else
{
uint8_t v___x_1356_; 
lean_dec(v_tail_1165_);
lean_dec_ref_known(v_tail_1164_, 2);
lean_dec_ref_known(v_tail_1163_, 2);
lean_dec_ref_known(v_tail_1162_, 2);
lean_dec_ref_known(v_tail_1161_, 2);
lean_dec_ref_known(v_tail_1160_, 2);
lean_dec_ref_known(v_tail_1159_, 2);
lean_dec_ref_known(v_x_1158_, 2);
v___x_1356_ = 0;
return v___x_1356_;
}
}
else
{
uint8_t v___x_1357_; 
lean_dec_ref_known(v_tail_1163_, 2);
lean_dec(v_tail_1164_);
lean_dec_ref_known(v_tail_1162_, 2);
lean_dec_ref_known(v_tail_1161_, 2);
lean_dec_ref_known(v_tail_1160_, 2);
lean_dec_ref_known(v_tail_1159_, 2);
lean_dec_ref_known(v_x_1158_, 2);
v___x_1357_ = 0;
return v___x_1357_;
}
}
else
{
uint8_t v___x_1358_; 
lean_dec(v_tail_1163_);
lean_dec_ref_known(v_tail_1162_, 2);
lean_dec_ref_known(v_tail_1161_, 2);
lean_dec_ref_known(v_tail_1160_, 2);
lean_dec_ref_known(v_tail_1159_, 2);
lean_dec_ref_known(v_x_1158_, 2);
v___x_1358_ = 0;
return v___x_1358_;
}
}
else
{
uint8_t v___x_1359_; 
lean_dec_ref_known(v_tail_1161_, 2);
lean_dec(v_tail_1162_);
lean_dec_ref_known(v_tail_1160_, 2);
lean_dec_ref_known(v_tail_1159_, 2);
lean_dec_ref_known(v_x_1158_, 2);
v___x_1359_ = 0;
return v___x_1359_;
}
}
else
{
uint8_t v___x_1360_; 
lean_dec_ref_known(v_tail_1160_, 2);
lean_dec(v_tail_1161_);
lean_dec_ref_known(v_tail_1159_, 2);
lean_dec_ref_known(v_x_1158_, 2);
v___x_1360_ = 0;
return v___x_1360_;
}
}
else
{
uint8_t v___x_1361_; 
lean_dec(v_tail_1160_);
lean_dec_ref_known(v_tail_1159_, 2);
lean_dec_ref_known(v_x_1158_, 2);
v___x_1361_ = 0;
return v___x_1361_;
}
}
else
{
uint8_t v___x_1362_; 
lean_dec(v_tail_1159_);
lean_dec_ref_known(v_x_1158_, 2);
v___x_1362_ = 0;
return v___x_1362_;
}
}
else
{
uint8_t v___x_1363_; 
lean_dec(v_x_1158_);
v___x_1363_ = 0;
return v___x_1363_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_checkAllTMinus11___boxed(lean_object* v_x_1364_){
_start:
{
uint8_t v_res_1365_; lean_object* v_r_1366_; 
v_res_1365_ = lp_HardPetal_HardPetal_checkAllTMinus11(v_x_1364_);
v_r_1366_ = lean_box(v_res_1365_);
return v_r_1366_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_tPlusFast_spec__0(lean_object* v_m_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_){
_start:
{
if (lean_obj_tag(v_a_1368_) == 0)
{
lean_object* v___x_1370_; 
v___x_1370_ = l_List_reverse___redArg(v_a_1369_);
return v___x_1370_;
}
else
{
lean_object* v_head_1371_; lean_object* v_tail_1372_; lean_object* v___x_1374_; uint8_t v_isShared_1375_; uint8_t v_isSharedCheck_1385_; 
v_head_1371_ = lean_ctor_get(v_a_1368_, 0);
v_tail_1372_ = lean_ctor_get(v_a_1368_, 1);
v_isSharedCheck_1385_ = !lean_is_exclusive(v_a_1368_);
if (v_isSharedCheck_1385_ == 0)
{
v___x_1374_ = v_a_1368_;
v_isShared_1375_ = v_isSharedCheck_1385_;
goto v_resetjp_1373_;
}
else
{
lean_inc(v_tail_1372_);
lean_inc(v_head_1371_);
lean_dec(v_a_1368_);
v___x_1374_ = lean_box(0);
v_isShared_1375_ = v_isSharedCheck_1385_;
goto v_resetjp_1373_;
}
v_resetjp_1373_:
{
lean_object* v___y_1377_; uint8_t v___x_1382_; 
v___x_1382_ = lean_nat_dec_le(v_m_1367_, v_head_1371_);
if (v___x_1382_ == 0)
{
v___y_1377_ = v_head_1371_;
goto v___jp_1376_;
}
else
{
lean_object* v___x_1383_; lean_object* v___x_1384_; 
v___x_1383_ = lean_unsigned_to_nat(2u);
v___x_1384_ = lean_nat_add(v_head_1371_, v___x_1383_);
lean_dec(v_head_1371_);
v___y_1377_ = v___x_1384_;
goto v___jp_1376_;
}
v___jp_1376_:
{
lean_object* v___x_1379_; 
if (v_isShared_1375_ == 0)
{
lean_ctor_set(v___x_1374_, 1, v_a_1369_);
lean_ctor_set(v___x_1374_, 0, v___y_1377_);
v___x_1379_ = v___x_1374_;
goto v_reusejp_1378_;
}
else
{
lean_object* v_reuseFailAlloc_1381_; 
v_reuseFailAlloc_1381_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1381_, 0, v___y_1377_);
lean_ctor_set(v_reuseFailAlloc_1381_, 1, v_a_1369_);
v___x_1379_ = v_reuseFailAlloc_1381_;
goto v_reusejp_1378_;
}
v_reusejp_1378_:
{
v_a_1368_ = v_tail_1372_;
v_a_1369_ = v___x_1379_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_tPlusFast_spec__0___boxed(lean_object* v_m_1386_, lean_object* v_a_1387_, lean_object* v_a_1388_){
_start:
{
lean_object* v_res_1389_; 
v_res_1389_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_tPlusFast_spec__0(v_m_1386_, v_a_1387_, v_a_1388_);
lean_dec(v_m_1386_);
return v_res_1389_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_tPlusFast(lean_object* v_u_1392_, lean_object* v_j_1393_, lean_object* v_m_1394_, uint8_t v_rev_1395_){
_start:
{
lean_object* v___x_1396_; lean_object* v_gp_1397_; lean_object* v___y_1399_; 
v___x_1396_ = lean_box(0);
v_gp_1397_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_tPlusFast_spec__0(v_m_1394_, v_u_1392_, v___x_1396_);
if (v_rev_1395_ == 0)
{
lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; 
v___x_1405_ = lean_unsigned_to_nat(1u);
v___x_1406_ = lean_nat_add(v_m_1394_, v___x_1405_);
v___x_1407_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1407_, 0, v___x_1406_);
lean_ctor_set(v___x_1407_, 1, v___x_1396_);
v___x_1408_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1408_, 0, v_m_1394_);
lean_ctor_set(v___x_1408_, 1, v___x_1407_);
v___y_1399_ = v___x_1408_;
goto v___jp_1398_;
}
else
{
lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; 
v___x_1409_ = lean_unsigned_to_nat(1u);
v___x_1410_ = lean_nat_add(v_m_1394_, v___x_1409_);
v___x_1411_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1411_, 0, v_m_1394_);
lean_ctor_set(v___x_1411_, 1, v___x_1396_);
v___x_1412_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1412_, 0, v___x_1410_);
lean_ctor_set(v___x_1412_, 1, v___x_1411_);
v___y_1399_ = v___x_1412_;
goto v___jp_1398_;
}
v___jp_1398_:
{
lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; 
v___x_1400_ = ((lean_object*)(lp_HardPetal_HardPetal_tPlusFast___closed__0));
lean_inc(v_j_1393_);
lean_inc(v_gp_1397_);
v___x_1401_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v_gp_1397_, v_gp_1397_, v_j_1393_, v___x_1400_);
v___x_1402_ = l_List_appendTR___redArg(v___x_1401_, v___y_1399_);
v___x_1403_ = l_List_drop___redArg(v_j_1393_, v_gp_1397_);
lean_dec(v_gp_1397_);
v___x_1404_ = l_List_appendTR___redArg(v___x_1402_, v___x_1403_);
return v___x_1404_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_tPlusFast___boxed(lean_object* v_u_1413_, lean_object* v_j_1414_, lean_object* v_m_1415_, lean_object* v_rev_1416_){
_start:
{
uint8_t v_rev_boxed_1417_; lean_object* v_res_1418_; 
v_rev_boxed_1417_ = lean_unbox(v_rev_1416_);
v_res_1418_ = lp_HardPetal_HardPetal_tPlusFast(v_u_1413_, v_j_1414_, v_m_1415_, v_rev_boxed_1417_);
return v_res_1418_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_checkAll18X_spec__0(lean_object* v_r_1419_, lean_object* v_a_1420_, lean_object* v_a_1421_){
_start:
{
if (lean_obj_tag(v_a_1420_) == 0)
{
lean_object* v___x_1422_; 
v___x_1422_ = l_List_reverse___redArg(v_a_1421_);
return v___x_1422_;
}
else
{
lean_object* v_head_1423_; lean_object* v_tail_1424_; lean_object* v___x_1426_; uint8_t v_isShared_1427_; uint8_t v_isSharedCheck_1435_; 
v_head_1423_ = lean_ctor_get(v_a_1420_, 0);
v_tail_1424_ = lean_ctor_get(v_a_1420_, 1);
v_isSharedCheck_1435_ = !lean_is_exclusive(v_a_1420_);
if (v_isSharedCheck_1435_ == 0)
{
v___x_1426_ = v_a_1420_;
v_isShared_1427_ = v_isSharedCheck_1435_;
goto v_resetjp_1425_;
}
else
{
lean_inc(v_tail_1424_);
lean_inc(v_head_1423_);
lean_dec(v_a_1420_);
v___x_1426_ = lean_box(0);
v_isShared_1427_ = v_isSharedCheck_1435_;
goto v_resetjp_1425_;
}
v_resetjp_1425_:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1432_; 
v___x_1428_ = lean_nat_add(v_head_1423_, v_r_1419_);
lean_dec(v_head_1423_);
v___x_1429_ = lean_unsigned_to_nat(11u);
v___x_1430_ = lean_nat_mod(v___x_1428_, v___x_1429_);
lean_dec(v___x_1428_);
if (v_isShared_1427_ == 0)
{
lean_ctor_set(v___x_1426_, 1, v_a_1421_);
lean_ctor_set(v___x_1426_, 0, v___x_1430_);
v___x_1432_ = v___x_1426_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v___x_1430_);
lean_ctor_set(v_reuseFailAlloc_1434_, 1, v_a_1421_);
v___x_1432_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
v_a_1420_ = v_tail_1424_;
v_a_1421_ = v___x_1432_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_checkAll18X_spec__0___boxed(lean_object* v_r_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_){
_start:
{
lean_object* v_res_1439_; 
v_res_1439_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_checkAll18X_spec__0(v_r_1436_, v_a_1437_, v_a_1438_);
lean_dec(v_r_1436_);
return v_res_1439_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__1(lean_object* v_y_1440_, lean_object* v_x_1441_){
_start:
{
if (lean_obj_tag(v_x_1441_) == 0)
{
uint8_t v___x_1442_; 
lean_dec(v_y_1440_);
v___x_1442_ = 1;
return v___x_1442_;
}
else
{
lean_object* v_head_1443_; lean_object* v_tail_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; uint8_t v___x_1447_; 
v_head_1443_ = lean_ctor_get(v_x_1441_, 0);
v_tail_1444_ = lean_ctor_get(v_x_1441_, 1);
v___x_1445_ = lean_box(0);
lean_inc(v_y_1440_);
v___x_1446_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_checkAll18X_spec__0(v_head_1443_, v_y_1440_, v___x_1445_);
v___x_1447_ = lp_HardPetal_HardPetal_hasXAnyRot11Ultra(v___x_1446_);
if (v___x_1447_ == 0)
{
v_x_1441_ = v_tail_1444_;
goto _start;
}
else
{
uint8_t v___x_1449_; 
lean_dec(v_y_1440_);
v___x_1449_ = 0;
return v___x_1449_;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__1___boxed(lean_object* v_y_1450_, lean_object* v_x_1451_){
_start:
{
uint8_t v_res_1452_; lean_object* v_r_1453_; 
v_res_1452_ = lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__1(v_y_1450_, v_x_1451_);
lean_dec(v_x_1451_);
v_r_1453_ = lean_box(v_res_1452_);
return v_r_1453_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2(lean_object* v_fst_1487_, lean_object* v_j_1488_, lean_object* v_snd_1489_, lean_object* v_x_1490_){
_start:
{
if (lean_obj_tag(v_x_1490_) == 0)
{
uint8_t v___x_1491_; 
lean_dec(v_snd_1489_);
lean_dec(v_j_1488_);
lean_dec(v_fst_1487_);
v___x_1491_ = 1;
return v___x_1491_;
}
else
{
lean_object* v_head_1492_; lean_object* v_tail_1493_; uint8_t v___x_1494_; lean_object* v_y_1495_; lean_object* v___x_1496_; uint8_t v___x_1497_; 
v_head_1492_ = lean_ctor_get(v_x_1490_, 0);
v_tail_1493_ = lean_ctor_get(v_x_1490_, 1);
v___x_1494_ = lean_unbox(v_head_1492_);
lean_inc(v_snd_1489_);
lean_inc(v_j_1488_);
lean_inc(v_fst_1487_);
v_y_1495_ = lp_HardPetal_HardPetal_tPlusFast(v_fst_1487_, v_j_1488_, v_snd_1489_, v___x_1494_);
v___x_1496_ = ((lean_object*)(lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__10));
v___x_1497_ = lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__1(v_y_1495_, v___x_1496_);
if (v___x_1497_ == 0)
{
lean_dec(v_snd_1489_);
lean_dec(v_j_1488_);
lean_dec(v_fst_1487_);
return v___x_1497_;
}
else
{
v_x_1490_ = v_tail_1493_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___boxed(lean_object* v_fst_1499_, lean_object* v_j_1500_, lean_object* v_snd_1501_, lean_object* v_x_1502_){
_start:
{
uint8_t v_res_1503_; lean_object* v_r_1504_; 
v_res_1503_ = lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2(v_fst_1499_, v_j_1500_, v_snd_1501_, v_x_1502_);
lean_dec(v_x_1502_);
v_r_1504_ = lean_box(v_res_1503_);
return v_r_1504_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__3(lean_object* v_fst_1513_, lean_object* v_snd_1514_, lean_object* v_x_1515_){
_start:
{
if (lean_obj_tag(v_x_1515_) == 0)
{
uint8_t v___x_1516_; 
lean_dec(v_snd_1514_);
lean_dec(v_fst_1513_);
v___x_1516_ = 1;
return v___x_1516_;
}
else
{
lean_object* v_head_1517_; lean_object* v_tail_1518_; lean_object* v___x_1519_; uint8_t v___x_1520_; 
v_head_1517_ = lean_ctor_get(v_x_1515_, 0);
lean_inc(v_head_1517_);
v_tail_1518_ = lean_ctor_get(v_x_1515_, 1);
lean_inc(v_tail_1518_);
lean_dec_ref_known(v_x_1515_, 2);
v___x_1519_ = ((lean_object*)(lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__3___closed__1));
lean_inc(v_snd_1514_);
lean_inc(v_fst_1513_);
v___x_1520_ = lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2(v_fst_1513_, v_head_1517_, v_snd_1514_, v___x_1519_);
if (v___x_1520_ == 0)
{
lean_dec(v_tail_1518_);
lean_dec(v_snd_1514_);
lean_dec(v_fst_1513_);
return v___x_1520_;
}
else
{
v_x_1515_ = v_tail_1518_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__3___boxed(lean_object* v_fst_1522_, lean_object* v_snd_1523_, lean_object* v_x_1524_){
_start:
{
uint8_t v_res_1525_; lean_object* v_r_1526_; 
v_res_1525_ = lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__3(v_fst_1522_, v_snd_1523_, v_x_1524_);
v_r_1526_ = lean_box(v_res_1525_);
return v_r_1526_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4(lean_object* v_x_1554_){
_start:
{
if (lean_obj_tag(v_x_1554_) == 0)
{
uint8_t v___x_1555_; 
v___x_1555_ = 1;
return v___x_1555_;
}
else
{
lean_object* v_head_1556_; lean_object* v_tail_1557_; lean_object* v_fst_1558_; lean_object* v_snd_1559_; lean_object* v___x_1560_; uint8_t v___x_1561_; 
v_head_1556_ = lean_ctor_get(v_x_1554_, 0);
lean_inc(v_head_1556_);
v_tail_1557_ = lean_ctor_get(v_x_1554_, 1);
lean_inc(v_tail_1557_);
lean_dec_ref_known(v_x_1554_, 2);
v_fst_1558_ = lean_ctor_get(v_head_1556_, 0);
lean_inc(v_fst_1558_);
v_snd_1559_ = lean_ctor_get(v_head_1556_, 1);
lean_inc(v_snd_1559_);
lean_dec(v_head_1556_);
v___x_1560_ = ((lean_object*)(lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__8));
v___x_1561_ = lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__3(v_fst_1558_, v_snd_1559_, v___x_1560_);
if (v___x_1561_ == 0)
{
lean_dec(v_tail_1557_);
return v___x_1561_;
}
else
{
v_x_1554_ = v_tail_1557_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___boxed(lean_object* v_x_1563_){
_start:
{
uint8_t v_res_1564_; lean_object* v_r_1565_; 
v_res_1564_ = lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4(v_x_1563_);
v_r_1565_ = lean_box(v_res_1564_);
return v_r_1565_;
}
}
static uint8_t _init_lp_HardPetal_HardPetal_checkAll18X___closed__0(void){
_start:
{
lean_object* v___x_1566_; uint8_t v___x_1567_; 
v___x_1566_ = lp_HardPetal_HardPetal_gammaUM18;
v___x_1567_ = lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4(v___x_1566_);
return v___x_1567_;
}
}
static uint8_t _init_lp_HardPetal_HardPetal_checkAll18X(void){
_start:
{
uint8_t v___x_1568_; 
v___x_1568_ = lean_uint8_once(&lp_HardPetal_HardPetal_checkAll18X___closed__0, &lp_HardPetal_HardPetal_checkAll18X___closed__0_once, _init_lp_HardPetal_HardPetal_checkAll18X___closed__0);
return v___x_1568_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__0(lean_object* v_y_1569_, lean_object* v_x_1570_){
_start:
{
if (lean_obj_tag(v_x_1570_) == 0)
{
uint8_t v___x_1571_; 
lean_dec(v_y_1569_);
v___x_1571_ = 1;
return v___x_1571_;
}
else
{
lean_object* v_head_1572_; lean_object* v_tail_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; uint8_t v___x_1576_; 
v_head_1572_ = lean_ctor_get(v_x_1570_, 0);
v_tail_1573_ = lean_ctor_get(v_x_1570_, 1);
v___x_1574_ = lean_box(0);
lean_inc(v_y_1569_);
v___x_1575_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_checkAll18X_spec__0(v_head_1572_, v_y_1569_, v___x_1574_);
v___x_1576_ = lp_HardPetal_HardPetal_checkAllTMinus11(v___x_1575_);
if (v___x_1576_ == 0)
{
lean_dec(v_y_1569_);
return v___x_1576_;
}
else
{
v_x_1570_ = v_tail_1573_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__0___boxed(lean_object* v_y_1578_, lean_object* v_x_1579_){
_start:
{
uint8_t v_res_1580_; lean_object* v_r_1581_; 
v_res_1580_ = lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__0(v_y_1578_, v_x_1579_);
lean_dec(v_x_1579_);
v_r_1581_ = lean_box(v_res_1580_);
return v_r_1581_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__1(lean_object* v_fst_1582_, lean_object* v_j_1583_, lean_object* v_snd_1584_, lean_object* v_x_1585_){
_start:
{
if (lean_obj_tag(v_x_1585_) == 0)
{
uint8_t v___x_1586_; 
lean_dec(v_snd_1584_);
lean_dec(v_j_1583_);
lean_dec(v_fst_1582_);
v___x_1586_ = 1;
return v___x_1586_;
}
else
{
lean_object* v_head_1587_; lean_object* v_tail_1588_; uint8_t v___x_1589_; lean_object* v_y_1590_; lean_object* v___x_1591_; uint8_t v___x_1592_; 
v_head_1587_ = lean_ctor_get(v_x_1585_, 0);
v_tail_1588_ = lean_ctor_get(v_x_1585_, 1);
v___x_1589_ = lean_unbox(v_head_1587_);
lean_inc(v_snd_1584_);
lean_inc(v_j_1583_);
lean_inc(v_fst_1582_);
v_y_1590_ = lp_HardPetal_HardPetal_tPlusFast(v_fst_1582_, v_j_1583_, v_snd_1584_, v___x_1589_);
v___x_1591_ = ((lean_object*)(lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__2___closed__10));
v___x_1592_ = lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__0(v_y_1590_, v___x_1591_);
if (v___x_1592_ == 0)
{
lean_dec(v_snd_1584_);
lean_dec(v_j_1583_);
lean_dec(v_fst_1582_);
return v___x_1592_;
}
else
{
v_x_1585_ = v_tail_1588_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__1___boxed(lean_object* v_fst_1594_, lean_object* v_j_1595_, lean_object* v_snd_1596_, lean_object* v_x_1597_){
_start:
{
uint8_t v_res_1598_; lean_object* v_r_1599_; 
v_res_1598_ = lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__1(v_fst_1594_, v_j_1595_, v_snd_1596_, v_x_1597_);
lean_dec(v_x_1597_);
v_r_1599_ = lean_box(v_res_1598_);
return v_r_1599_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__2(lean_object* v_fst_1600_, lean_object* v_snd_1601_, lean_object* v_x_1602_){
_start:
{
if (lean_obj_tag(v_x_1602_) == 0)
{
uint8_t v___x_1603_; 
lean_dec(v_snd_1601_);
lean_dec(v_fst_1600_);
v___x_1603_ = 1;
return v___x_1603_;
}
else
{
lean_object* v_head_1604_; lean_object* v_tail_1605_; lean_object* v___x_1606_; uint8_t v___x_1607_; 
v_head_1604_ = lean_ctor_get(v_x_1602_, 0);
lean_inc(v_head_1604_);
v_tail_1605_ = lean_ctor_get(v_x_1602_, 1);
lean_inc(v_tail_1605_);
lean_dec_ref_known(v_x_1602_, 2);
v___x_1606_ = ((lean_object*)(lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__3___closed__1));
lean_inc(v_snd_1601_);
lean_inc(v_fst_1600_);
v___x_1607_ = lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__1(v_fst_1600_, v_head_1604_, v_snd_1601_, v___x_1606_);
if (v___x_1607_ == 0)
{
lean_dec(v_tail_1605_);
lean_dec(v_snd_1601_);
lean_dec(v_fst_1600_);
return v___x_1607_;
}
else
{
v_x_1602_ = v_tail_1605_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__2___boxed(lean_object* v_fst_1609_, lean_object* v_snd_1610_, lean_object* v_x_1611_){
_start:
{
uint8_t v_res_1612_; lean_object* v_r_1613_; 
v_res_1612_ = lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__2(v_fst_1609_, v_snd_1610_, v_x_1611_);
v_r_1613_ = lean_box(v_res_1612_);
return v_r_1613_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__3(lean_object* v_x_1614_){
_start:
{
if (lean_obj_tag(v_x_1614_) == 0)
{
uint8_t v___x_1615_; 
v___x_1615_ = 1;
return v___x_1615_;
}
else
{
lean_object* v_head_1616_; lean_object* v_tail_1617_; lean_object* v_fst_1618_; lean_object* v_snd_1619_; lean_object* v___x_1620_; uint8_t v___x_1621_; 
v_head_1616_ = lean_ctor_get(v_x_1614_, 0);
lean_inc(v_head_1616_);
v_tail_1617_ = lean_ctor_get(v_x_1614_, 1);
lean_inc(v_tail_1617_);
lean_dec_ref_known(v_x_1614_, 2);
v_fst_1618_ = lean_ctor_get(v_head_1616_, 0);
lean_inc(v_fst_1618_);
v_snd_1619_ = lean_ctor_get(v_head_1616_, 1);
lean_inc(v_snd_1619_);
lean_dec(v_head_1616_);
v___x_1620_ = ((lean_object*)(lp_HardPetal_List_all___at___00HardPetal_checkAll18X_spec__4___closed__8));
v___x_1621_ = lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__2(v_fst_1618_, v_snd_1619_, v___x_1620_);
if (v___x_1621_ == 0)
{
lean_dec(v_tail_1617_);
return v___x_1621_;
}
else
{
v_x_1614_ = v_tail_1617_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__3___boxed(lean_object* v_x_1623_){
_start:
{
uint8_t v_res_1624_; lean_object* v_r_1625_; 
v_res_1624_ = lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__3(v_x_1623_);
v_r_1625_ = lean_box(v_res_1624_);
return v_r_1625_;
}
}
static uint8_t _init_lp_HardPetal_HardPetal_checkAll18TMinus___closed__0(void){
_start:
{
lean_object* v___x_1626_; uint8_t v___x_1627_; 
v___x_1626_ = lp_HardPetal_HardPetal_gammaUM18;
v___x_1627_ = lp_HardPetal_List_all___at___00HardPetal_checkAll18TMinus_spec__3(v___x_1626_);
return v___x_1627_;
}
}
static uint8_t _init_lp_HardPetal_HardPetal_checkAll18TMinus(void){
_start:
{
uint8_t v___x_1628_; 
v___x_1628_ = lean_uint8_once(&lp_HardPetal_HardPetal_checkAll18TMinus___closed__0, &lp_HardPetal_HardPetal_checkAll18TMinus___closed__0_once, _init_lp_HardPetal_HardPetal_checkAll18TMinus___closed__0);
return v___x_1628_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_HardPetal_HardPetal_Basic(uint8_t builtin);
lean_object* initialize_HardPetal_HardPetal_Moves(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_HardPetal_HardPetal_GammaData(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize_runtime_module();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_HardPetal_HardPetal_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_HardPetal_HardPetal_Moves(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
lp_HardPetal_HardPetal_gammaUM18 = _init_lp_HardPetal_HardPetal_gammaUM18();
lean_mark_persistent(lp_HardPetal_HardPetal_gammaUM18);
lp_HardPetal_HardPetal_checkAll18X = _init_lp_HardPetal_HardPetal_checkAll18X();
lp_HardPetal_HardPetal_checkAll18TMinus = _init_lp_HardPetal_HardPetal_checkAll18TMinus();
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
