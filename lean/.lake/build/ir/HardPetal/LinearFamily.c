// Lean compiler output
// Module: HardPetal.LinearFamily
// Imports: public import Init public meta import Init public import HardPetal.Basic public import HardPetal.Moves public import HardPetal.Obstruction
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
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lp_HardPetal_HardPetal_samePair(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_List_range(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
uint8_t lp_HardPetal_List_any___at___00HardPetal_isValidXMW_spec__0(lean_object*, lean_object*, lean_object*);
uint8_t lp_HardPetal_List_any___at___00HardPetal_isValidXMW_spec__1(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_List_drop___redArg(lean_object*, lean_object*);
lean_object* lp_HardPetal_HardPetal_pairsAtZero(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_linearWord_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_linearWord_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_linearWord(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_linearWord___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_pairsAtZero_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_pairsAtZero_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_gShiftFast(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_gShiftFast___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00__private_HardPetal_LinearFamily_0__HardPetal_tPlusAtFast_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00__private_HardPetal_LinearFamily_0__HardPetal_tPlusAtFast_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_tPlusAtFast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_tPlusAtFast___closed__0 = (const lean_object*)&lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_tPlusAtFast___closed__0_value;
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_tPlusAtFast(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_tPlusAtFast___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_validOtherPairFast(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_validOtherPairFast___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_isValidXMWFast_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_isValidXMWFast_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_isValidXMWFast(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_isValidXMWFast___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_List_any___at___00__private_HardPetal_LinearFamily_0__HardPetal_hasXFast15B_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_any___at___00__private_HardPetal_LinearFamily_0__HardPetal_hasXFast15B_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_hasXFast15B(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_hasXFast15B___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_rotPos15Fast(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(11) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__0 = (const lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__0_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(9) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__0_value)}};
static const lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__1 = (const lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__1_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__1_value)}};
static const lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__2 = (const lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__2_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__2_value)}};
static const lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__3 = (const lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__3_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__3_value)}};
static const lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__4 = (const lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__4_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__4_value)}};
static const lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__5 = (const lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__5_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(12) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__5_value)}};
static const lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__6 = (const lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__6_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(10) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__6_value)}};
static const lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__7 = (const lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__7_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__7_value)}};
static const lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__8 = (const lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__8_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__8_value)}};
static const lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__9 = (const lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__9_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__9_value)}};
static const lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__10 = (const lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__10_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__10_value)}};
static const lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__11 = (const lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__11_value;
static const lean_ctor_object lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__11_value)}};
static const lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__12 = (const lean_object*)&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__12_value;
static lean_once_cell_t lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__13;
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___boxed(lean_object*, lean_object*);
static lean_once_cell_t lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__2___closed__0;
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__2(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__2___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_linearWord_spec__0(lean_object* v_n_1_, lean_object* v_a_2_, lean_object* v_a_3_){
_start:
{
if (lean_obj_tag(v_a_2_) == 0)
{
lean_object* v___x_4_; 
v___x_4_ = l_List_reverse___redArg(v_a_3_);
return v___x_4_;
}
else
{
lean_object* v_head_5_; lean_object* v_tail_6_; lean_object* v___x_8_; uint8_t v_isShared_9_; uint8_t v_isSharedCheck_20_; 
v_head_5_ = lean_ctor_get(v_a_2_, 0);
v_tail_6_ = lean_ctor_get(v_a_2_, 1);
v_isSharedCheck_20_ = !lean_is_exclusive(v_a_2_);
if (v_isSharedCheck_20_ == 0)
{
v___x_8_ = v_a_2_;
v_isShared_9_ = v_isSharedCheck_20_;
goto v_resetjp_7_;
}
else
{
lean_inc(v_tail_6_);
lean_inc(v_head_5_);
lean_dec(v_a_2_);
v___x_8_ = lean_box(0);
v_isShared_9_ = v_isSharedCheck_20_;
goto v_resetjp_7_;
}
v_resetjp_7_:
{
lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_17_; 
v___x_10_ = lean_unsigned_to_nat(2u);
v___x_11_ = lean_nat_mul(v___x_10_, v_head_5_);
lean_dec(v_head_5_);
v___x_12_ = lean_nat_mul(v___x_10_, v_n_1_);
v___x_13_ = lean_unsigned_to_nat(1u);
v___x_14_ = lean_nat_add(v___x_12_, v___x_13_);
lean_dec(v___x_12_);
v___x_15_ = lean_nat_mod(v___x_11_, v___x_14_);
lean_dec(v___x_14_);
lean_dec(v___x_11_);
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 1, v_a_3_);
lean_ctor_set(v___x_8_, 0, v___x_15_);
v___x_17_ = v___x_8_;
goto v_reusejp_16_;
}
else
{
lean_object* v_reuseFailAlloc_19_; 
v_reuseFailAlloc_19_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_19_, 0, v___x_15_);
lean_ctor_set(v_reuseFailAlloc_19_, 1, v_a_3_);
v___x_17_ = v_reuseFailAlloc_19_;
goto v_reusejp_16_;
}
v_reusejp_16_:
{
v_a_2_ = v_tail_6_;
v_a_3_ = v___x_17_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_linearWord_spec__0___boxed(lean_object* v_n_21_, lean_object* v_a_22_, lean_object* v_a_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_linearWord_spec__0(v_n_21_, v_a_22_, v_a_23_);
lean_dec(v_n_21_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_linearWord(lean_object* v_n_25_){
_start:
{
lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; 
v___x_26_ = lean_unsigned_to_nat(2u);
v___x_27_ = lean_nat_mul(v___x_26_, v_n_25_);
v___x_28_ = lean_unsigned_to_nat(1u);
v___x_29_ = lean_nat_add(v___x_27_, v___x_28_);
lean_dec(v___x_27_);
v___x_30_ = l_List_range(v___x_29_);
v___x_31_ = lean_box(0);
v___x_32_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_linearWord_spec__0(v_n_25_, v___x_30_, v___x_31_);
return v___x_32_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_linearWord___boxed(lean_object* v_n_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = lp_HardPetal_HardPetal_linearWord(v_n_33_);
lean_dec(v_n_33_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_pairsAtZero_match__1_splitter___redArg(lean_object* v_p_35_, lean_object* v_h__1_36_, lean_object* v_h__2_37_){
_start:
{
if (lean_obj_tag(v_p_35_) == 0)
{
lean_object* v___x_38_; lean_object* v___x_39_; 
lean_dec(v_h__2_37_);
v___x_38_ = lean_box(0);
v___x_39_ = lean_apply_1(v_h__1_36_, v___x_38_);
return v___x_39_;
}
else
{
lean_object* v_head_40_; lean_object* v_tail_41_; lean_object* v___x_42_; 
lean_dec(v_h__1_36_);
v_head_40_ = lean_ctor_get(v_p_35_, 0);
lean_inc(v_head_40_);
v_tail_41_ = lean_ctor_get(v_p_35_, 1);
lean_inc(v_tail_41_);
lean_dec_ref_known(v_p_35_, 2);
v___x_42_ = lean_apply_2(v_h__2_37_, v_head_40_, v_tail_41_);
return v___x_42_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_pairsAtZero_match__1_splitter(lean_object* v_motive_43_, lean_object* v_p_44_, lean_object* v_h__1_45_, lean_object* v_h__2_46_){
_start:
{
if (lean_obj_tag(v_p_44_) == 0)
{
lean_object* v___x_47_; lean_object* v___x_48_; 
lean_dec(v_h__2_46_);
v___x_47_ = lean_box(0);
v___x_48_ = lean_apply_1(v_h__1_45_, v___x_47_);
return v___x_48_;
}
else
{
lean_object* v_head_49_; lean_object* v_tail_50_; lean_object* v___x_51_; 
lean_dec(v_h__1_45_);
v_head_49_ = lean_ctor_get(v_p_44_, 0);
lean_inc(v_head_49_);
v_tail_50_ = lean_ctor_get(v_p_44_, 1);
lean_inc(v_tail_50_);
lean_dec_ref_known(v_p_44_, 2);
v___x_51_ = lean_apply_2(v_h__2_46_, v_head_49_, v_tail_50_);
return v___x_51_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_gShiftFast(lean_object* v_m_52_, lean_object* v_x_53_){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; uint8_t v___x_56_; 
v___x_54_ = lean_unsigned_to_nat(1u);
v___x_55_ = lean_nat_add(v_x_53_, v___x_54_);
v___x_56_ = lean_nat_dec_le(v___x_55_, v_m_52_);
lean_dec(v___x_55_);
if (v___x_56_ == 0)
{
lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_57_ = lean_unsigned_to_nat(2u);
v___x_58_ = lean_nat_add(v_x_53_, v___x_57_);
return v___x_58_;
}
else
{
lean_inc(v_x_53_);
return v_x_53_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_gShiftFast___boxed(lean_object* v_m_59_, lean_object* v_x_60_){
_start:
{
lean_object* v_res_61_; 
v_res_61_ = lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_gShiftFast(v_m_59_, v_x_60_);
lean_dec(v_x_60_);
lean_dec(v_m_59_);
return v_res_61_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00__private_HardPetal_LinearFamily_0__HardPetal_tPlusAtFast_spec__0(lean_object* v_m_62_, lean_object* v_a_63_, lean_object* v_a_64_){
_start:
{
if (lean_obj_tag(v_a_63_) == 0)
{
lean_object* v___x_65_; 
v___x_65_ = l_List_reverse___redArg(v_a_64_);
return v___x_65_;
}
else
{
lean_object* v_head_66_; lean_object* v_tail_67_; lean_object* v___x_69_; uint8_t v_isShared_70_; uint8_t v_isSharedCheck_76_; 
v_head_66_ = lean_ctor_get(v_a_63_, 0);
v_tail_67_ = lean_ctor_get(v_a_63_, 1);
v_isSharedCheck_76_ = !lean_is_exclusive(v_a_63_);
if (v_isSharedCheck_76_ == 0)
{
v___x_69_ = v_a_63_;
v_isShared_70_ = v_isSharedCheck_76_;
goto v_resetjp_68_;
}
else
{
lean_inc(v_tail_67_);
lean_inc(v_head_66_);
lean_dec(v_a_63_);
v___x_69_ = lean_box(0);
v_isShared_70_ = v_isSharedCheck_76_;
goto v_resetjp_68_;
}
v_resetjp_68_:
{
lean_object* v___x_71_; lean_object* v___x_73_; 
v___x_71_ = lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_gShiftFast(v_m_62_, v_head_66_);
lean_dec(v_head_66_);
if (v_isShared_70_ == 0)
{
lean_ctor_set(v___x_69_, 1, v_a_64_);
lean_ctor_set(v___x_69_, 0, v___x_71_);
v___x_73_ = v___x_69_;
goto v_reusejp_72_;
}
else
{
lean_object* v_reuseFailAlloc_75_; 
v_reuseFailAlloc_75_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_75_, 0, v___x_71_);
lean_ctor_set(v_reuseFailAlloc_75_, 1, v_a_64_);
v___x_73_ = v_reuseFailAlloc_75_;
goto v_reusejp_72_;
}
v_reusejp_72_:
{
v_a_63_ = v_tail_67_;
v_a_64_ = v___x_73_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00__private_HardPetal_LinearFamily_0__HardPetal_tPlusAtFast_spec__0___boxed(lean_object* v_m_77_, lean_object* v_a_78_, lean_object* v_a_79_){
_start:
{
lean_object* v_res_80_; 
v_res_80_ = lp_HardPetal_List_mapTR_loop___at___00__private_HardPetal_LinearFamily_0__HardPetal_tPlusAtFast_spec__0(v_m_77_, v_a_78_, v_a_79_);
lean_dec(v_m_77_);
return v_res_80_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_tPlusAtFast(lean_object* v_p_83_, lean_object* v_j_84_, lean_object* v_m_85_, uint8_t v_rev_86_){
_start:
{
lean_object* v___x_87_; lean_object* v_gp_88_; lean_object* v___y_90_; 
v___x_87_ = lean_box(0);
v_gp_88_ = lp_HardPetal_List_mapTR_loop___at___00__private_HardPetal_LinearFamily_0__HardPetal_tPlusAtFast_spec__0(v_m_85_, v_p_83_, v___x_87_);
if (v_rev_86_ == 0)
{
lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_96_ = lean_unsigned_to_nat(1u);
v___x_97_ = lean_nat_add(v_m_85_, v___x_96_);
v___x_98_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_98_, 0, v___x_97_);
lean_ctor_set(v___x_98_, 1, v___x_87_);
v___x_99_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_99_, 0, v_m_85_);
lean_ctor_set(v___x_99_, 1, v___x_98_);
v___y_90_ = v___x_99_;
goto v___jp_89_;
}
else
{
lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; 
v___x_100_ = lean_unsigned_to_nat(1u);
v___x_101_ = lean_nat_add(v_m_85_, v___x_100_);
v___x_102_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_102_, 0, v_m_85_);
lean_ctor_set(v___x_102_, 1, v___x_87_);
v___x_103_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_103_, 0, v___x_101_);
lean_ctor_set(v___x_103_, 1, v___x_102_);
v___y_90_ = v___x_103_;
goto v___jp_89_;
}
v___jp_89_:
{
lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; 
v___x_91_ = ((lean_object*)(lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_tPlusAtFast___closed__0));
lean_inc(v_j_84_);
lean_inc(v_gp_88_);
v___x_92_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v_gp_88_, v_gp_88_, v_j_84_, v___x_91_);
v___x_93_ = l_List_appendTR___redArg(v___x_92_, v___y_90_);
v___x_94_ = l_List_drop___redArg(v_j_84_, v_gp_88_);
lean_dec(v_gp_88_);
v___x_95_ = l_List_appendTR___redArg(v___x_93_, v___x_94_);
return v___x_95_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_tPlusAtFast___boxed(lean_object* v_p_104_, lean_object* v_j_105_, lean_object* v_m_106_, lean_object* v_rev_107_){
_start:
{
uint8_t v_rev_boxed_108_; lean_object* v_res_109_; 
v_rev_boxed_108_ = lean_unbox(v_rev_107_);
v_res_109_ = lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_tPlusAtFast(v_p_104_, v_j_105_, v_m_106_, v_rev_boxed_108_);
return v_res_109_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_validOtherPairFast(lean_object* v_m_110_, lean_object* v_w_111_, lean_object* v_u_112_, lean_object* v_v_113_){
_start:
{
uint8_t v___y_115_; uint8_t v___y_116_; lean_object* v___x_118_; lean_object* v___x_119_; uint8_t v___x_120_; 
v___x_118_ = lean_unsigned_to_nat(1u);
v___x_119_ = lean_nat_add(v_w_111_, v___x_118_);
v___x_120_ = lp_HardPetal_HardPetal_samePair(v_u_112_, v_v_113_, v_m_110_, v___x_119_);
lean_dec(v___x_119_);
if (v___x_120_ == 0)
{
lean_object* v___x_121_; uint8_t v___x_122_; 
v___x_121_ = lean_nat_add(v_m_110_, v___x_118_);
v___x_122_ = lp_HardPetal_HardPetal_samePair(v_u_112_, v_v_113_, v___x_121_, v_w_111_);
lean_dec(v___x_121_);
if (v___x_122_ == 0)
{
lean_object* v___x_123_; lean_object* v___x_124_; uint8_t v___y_126_; uint8_t v___x_130_; 
v___x_123_ = lean_unsigned_to_nat(2u);
v___x_124_ = lean_nat_add(v_m_110_, v___x_123_);
v___x_130_ = lean_nat_dec_le(v___x_124_, v_u_112_);
if (v___x_130_ == 0)
{
v___y_126_ = v___x_130_;
goto v___jp_125_;
}
else
{
lean_object* v___x_131_; uint8_t v___x_132_; 
v___x_131_ = lean_nat_sub(v_w_111_, v___x_118_);
v___x_132_ = lean_nat_dec_le(v_u_112_, v___x_131_);
lean_dec(v___x_131_);
v___y_126_ = v___x_132_;
goto v___jp_125_;
}
v___jp_125_:
{
uint8_t v___x_127_; 
v___x_127_ = lean_nat_dec_le(v___x_124_, v_v_113_);
lean_dec(v___x_124_);
if (v___x_127_ == 0)
{
v___y_115_ = v___y_126_;
v___y_116_ = v___x_127_;
goto v___jp_114_;
}
else
{
lean_object* v___x_128_; uint8_t v___x_129_; 
v___x_128_ = lean_nat_sub(v_w_111_, v___x_118_);
v___x_129_ = lean_nat_dec_le(v_v_113_, v___x_128_);
lean_dec(v___x_128_);
if (v___x_129_ == 0)
{
v___y_115_ = v___y_126_;
v___y_116_ = v___x_129_;
goto v___jp_114_;
}
else
{
return v___y_126_;
}
}
}
}
else
{
return v___x_122_;
}
}
else
{
return v___x_120_;
}
v___jp_114_:
{
if (v___y_115_ == 0)
{
uint8_t v___x_117_; 
v___x_117_ = 1;
return v___x_117_;
}
else
{
return v___y_116_;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_validOtherPairFast___boxed(lean_object* v_m_133_, lean_object* v_w_134_, lean_object* v_u_135_, lean_object* v_v_136_){
_start:
{
uint8_t v_res_137_; lean_object* v_r_138_; 
v_res_137_ = lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_validOtherPairFast(v_m_133_, v_w_134_, v_u_135_, v_v_136_);
lean_dec(v_v_136_);
lean_dec(v_u_135_);
lean_dec(v_w_134_);
lean_dec(v_m_133_);
v_r_138_ = lean_box(v_res_137_);
return v_r_138_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_isValidXMWFast_spec__0(lean_object* v_m_139_, lean_object* v_w_140_, lean_object* v_x_141_){
_start:
{
if (lean_obj_tag(v_x_141_) == 0)
{
uint8_t v___x_142_; 
v___x_142_ = 1;
return v___x_142_;
}
else
{
lean_object* v_head_143_; lean_object* v_tail_144_; lean_object* v_fst_145_; lean_object* v_snd_146_; uint8_t v___x_147_; 
v_head_143_ = lean_ctor_get(v_x_141_, 0);
v_tail_144_ = lean_ctor_get(v_x_141_, 1);
v_fst_145_ = lean_ctor_get(v_head_143_, 0);
v_snd_146_ = lean_ctor_get(v_head_143_, 1);
v___x_147_ = lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_validOtherPairFast(v_m_139_, v_w_140_, v_fst_145_, v_snd_146_);
if (v___x_147_ == 0)
{
return v___x_147_;
}
else
{
v_x_141_ = v_tail_144_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_isValidXMWFast_spec__0___boxed(lean_object* v_m_149_, lean_object* v_w_150_, lean_object* v_x_151_){
_start:
{
uint8_t v_res_152_; lean_object* v_r_153_; 
v_res_152_ = lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_isValidXMWFast_spec__0(v_m_149_, v_w_150_, v_x_151_);
lean_dec(v_x_151_);
lean_dec(v_w_150_);
lean_dec(v_m_149_);
v_r_153_ = lean_box(v_res_152_);
return v_r_153_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_isValidXMWFast(lean_object* v_ps_154_, lean_object* v_N_155_, lean_object* v_m_156_, lean_object* v_w_157_){
_start:
{
lean_object* v___x_158_; lean_object* v___x_159_; uint8_t v___x_160_; 
v___x_158_ = lean_unsigned_to_nat(2u);
v___x_159_ = lean_nat_add(v_m_156_, v___x_158_);
v___x_160_ = lean_nat_dec_le(v___x_159_, v_w_157_);
lean_dec(v___x_159_);
if (v___x_160_ == 0)
{
return v___x_160_;
}
else
{
lean_object* v___x_161_; uint8_t v___x_162_; 
v___x_161_ = lean_nat_add(v_w_157_, v___x_158_);
v___x_162_ = lean_nat_dec_le(v___x_161_, v_N_155_);
lean_dec(v___x_161_);
if (v___x_162_ == 0)
{
return v___x_162_;
}
else
{
uint8_t v___x_163_; 
v___x_163_ = lp_HardPetal_List_any___at___00HardPetal_isValidXMW_spec__0(v_w_157_, v_m_156_, v_ps_154_);
if (v___x_163_ == 0)
{
return v___x_163_;
}
else
{
uint8_t v___x_164_; 
v___x_164_ = lp_HardPetal_List_any___at___00HardPetal_isValidXMW_spec__1(v_m_156_, v_w_157_, v_ps_154_);
if (v___x_164_ == 0)
{
return v___x_164_;
}
else
{
uint8_t v___x_165_; 
v___x_165_ = lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_isValidXMWFast_spec__0(v_m_156_, v_w_157_, v_ps_154_);
return v___x_165_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_isValidXMWFast___boxed(lean_object* v_ps_166_, lean_object* v_N_167_, lean_object* v_m_168_, lean_object* v_w_169_){
_start:
{
uint8_t v_res_170_; lean_object* v_r_171_; 
v_res_170_ = lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_isValidXMWFast(v_ps_166_, v_N_167_, v_m_168_, v_w_169_);
lean_dec(v_w_169_);
lean_dec(v_m_168_);
lean_dec(v_N_167_);
lean_dec(v_ps_166_);
v_r_171_ = lean_box(v_res_170_);
return v_r_171_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_any___at___00__private_HardPetal_LinearFamily_0__HardPetal_hasXFast15B_spec__0(lean_object* v_ps_172_, lean_object* v_x_173_){
_start:
{
if (lean_obj_tag(v_x_173_) == 0)
{
uint8_t v___x_174_; 
v___x_174_ = 0;
return v___x_174_;
}
else
{
lean_object* v_head_175_; lean_object* v_tail_176_; lean_object* v___y_178_; lean_object* v___y_179_; lean_object* v_fst_188_; lean_object* v_snd_189_; uint8_t v___x_190_; lean_object* v___y_192_; 
v_head_175_ = lean_ctor_get(v_x_173_, 0);
v_tail_176_ = lean_ctor_get(v_x_173_, 1);
v_fst_188_ = lean_ctor_get(v_head_175_, 0);
v_snd_189_ = lean_ctor_get(v_head_175_, 1);
v___x_190_ = lean_nat_dec_le(v_fst_188_, v_snd_189_);
if (v___x_190_ == 0)
{
v___y_192_ = v_snd_189_;
goto v___jp_191_;
}
else
{
v___y_192_ = v_fst_188_;
goto v___jp_191_;
}
v___jp_177_:
{
lean_object* v___x_180_; uint8_t v___x_181_; 
v___x_180_ = lean_unsigned_to_nat(0u);
v___x_181_ = lean_nat_dec_eq(v___y_179_, v___x_180_);
if (v___x_181_ == 0)
{
lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; uint8_t v___x_185_; 
v___x_182_ = lean_unsigned_to_nat(15u);
v___x_183_ = lean_unsigned_to_nat(1u);
v___x_184_ = lean_nat_sub(v___y_179_, v___x_183_);
v___x_185_ = lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_isValidXMWFast(v_ps_172_, v___x_182_, v___y_178_, v___x_184_);
lean_dec(v___x_184_);
if (v___x_185_ == 0)
{
v_x_173_ = v_tail_176_;
goto _start;
}
else
{
return v___x_185_;
}
}
else
{
v_x_173_ = v_tail_176_;
goto _start;
}
}
v___jp_191_:
{
if (v___x_190_ == 0)
{
v___y_178_ = v___y_192_;
v___y_179_ = v_fst_188_;
goto v___jp_177_;
}
else
{
v___y_178_ = v___y_192_;
v___y_179_ = v_snd_189_;
goto v___jp_177_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_any___at___00__private_HardPetal_LinearFamily_0__HardPetal_hasXFast15B_spec__0___boxed(lean_object* v_ps_193_, lean_object* v_x_194_){
_start:
{
uint8_t v_res_195_; lean_object* v_r_196_; 
v_res_195_ = lp_HardPetal_List_any___at___00__private_HardPetal_LinearFamily_0__HardPetal_hasXFast15B_spec__0(v_ps_193_, v_x_194_);
lean_dec(v_x_194_);
lean_dec(v_ps_193_);
v_r_196_ = lean_box(v_res_195_);
return v_r_196_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_hasXFast15B(lean_object* v_p_197_){
_start:
{
lean_object* v_ps_198_; uint8_t v___x_199_; 
v_ps_198_ = lp_HardPetal_HardPetal_pairsAtZero(v_p_197_);
v___x_199_ = lp_HardPetal_List_any___at___00__private_HardPetal_LinearFamily_0__HardPetal_hasXFast15B_spec__0(v_ps_198_, v_ps_198_);
lean_dec(v_ps_198_);
return v___x_199_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_hasXFast15B___boxed(lean_object* v_p_200_){
_start:
{
uint8_t v_res_201_; lean_object* v_r_202_; 
v_res_201_ = lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_hasXFast15B(v_p_200_);
v_r_202_ = lean_box(v_res_201_);
return v_r_202_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_rotPos15Fast(lean_object* v_s_203_, lean_object* v_w_204_){
_start:
{
lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; 
lean_inc(v_s_203_);
v___x_205_ = l_List_drop___redArg(v_s_203_, v_w_204_);
v___x_206_ = ((lean_object*)(lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_tPlusAtFast___closed__0));
lean_inc(v_w_204_);
v___x_207_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v_w_204_, v_w_204_, v_s_203_, v___x_206_);
lean_dec(v_w_204_);
v___x_208_ = l_List_appendTR___redArg(v___x_205_, v___x_207_);
return v___x_208_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__0(lean_object* v_w0_209_, lean_object* v_w1_210_, lean_object* v_x_211_){
_start:
{
if (lean_obj_tag(v_x_211_) == 0)
{
uint8_t v___x_212_; 
lean_dec(v_w1_210_);
lean_dec(v_w0_209_);
v___x_212_ = 1;
return v___x_212_;
}
else
{
lean_object* v_head_213_; lean_object* v_tail_214_; lean_object* v___x_215_; uint8_t v___x_216_; 
v_head_213_ = lean_ctor_get(v_x_211_, 0);
lean_inc_n(v_head_213_, 2);
v_tail_214_ = lean_ctor_get(v_x_211_, 1);
lean_inc(v_tail_214_);
lean_dec_ref_known(v_x_211_, 2);
lean_inc(v_w0_209_);
v___x_215_ = lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_rotPos15Fast(v_head_213_, v_w0_209_);
v___x_216_ = lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_hasXFast15B(v___x_215_);
if (v___x_216_ == 0)
{
lean_object* v___x_217_; uint8_t v___x_218_; 
lean_inc(v_w1_210_);
v___x_217_ = lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_rotPos15Fast(v_head_213_, v_w1_210_);
v___x_218_ = lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_hasXFast15B(v___x_217_);
if (v___x_218_ == 0)
{
v_x_211_ = v_tail_214_;
goto _start;
}
else
{
lean_dec(v_tail_214_);
lean_dec(v_w1_210_);
lean_dec(v_w0_209_);
return v___x_216_;
}
}
else
{
uint8_t v___x_220_; 
lean_dec(v_tail_214_);
lean_dec(v_head_213_);
lean_dec(v_w1_210_);
lean_dec(v_w0_209_);
v___x_220_ = 0;
return v___x_220_;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__0___boxed(lean_object* v_w0_221_, lean_object* v_w1_222_, lean_object* v_x_223_){
_start:
{
uint8_t v_res_224_; lean_object* v_r_225_; 
v_res_224_ = lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__0(v_w0_221_, v_w1_222_, v_x_223_);
v_r_225_ = lean_box(v_res_224_);
return v_r_225_;
}
}
static lean_object* _init_lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__13(void){
_start:
{
lean_object* v___x_265_; lean_object* v___x_266_; 
v___x_265_ = lean_unsigned_to_nat(15u);
v___x_266_ = l_List_range(v___x_265_);
return v___x_266_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1(lean_object* v_j_267_, lean_object* v_x_268_){
_start:
{
if (lean_obj_tag(v_x_268_) == 0)
{
uint8_t v___x_269_; 
lean_dec(v_j_267_);
v___x_269_ = 1;
return v___x_269_;
}
else
{
lean_object* v_head_270_; lean_object* v_tail_271_; lean_object* v_u_272_; uint8_t v___x_273_; lean_object* v_w0_274_; uint8_t v___x_275_; lean_object* v_w1_276_; lean_object* v___x_277_; uint8_t v___x_278_; 
v_head_270_ = lean_ctor_get(v_x_268_, 0);
lean_inc_n(v_head_270_, 2);
v_tail_271_ = lean_ctor_get(v_x_268_, 1);
lean_inc(v_tail_271_);
lean_dec_ref_known(v_x_268_, 2);
v_u_272_ = ((lean_object*)(lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__12));
v___x_273_ = 0;
lean_inc_n(v_j_267_, 2);
v_w0_274_ = lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_tPlusAtFast(v_u_272_, v_j_267_, v_head_270_, v___x_273_);
v___x_275_ = 1;
v_w1_276_ = lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_tPlusAtFast(v_u_272_, v_j_267_, v_head_270_, v___x_275_);
v___x_277_ = lean_obj_once(&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__13, &lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__13_once, _init_lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___closed__13);
v___x_278_ = lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__0(v_w0_274_, v_w1_276_, v___x_277_);
if (v___x_278_ == 0)
{
lean_dec(v_tail_271_);
lean_dec(v_j_267_);
return v___x_278_;
}
else
{
v_x_268_ = v_tail_271_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1___boxed(lean_object* v_j_280_, lean_object* v_x_281_){
_start:
{
uint8_t v_res_282_; lean_object* v_r_283_; 
v_res_282_ = lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1(v_j_280_, v_x_281_);
v_r_283_ = lean_box(v_res_282_);
return v_r_283_;
}
}
static lean_object* _init_lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__2___closed__0(void){
_start:
{
lean_object* v___x_284_; lean_object* v___x_285_; 
v___x_284_ = lean_unsigned_to_nat(14u);
v___x_285_ = l_List_range(v___x_284_);
return v___x_285_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__2(lean_object* v_x_286_){
_start:
{
if (lean_obj_tag(v_x_286_) == 0)
{
uint8_t v___x_287_; 
v___x_287_ = 1;
return v___x_287_;
}
else
{
lean_object* v_head_288_; lean_object* v_tail_289_; lean_object* v___x_290_; uint8_t v___x_291_; 
v_head_288_ = lean_ctor_get(v_x_286_, 0);
lean_inc(v_head_288_);
v_tail_289_ = lean_ctor_get(v_x_286_, 1);
lean_inc(v_tail_289_);
lean_dec_ref_known(v_x_286_, 2);
v___x_290_ = lean_obj_once(&lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__2___closed__0, &lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__2___closed__0_once, _init_lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__2___closed__0);
v___x_291_ = lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__1(v_head_288_, v___x_290_);
if (v___x_291_ == 0)
{
lean_dec(v_tail_289_);
return v___x_291_;
}
else
{
v_x_286_ = v_tail_289_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__2___boxed(lean_object* v_x_293_){
_start:
{
uint8_t v_res_294_; lean_object* v_r_295_; 
v_res_294_ = lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__2(v_x_293_);
v_r_295_ = lean_box(v_res_294_);
return v_r_295_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At(lean_object* v_js_296_){
_start:
{
uint8_t v___x_297_; 
v___x_297_ = lp_HardPetal_List_all___at___00__private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At_spec__2(v_js_296_);
return v___x_297_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At___boxed(lean_object* v_js_298_){
_start:
{
uint8_t v_res_299_; lean_object* v_r_300_; 
v_res_299_ = lp_HardPetal___private_HardPetal_LinearFamily_0__HardPetal_checkNoXTPlusL13At(v_js_298_);
v_r_300_ = lean_box(v_res_299_);
return v_r_300_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_HardPetal_HardPetal_Basic(uint8_t builtin);
lean_object* initialize_HardPetal_HardPetal_Moves(uint8_t builtin);
lean_object* initialize_HardPetal_HardPetal_Obstruction(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_HardPetal_HardPetal_LinearFamily(uint8_t builtin) {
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
res = initialize_HardPetal_HardPetal_Obstruction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
