// Lean compiler output
// Module: HardPetal.Moves
// Imports: public import Init public meta import Init public import HardPetal.Basic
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Bool_repr___redArg(uint8_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* lp_HardPetal_HardPetal_rotPos(lean_object*, lean_object*);
lean_object* lp_HardPetal_HardPetal_rotHeight(lean_object*);
lean_object* lp_HardPetal_HardPetal_symWord(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_List_drop___redArg(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
uint8_t lp_HardPetal_List_beq___at___00HardPetal_cyclicEqB_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_gShift(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_gShift___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_tPlusAt_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_tPlusAt_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object lp_HardPetal_HardPetal_tPlusAt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* lp_HardPetal_HardPetal_tPlusAt___closed__0 = (const lean_object*)&lp_HardPetal_HardPetal_tPlusAt___closed__0_value;
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_tPlusAt(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_tPlusAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_hasTMinusHeadB(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_hasTMinusHeadB___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_Moves_0__HardPetal_hasTMinusHeadB_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_Moves_0__HardPetal_hasTMinusHeadB_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_pairsAdj(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_pairsAtZero(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_swapMW(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_swapMW___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_samePair(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_samePair___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_validOtherPair(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_validOtherPair___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_List_any___at___00HardPetal_isValidXMW_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_any___at___00HardPetal_isValidXMW_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_List_any___at___00HardPetal_isValidXMW_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_any___at___00HardPetal_isValidXMW_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_isValidXMW_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_isValidXMW_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_isValidXMW(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_isValidXMW___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_List_any___at___00HardPetal_hasXMoveAtZeroB_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_any___at___00HardPetal_hasXMoveAtZeroB_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_hasXMoveAtZeroB(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_hasXMoveAtZeroB___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_cyc_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_cyc_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_rot_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_rot_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_sym_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_sym_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_tPlus_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_tPlus_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_tMinus_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_tMinus_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_xMove_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_xMove_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "HardPetal.StepWitness.tMinus"};
static const lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__0 = (const lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__0_value;
static const lean_ctor_object lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__0_value)}};
static const lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__1 = (const lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__1_value;
static const lean_string_object lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "HardPetal.StepWitness.rot"};
static const lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__2 = (const lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__2_value;
static const lean_ctor_object lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__2_value)}};
static const lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__3 = (const lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__3_value;
static const lean_string_object lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "HardPetal.StepWitness.sym"};
static const lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__4 = (const lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__4_value;
static const lean_ctor_object lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__4_value)}};
static const lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__5 = (const lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__5_value;
static const lean_string_object lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "HardPetal.StepWitness.cyc"};
static const lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__6 = (const lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__6_value;
static const lean_ctor_object lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__6_value)}};
static const lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__7 = (const lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__7_value;
static const lean_ctor_object lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__7_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__8 = (const lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__8_value;
static lean_once_cell_t lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9;
static lean_once_cell_t lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10;
static const lean_string_object lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "HardPetal.StepWitness.tPlus"};
static const lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__11 = (const lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__11_value;
static const lean_ctor_object lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__11_value)}};
static const lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__12 = (const lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__12_value;
static const lean_ctor_object lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__12_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__13 = (const lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__13_value;
static const lean_string_object lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "HardPetal.StepWitness.xMove"};
static const lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__14 = (const lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__14_value;
static const lean_ctor_object lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__14_value)}};
static const lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__15 = (const lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__15_value;
static const lean_ctor_object lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__15_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__16 = (const lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__16_value;
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object lp_HardPetal_HardPetal_instReprStepWitness___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_HardPetal_HardPetal_instReprStepWitness_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_HardPetal_HardPetal_instReprStepWitness___closed__0 = (const lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness___closed__0_value;
LEAN_EXPORT const lean_object* lp_HardPetal_HardPetal_instReprStepWitness = (const lean_object*)&lp_HardPetal_HardPetal_instReprStepWitness___closed__0_value;
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_instDecidableEqStepWitness_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_instDecidableEqStepWitness_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_instDecidableEqStepWitness(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_instDecidableEqStepWitness___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_applyWitness_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_applyWitness_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_applyWitness_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_applyWitness_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_applyWitness(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_applyWitness___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_verifyTranscriptB(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_verifyTranscriptB___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_Moves_0__HardPetal_verifyTranscriptB_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_Moves_0__HardPetal_verifyTranscriptB_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_Moves_0__HardPetal_pairsAdj_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_Moves_0__HardPetal_pairsAdj_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_gShift(lean_object* v_m_1_, lean_object* v_x_2_){
_start:
{
uint8_t v___x_3_; 
v___x_3_ = lean_nat_dec_lt(v_x_2_, v_m_1_);
if (v___x_3_ == 0)
{
lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_4_ = lean_unsigned_to_nat(2u);
v___x_5_ = lean_nat_add(v_x_2_, v___x_4_);
return v___x_5_;
}
else
{
lean_inc(v_x_2_);
return v_x_2_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_gShift___boxed(lean_object* v_m_6_, lean_object* v_x_7_){
_start:
{
lean_object* v_res_8_; 
v_res_8_ = lp_HardPetal_HardPetal_gShift(v_m_6_, v_x_7_);
lean_dec(v_x_7_);
lean_dec(v_m_6_);
return v_res_8_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_tPlusAt_spec__0(lean_object* v_m_9_, lean_object* v_a_10_, lean_object* v_a_11_){
_start:
{
if (lean_obj_tag(v_a_10_) == 0)
{
lean_object* v___x_12_; 
v___x_12_ = l_List_reverse___redArg(v_a_11_);
return v___x_12_;
}
else
{
lean_object* v_head_13_; lean_object* v_tail_14_; lean_object* v___x_16_; uint8_t v_isShared_17_; uint8_t v_isSharedCheck_23_; 
v_head_13_ = lean_ctor_get(v_a_10_, 0);
v_tail_14_ = lean_ctor_get(v_a_10_, 1);
v_isSharedCheck_23_ = !lean_is_exclusive(v_a_10_);
if (v_isSharedCheck_23_ == 0)
{
v___x_16_ = v_a_10_;
v_isShared_17_ = v_isSharedCheck_23_;
goto v_resetjp_15_;
}
else
{
lean_inc(v_tail_14_);
lean_inc(v_head_13_);
lean_dec(v_a_10_);
v___x_16_ = lean_box(0);
v_isShared_17_ = v_isSharedCheck_23_;
goto v_resetjp_15_;
}
v_resetjp_15_:
{
lean_object* v___x_18_; lean_object* v___x_20_; 
v___x_18_ = lp_HardPetal_HardPetal_gShift(v_m_9_, v_head_13_);
lean_dec(v_head_13_);
if (v_isShared_17_ == 0)
{
lean_ctor_set(v___x_16_, 1, v_a_11_);
lean_ctor_set(v___x_16_, 0, v___x_18_);
v___x_20_ = v___x_16_;
goto v_reusejp_19_;
}
else
{
lean_object* v_reuseFailAlloc_22_; 
v_reuseFailAlloc_22_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_22_, 0, v___x_18_);
lean_ctor_set(v_reuseFailAlloc_22_, 1, v_a_11_);
v___x_20_ = v_reuseFailAlloc_22_;
goto v_reusejp_19_;
}
v_reusejp_19_:
{
v_a_10_ = v_tail_14_;
v_a_11_ = v___x_20_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_tPlusAt_spec__0___boxed(lean_object* v_m_24_, lean_object* v_a_25_, lean_object* v_a_26_){
_start:
{
lean_object* v_res_27_; 
v_res_27_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_tPlusAt_spec__0(v_m_24_, v_a_25_, v_a_26_);
lean_dec(v_m_24_);
return v_res_27_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_tPlusAt(lean_object* v_p_30_, lean_object* v_j_31_, lean_object* v_m_32_, uint8_t v_rev_33_){
_start:
{
lean_object* v___x_34_; lean_object* v_gp_35_; lean_object* v___y_37_; 
v___x_34_ = lean_box(0);
v_gp_35_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_tPlusAt_spec__0(v_m_32_, v_p_30_, v___x_34_);
if (v_rev_33_ == 0)
{
lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_43_ = lean_unsigned_to_nat(1u);
v___x_44_ = lean_nat_add(v_m_32_, v___x_43_);
v___x_45_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_45_, 0, v___x_44_);
lean_ctor_set(v___x_45_, 1, v___x_34_);
v___x_46_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_46_, 0, v_m_32_);
lean_ctor_set(v___x_46_, 1, v___x_45_);
v___y_37_ = v___x_46_;
goto v___jp_36_;
}
else
{
lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
v___x_47_ = lean_unsigned_to_nat(1u);
v___x_48_ = lean_nat_add(v_m_32_, v___x_47_);
v___x_49_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_49_, 0, v_m_32_);
lean_ctor_set(v___x_49_, 1, v___x_34_);
v___x_50_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_50_, 0, v___x_48_);
lean_ctor_set(v___x_50_, 1, v___x_49_);
v___y_37_ = v___x_50_;
goto v___jp_36_;
}
v___jp_36_:
{
lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_38_ = ((lean_object*)(lp_HardPetal_HardPetal_tPlusAt___closed__0));
lean_inc(v_j_31_);
lean_inc(v_gp_35_);
v___x_39_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v_gp_35_, v_gp_35_, v_j_31_, v___x_38_);
v___x_40_ = l_List_appendTR___redArg(v___x_39_, v___y_37_);
v___x_41_ = l_List_drop___redArg(v_j_31_, v_gp_35_);
lean_dec(v_gp_35_);
v___x_42_ = l_List_appendTR___redArg(v___x_40_, v___x_41_);
return v___x_42_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_tPlusAt___boxed(lean_object* v_p_51_, lean_object* v_j_52_, lean_object* v_m_53_, lean_object* v_rev_54_){
_start:
{
uint8_t v_rev_boxed_55_; lean_object* v_res_56_; 
v_rev_boxed_55_ = lean_unbox(v_rev_54_);
v_res_56_ = lp_HardPetal_HardPetal_tPlusAt(v_p_51_, v_j_52_, v_m_53_, v_rev_boxed_55_);
return v_res_56_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_hasTMinusHeadB(lean_object* v_x_57_){
_start:
{
if (lean_obj_tag(v_x_57_) == 1)
{
lean_object* v_tail_58_; 
v_tail_58_ = lean_ctor_get(v_x_57_, 1);
if (lean_obj_tag(v_tail_58_) == 1)
{
lean_object* v_head_59_; lean_object* v_head_60_; lean_object* v___x_61_; lean_object* v___x_62_; uint8_t v___x_63_; 
v_head_59_ = lean_ctor_get(v_x_57_, 0);
v_head_60_ = lean_ctor_get(v_tail_58_, 0);
v___x_61_ = lean_unsigned_to_nat(1u);
v___x_62_ = lean_nat_add(v_head_59_, v___x_61_);
v___x_63_ = lean_nat_dec_eq(v___x_62_, v_head_60_);
lean_dec(v___x_62_);
if (v___x_63_ == 0)
{
lean_object* v___x_64_; uint8_t v___x_65_; 
v___x_64_ = lean_nat_add(v_head_60_, v___x_61_);
v___x_65_ = lean_nat_dec_eq(v___x_64_, v_head_59_);
lean_dec(v___x_64_);
return v___x_65_;
}
else
{
return v___x_63_;
}
}
else
{
uint8_t v___x_66_; 
v___x_66_ = 0;
return v___x_66_;
}
}
else
{
uint8_t v___x_67_; 
v___x_67_ = 0;
return v___x_67_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_hasTMinusHeadB___boxed(lean_object* v_x_68_){
_start:
{
uint8_t v_res_69_; lean_object* v_r_70_; 
v_res_69_ = lp_HardPetal_HardPetal_hasTMinusHeadB(v_x_68_);
lean_dec(v_x_68_);
v_r_70_ = lean_box(v_res_69_);
return v_r_70_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_Moves_0__HardPetal_hasTMinusHeadB_match__1_splitter___redArg(lean_object* v_x_71_, lean_object* v_h__1_72_, lean_object* v_h__2_73_){
_start:
{
if (lean_obj_tag(v_x_71_) == 1)
{
lean_object* v_tail_74_; 
v_tail_74_ = lean_ctor_get(v_x_71_, 1);
if (lean_obj_tag(v_tail_74_) == 1)
{
lean_object* v_head_75_; lean_object* v_head_76_; lean_object* v_tail_77_; lean_object* v___x_78_; 
lean_inc_ref(v_tail_74_);
lean_dec(v_h__2_73_);
v_head_75_ = lean_ctor_get(v_x_71_, 0);
lean_inc(v_head_75_);
lean_dec_ref_known(v_x_71_, 2);
v_head_76_ = lean_ctor_get(v_tail_74_, 0);
lean_inc(v_head_76_);
v_tail_77_ = lean_ctor_get(v_tail_74_, 1);
lean_inc(v_tail_77_);
lean_dec_ref_known(v_tail_74_, 2);
v___x_78_ = lean_apply_3(v_h__1_72_, v_head_75_, v_head_76_, v_tail_77_);
return v___x_78_;
}
else
{
lean_object* v___x_79_; 
lean_dec(v_h__1_72_);
v___x_79_ = lean_apply_2(v_h__2_73_, v_x_71_, lean_box(0));
return v___x_79_;
}
}
else
{
lean_object* v___x_80_; 
lean_dec(v_h__1_72_);
v___x_80_ = lean_apply_2(v_h__2_73_, v_x_71_, lean_box(0));
return v___x_80_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_Moves_0__HardPetal_hasTMinusHeadB_match__1_splitter(lean_object* v_motive_81_, lean_object* v_x_82_, lean_object* v_h__1_83_, lean_object* v_h__2_84_){
_start:
{
if (lean_obj_tag(v_x_82_) == 1)
{
lean_object* v_tail_85_; 
v_tail_85_ = lean_ctor_get(v_x_82_, 1);
if (lean_obj_tag(v_tail_85_) == 1)
{
lean_object* v_head_86_; lean_object* v_head_87_; lean_object* v_tail_88_; lean_object* v___x_89_; 
lean_inc_ref(v_tail_85_);
lean_dec(v_h__2_84_);
v_head_86_ = lean_ctor_get(v_x_82_, 0);
lean_inc(v_head_86_);
lean_dec_ref_known(v_x_82_, 2);
v_head_87_ = lean_ctor_get(v_tail_85_, 0);
lean_inc(v_head_87_);
v_tail_88_ = lean_ctor_get(v_tail_85_, 1);
lean_inc(v_tail_88_);
lean_dec_ref_known(v_tail_85_, 2);
v___x_89_ = lean_apply_3(v_h__1_83_, v_head_86_, v_head_87_, v_tail_88_);
return v___x_89_;
}
else
{
lean_object* v___x_90_; 
lean_dec(v_h__1_83_);
v___x_90_ = lean_apply_2(v_h__2_84_, v_x_82_, lean_box(0));
return v___x_90_;
}
}
else
{
lean_object* v___x_91_; 
lean_dec(v_h__1_83_);
v___x_91_ = lean_apply_2(v_h__2_84_, v_x_82_, lean_box(0));
return v___x_91_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_pairsAdj(lean_object* v_x_92_){
_start:
{
if (lean_obj_tag(v_x_92_) == 1)
{
lean_object* v_tail_93_; 
v_tail_93_ = lean_ctor_get(v_x_92_, 1);
lean_inc(v_tail_93_);
if (lean_obj_tag(v_tail_93_) == 1)
{
lean_object* v_head_94_; lean_object* v___x_96_; uint8_t v_isShared_97_; uint8_t v_isSharedCheck_111_; 
v_head_94_ = lean_ctor_get(v_x_92_, 0);
v_isSharedCheck_111_ = !lean_is_exclusive(v_x_92_);
if (v_isSharedCheck_111_ == 0)
{
lean_object* v_unused_112_; 
v_unused_112_ = lean_ctor_get(v_x_92_, 1);
lean_dec(v_unused_112_);
v___x_96_ = v_x_92_;
v_isShared_97_ = v_isSharedCheck_111_;
goto v_resetjp_95_;
}
else
{
lean_inc(v_head_94_);
lean_dec(v_x_92_);
v___x_96_ = lean_box(0);
v_isShared_97_ = v_isSharedCheck_111_;
goto v_resetjp_95_;
}
v_resetjp_95_:
{
lean_object* v_head_98_; lean_object* v_tail_99_; lean_object* v___x_101_; uint8_t v_isShared_102_; uint8_t v_isSharedCheck_110_; 
v_head_98_ = lean_ctor_get(v_tail_93_, 0);
v_tail_99_ = lean_ctor_get(v_tail_93_, 1);
v_isSharedCheck_110_ = !lean_is_exclusive(v_tail_93_);
if (v_isSharedCheck_110_ == 0)
{
v___x_101_ = v_tail_93_;
v_isShared_102_ = v_isSharedCheck_110_;
goto v_resetjp_100_;
}
else
{
lean_inc(v_tail_99_);
lean_inc(v_head_98_);
lean_dec(v_tail_93_);
v___x_101_ = lean_box(0);
v_isShared_102_ = v_isSharedCheck_110_;
goto v_resetjp_100_;
}
v_resetjp_100_:
{
lean_object* v___x_104_; 
if (v_isShared_97_ == 0)
{
lean_ctor_set_tag(v___x_96_, 0);
lean_ctor_set(v___x_96_, 1, v_head_98_);
v___x_104_ = v___x_96_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_109_; 
v_reuseFailAlloc_109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_109_, 0, v_head_94_);
lean_ctor_set(v_reuseFailAlloc_109_, 1, v_head_98_);
v___x_104_ = v_reuseFailAlloc_109_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
lean_object* v___x_105_; lean_object* v___x_107_; 
v___x_105_ = lp_HardPetal_HardPetal_pairsAdj(v_tail_99_);
if (v_isShared_102_ == 0)
{
lean_ctor_set(v___x_101_, 1, v___x_105_);
lean_ctor_set(v___x_101_, 0, v___x_104_);
v___x_107_ = v___x_101_;
goto v_reusejp_106_;
}
else
{
lean_object* v_reuseFailAlloc_108_; 
v_reuseFailAlloc_108_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_108_, 0, v___x_104_);
lean_ctor_set(v_reuseFailAlloc_108_, 1, v___x_105_);
v___x_107_ = v_reuseFailAlloc_108_;
goto v_reusejp_106_;
}
v_reusejp_106_:
{
return v___x_107_;
}
}
}
}
}
else
{
lean_object* v___x_113_; 
lean_dec(v_tail_93_);
lean_dec_ref_known(v_x_92_, 2);
v___x_113_ = lean_box(0);
return v___x_113_;
}
}
else
{
lean_object* v___x_114_; 
lean_dec(v_x_92_);
v___x_114_ = lean_box(0);
return v___x_114_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_pairsAtZero(lean_object* v_p_115_){
_start:
{
if (lean_obj_tag(v_p_115_) == 0)
{
lean_object* v___x_116_; 
v___x_116_ = lean_box(0);
return v___x_116_;
}
else
{
lean_object* v_tail_117_; lean_object* v___x_118_; 
v_tail_117_ = lean_ctor_get(v_p_115_, 1);
lean_inc(v_tail_117_);
lean_dec_ref_known(v_p_115_, 2);
v___x_118_ = lp_HardPetal_HardPetal_pairsAdj(v_tail_117_);
return v___x_118_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_swapMW(lean_object* v_m_119_, lean_object* v_w_120_, lean_object* v_x_121_){
_start:
{
uint8_t v___x_122_; 
v___x_122_ = lean_nat_dec_eq(v_x_121_, v_m_119_);
if (v___x_122_ == 0)
{
lean_object* v___x_123_; lean_object* v___x_124_; uint8_t v___x_125_; 
v___x_123_ = lean_unsigned_to_nat(1u);
v___x_124_ = lean_nat_add(v_m_119_, v___x_123_);
v___x_125_ = lean_nat_dec_eq(v_x_121_, v___x_124_);
lean_dec(v___x_124_);
if (v___x_125_ == 0)
{
uint8_t v___x_126_; 
v___x_126_ = lean_nat_dec_eq(v_x_121_, v_w_120_);
if (v___x_126_ == 0)
{
lean_object* v___x_127_; uint8_t v___x_128_; 
v___x_127_ = lean_nat_add(v_w_120_, v___x_123_);
v___x_128_ = lean_nat_dec_eq(v_x_121_, v___x_127_);
lean_dec(v___x_127_);
if (v___x_128_ == 0)
{
lean_inc(v_x_121_);
return v_x_121_;
}
else
{
lean_inc(v_w_120_);
return v_w_120_;
}
}
else
{
lean_object* v___x_129_; 
v___x_129_ = lean_nat_add(v_w_120_, v___x_123_);
return v___x_129_;
}
}
else
{
lean_inc(v_m_119_);
return v_m_119_;
}
}
else
{
lean_object* v___x_130_; lean_object* v___x_131_; 
v___x_130_ = lean_unsigned_to_nat(1u);
v___x_131_ = lean_nat_add(v_m_119_, v___x_130_);
return v___x_131_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_swapMW___boxed(lean_object* v_m_132_, lean_object* v_w_133_, lean_object* v_x_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = lp_HardPetal_HardPetal_swapMW(v_m_132_, v_w_133_, v_x_134_);
lean_dec(v_x_134_);
lean_dec(v_w_133_);
lean_dec(v_m_132_);
return v_res_135_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_samePair(lean_object* v_u_136_, lean_object* v_v_137_, lean_object* v_a_138_, lean_object* v_b_139_){
_start:
{
uint8_t v___x_143_; 
v___x_143_ = lean_nat_dec_eq(v_u_136_, v_a_138_);
if (v___x_143_ == 0)
{
goto v___jp_140_;
}
else
{
uint8_t v___x_144_; 
v___x_144_ = lean_nat_dec_eq(v_v_137_, v_b_139_);
if (v___x_144_ == 0)
{
goto v___jp_140_;
}
else
{
return v___x_144_;
}
}
v___jp_140_:
{
uint8_t v___x_141_; 
v___x_141_ = lean_nat_dec_eq(v_u_136_, v_b_139_);
if (v___x_141_ == 0)
{
return v___x_141_;
}
else
{
uint8_t v___x_142_; 
v___x_142_ = lean_nat_dec_eq(v_v_137_, v_a_138_);
return v___x_142_;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_samePair___boxed(lean_object* v_u_145_, lean_object* v_v_146_, lean_object* v_a_147_, lean_object* v_b_148_){
_start:
{
uint8_t v_res_149_; lean_object* v_r_150_; 
v_res_149_ = lp_HardPetal_HardPetal_samePair(v_u_145_, v_v_146_, v_a_147_, v_b_148_);
lean_dec(v_b_148_);
lean_dec(v_a_147_);
lean_dec(v_v_146_);
lean_dec(v_u_145_);
v_r_150_ = lean_box(v_res_149_);
return v_r_150_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_validOtherPair(lean_object* v_m_151_, lean_object* v_w_152_, lean_object* v_u_153_, lean_object* v_v_154_){
_start:
{
uint8_t v___y_156_; uint8_t v___y_157_; lean_object* v___x_159_; lean_object* v___x_160_; uint8_t v___x_161_; 
v___x_159_ = lean_unsigned_to_nat(1u);
v___x_160_ = lean_nat_add(v_w_152_, v___x_159_);
v___x_161_ = lp_HardPetal_HardPetal_samePair(v_u_153_, v_v_154_, v_m_151_, v___x_160_);
lean_dec(v___x_160_);
if (v___x_161_ == 0)
{
lean_object* v___x_162_; uint8_t v___x_163_; 
v___x_162_ = lean_nat_add(v_m_151_, v___x_159_);
v___x_163_ = lp_HardPetal_HardPetal_samePair(v_u_153_, v_v_154_, v___x_162_, v_w_152_);
lean_dec(v___x_162_);
if (v___x_163_ == 0)
{
lean_object* v___x_164_; lean_object* v___x_165_; uint8_t v___y_167_; uint8_t v___x_171_; 
v___x_164_ = lean_unsigned_to_nat(2u);
v___x_165_ = lean_nat_add(v_m_151_, v___x_164_);
v___x_171_ = lean_nat_dec_le(v___x_165_, v_u_153_);
if (v___x_171_ == 0)
{
v___y_167_ = v___x_171_;
goto v___jp_166_;
}
else
{
lean_object* v___x_172_; uint8_t v___x_173_; 
v___x_172_ = lean_nat_sub(v_w_152_, v___x_159_);
v___x_173_ = lean_nat_dec_le(v_u_153_, v___x_172_);
lean_dec(v___x_172_);
v___y_167_ = v___x_173_;
goto v___jp_166_;
}
v___jp_166_:
{
uint8_t v___x_168_; 
v___x_168_ = lean_nat_dec_le(v___x_165_, v_v_154_);
lean_dec(v___x_165_);
if (v___x_168_ == 0)
{
v___y_156_ = v___y_167_;
v___y_157_ = v___x_168_;
goto v___jp_155_;
}
else
{
lean_object* v___x_169_; uint8_t v___x_170_; 
v___x_169_ = lean_nat_sub(v_w_152_, v___x_159_);
v___x_170_ = lean_nat_dec_le(v_v_154_, v___x_169_);
lean_dec(v___x_169_);
if (v___x_170_ == 0)
{
v___y_156_ = v___y_167_;
v___y_157_ = v___x_170_;
goto v___jp_155_;
}
else
{
return v___y_167_;
}
}
}
}
else
{
return v___x_163_;
}
}
else
{
return v___x_161_;
}
v___jp_155_:
{
if (v___y_156_ == 0)
{
uint8_t v___x_158_; 
v___x_158_ = 1;
return v___x_158_;
}
else
{
return v___y_157_;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_validOtherPair___boxed(lean_object* v_m_174_, lean_object* v_w_175_, lean_object* v_u_176_, lean_object* v_v_177_){
_start:
{
uint8_t v_res_178_; lean_object* v_r_179_; 
v_res_178_ = lp_HardPetal_HardPetal_validOtherPair(v_m_174_, v_w_175_, v_u_176_, v_v_177_);
lean_dec(v_v_177_);
lean_dec(v_u_176_);
lean_dec(v_w_175_);
lean_dec(v_m_174_);
v_r_179_ = lean_box(v_res_178_);
return v_r_179_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_any___at___00HardPetal_isValidXMW_spec__1(lean_object* v_m_180_, lean_object* v_w_181_, lean_object* v_x_182_){
_start:
{
if (lean_obj_tag(v_x_182_) == 0)
{
uint8_t v___x_183_; 
v___x_183_ = 0;
return v___x_183_;
}
else
{
lean_object* v_head_184_; lean_object* v_tail_185_; lean_object* v_fst_186_; lean_object* v_snd_187_; lean_object* v___x_188_; lean_object* v___x_189_; uint8_t v___x_190_; 
v_head_184_ = lean_ctor_get(v_x_182_, 0);
v_tail_185_ = lean_ctor_get(v_x_182_, 1);
v_fst_186_ = lean_ctor_get(v_head_184_, 0);
v_snd_187_ = lean_ctor_get(v_head_184_, 1);
v___x_188_ = lean_unsigned_to_nat(1u);
v___x_189_ = lean_nat_add(v_m_180_, v___x_188_);
v___x_190_ = lp_HardPetal_HardPetal_samePair(v_fst_186_, v_snd_187_, v___x_189_, v_w_181_);
lean_dec(v___x_189_);
if (v___x_190_ == 0)
{
v_x_182_ = v_tail_185_;
goto _start;
}
else
{
return v___x_190_;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_any___at___00HardPetal_isValidXMW_spec__1___boxed(lean_object* v_m_192_, lean_object* v_w_193_, lean_object* v_x_194_){
_start:
{
uint8_t v_res_195_; lean_object* v_r_196_; 
v_res_195_ = lp_HardPetal_List_any___at___00HardPetal_isValidXMW_spec__1(v_m_192_, v_w_193_, v_x_194_);
lean_dec(v_x_194_);
lean_dec(v_w_193_);
lean_dec(v_m_192_);
v_r_196_ = lean_box(v_res_195_);
return v_r_196_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_any___at___00HardPetal_isValidXMW_spec__0(lean_object* v_w_197_, lean_object* v_m_198_, lean_object* v_x_199_){
_start:
{
if (lean_obj_tag(v_x_199_) == 0)
{
uint8_t v___x_200_; 
v___x_200_ = 0;
return v___x_200_;
}
else
{
lean_object* v_head_201_; lean_object* v_tail_202_; lean_object* v_fst_203_; lean_object* v_snd_204_; lean_object* v___x_205_; lean_object* v___x_206_; uint8_t v___x_207_; 
v_head_201_ = lean_ctor_get(v_x_199_, 0);
v_tail_202_ = lean_ctor_get(v_x_199_, 1);
v_fst_203_ = lean_ctor_get(v_head_201_, 0);
v_snd_204_ = lean_ctor_get(v_head_201_, 1);
v___x_205_ = lean_unsigned_to_nat(1u);
v___x_206_ = lean_nat_add(v_w_197_, v___x_205_);
v___x_207_ = lp_HardPetal_HardPetal_samePair(v_fst_203_, v_snd_204_, v_m_198_, v___x_206_);
lean_dec(v___x_206_);
if (v___x_207_ == 0)
{
v_x_199_ = v_tail_202_;
goto _start;
}
else
{
return v___x_207_;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_any___at___00HardPetal_isValidXMW_spec__0___boxed(lean_object* v_w_209_, lean_object* v_m_210_, lean_object* v_x_211_){
_start:
{
uint8_t v_res_212_; lean_object* v_r_213_; 
v_res_212_ = lp_HardPetal_List_any___at___00HardPetal_isValidXMW_spec__0(v_w_209_, v_m_210_, v_x_211_);
lean_dec(v_x_211_);
lean_dec(v_m_210_);
lean_dec(v_w_209_);
v_r_213_ = lean_box(v_res_212_);
return v_r_213_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_isValidXMW_spec__2(lean_object* v_m_214_, lean_object* v_w_215_, lean_object* v_x_216_){
_start:
{
if (lean_obj_tag(v_x_216_) == 0)
{
uint8_t v___x_217_; 
v___x_217_ = 1;
return v___x_217_;
}
else
{
lean_object* v_head_218_; lean_object* v_tail_219_; lean_object* v_fst_220_; lean_object* v_snd_221_; uint8_t v___x_222_; 
v_head_218_ = lean_ctor_get(v_x_216_, 0);
v_tail_219_ = lean_ctor_get(v_x_216_, 1);
v_fst_220_ = lean_ctor_get(v_head_218_, 0);
v_snd_221_ = lean_ctor_get(v_head_218_, 1);
v___x_222_ = lp_HardPetal_HardPetal_validOtherPair(v_m_214_, v_w_215_, v_fst_220_, v_snd_221_);
if (v___x_222_ == 0)
{
return v___x_222_;
}
else
{
v_x_216_ = v_tail_219_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_isValidXMW_spec__2___boxed(lean_object* v_m_224_, lean_object* v_w_225_, lean_object* v_x_226_){
_start:
{
uint8_t v_res_227_; lean_object* v_r_228_; 
v_res_227_ = lp_HardPetal_List_all___at___00HardPetal_isValidXMW_spec__2(v_m_224_, v_w_225_, v_x_226_);
lean_dec(v_x_226_);
lean_dec(v_w_225_);
lean_dec(v_m_224_);
v_r_228_ = lean_box(v_res_227_);
return v_r_228_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_isValidXMW(lean_object* v_ps_229_, lean_object* v_N_230_, lean_object* v_m_231_, lean_object* v_w_232_){
_start:
{
lean_object* v___x_233_; lean_object* v___x_234_; uint8_t v___x_235_; 
v___x_233_ = lean_unsigned_to_nat(2u);
v___x_234_ = lean_nat_add(v_m_231_, v___x_233_);
v___x_235_ = lean_nat_dec_le(v___x_234_, v_w_232_);
lean_dec(v___x_234_);
if (v___x_235_ == 0)
{
return v___x_235_;
}
else
{
lean_object* v___x_236_; lean_object* v___x_237_; uint8_t v___x_238_; 
v___x_236_ = lean_unsigned_to_nat(1u);
v___x_237_ = lean_nat_add(v_w_232_, v___x_236_);
v___x_238_ = lean_nat_dec_lt(v___x_237_, v_N_230_);
lean_dec(v___x_237_);
if (v___x_238_ == 0)
{
return v___x_238_;
}
else
{
uint8_t v___x_239_; 
v___x_239_ = lp_HardPetal_List_any___at___00HardPetal_isValidXMW_spec__0(v_w_232_, v_m_231_, v_ps_229_);
if (v___x_239_ == 0)
{
return v___x_239_;
}
else
{
uint8_t v___x_240_; 
v___x_240_ = lp_HardPetal_List_any___at___00HardPetal_isValidXMW_spec__1(v_m_231_, v_w_232_, v_ps_229_);
if (v___x_240_ == 0)
{
return v___x_240_;
}
else
{
uint8_t v___x_241_; 
v___x_241_ = lp_HardPetal_List_all___at___00HardPetal_isValidXMW_spec__2(v_m_231_, v_w_232_, v_ps_229_);
return v___x_241_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_isValidXMW___boxed(lean_object* v_ps_242_, lean_object* v_N_243_, lean_object* v_m_244_, lean_object* v_w_245_){
_start:
{
uint8_t v_res_246_; lean_object* v_r_247_; 
v_res_246_ = lp_HardPetal_HardPetal_isValidXMW(v_ps_242_, v_N_243_, v_m_244_, v_w_245_);
lean_dec(v_w_245_);
lean_dec(v_m_244_);
lean_dec(v_N_243_);
lean_dec(v_ps_242_);
v_r_247_ = lean_box(v_res_246_);
return v_r_247_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_any___at___00HardPetal_hasXMoveAtZeroB_spec__0(lean_object* v_ps_248_, lean_object* v___x_249_, lean_object* v___x_250_, lean_object* v_x_251_){
_start:
{
if (lean_obj_tag(v_x_251_) == 0)
{
uint8_t v___x_252_; 
v___x_252_ = 0;
return v___x_252_;
}
else
{
lean_object* v_head_253_; lean_object* v_tail_254_; uint8_t v___y_256_; lean_object* v_fst_258_; lean_object* v_snd_259_; lean_object* v___x_260_; lean_object* v___x_261_; uint8_t v___x_262_; lean_object* v___y_264_; lean_object* v___y_265_; lean_object* v___y_271_; uint8_t v___x_273_; 
v_head_253_ = lean_ctor_get(v_x_251_, 0);
v_tail_254_ = lean_ctor_get(v_x_251_, 1);
v_fst_258_ = lean_ctor_get(v_head_253_, 0);
v_snd_259_ = lean_ctor_get(v_head_253_, 1);
v___x_260_ = lean_unsigned_to_nat(1u);
v___x_261_ = lean_unsigned_to_nat(5u);
v___x_262_ = lean_nat_dec_lt(v___x_250_, v___x_261_);
v___x_273_ = lean_nat_dec_le(v_fst_258_, v_snd_259_);
if (v___x_273_ == 0)
{
v___y_271_ = v_snd_259_;
goto v___jp_270_;
}
else
{
v___y_271_ = v_fst_258_;
goto v___jp_270_;
}
v___jp_255_:
{
if (v___y_256_ == 0)
{
v_x_251_ = v_tail_254_;
goto _start;
}
else
{
return v___y_256_;
}
}
v___jp_263_:
{
lean_object* v___x_266_; uint8_t v___x_267_; 
v___x_266_ = lean_unsigned_to_nat(0u);
v___x_267_ = lean_nat_dec_eq(v___y_265_, v___x_266_);
if (v___x_267_ == 0)
{
lean_object* v___x_268_; uint8_t v___x_269_; 
v___x_268_ = lean_nat_sub(v___y_265_, v___x_260_);
v___x_269_ = lp_HardPetal_HardPetal_isValidXMW(v_ps_248_, v___x_249_, v___y_264_, v___x_268_);
lean_dec(v___x_268_);
v___y_256_ = v___x_269_;
goto v___jp_255_;
}
else
{
v___y_256_ = v___x_262_;
goto v___jp_255_;
}
}
v___jp_270_:
{
uint8_t v___x_272_; 
v___x_272_ = lean_nat_dec_le(v_fst_258_, v_snd_259_);
if (v___x_272_ == 0)
{
v___y_264_ = v___y_271_;
v___y_265_ = v_fst_258_;
goto v___jp_263_;
}
else
{
v___y_264_ = v___y_271_;
v___y_265_ = v_snd_259_;
goto v___jp_263_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_any___at___00HardPetal_hasXMoveAtZeroB_spec__0___boxed(lean_object* v_ps_274_, lean_object* v___x_275_, lean_object* v___x_276_, lean_object* v_x_277_){
_start:
{
uint8_t v_res_278_; lean_object* v_r_279_; 
v_res_278_ = lp_HardPetal_List_any___at___00HardPetal_hasXMoveAtZeroB_spec__0(v_ps_274_, v___x_275_, v___x_276_, v_x_277_);
lean_dec(v_x_277_);
lean_dec(v___x_276_);
lean_dec(v___x_275_);
lean_dec(v_ps_274_);
v_r_279_ = lean_box(v_res_278_);
return v_r_279_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_hasXMoveAtZeroB(lean_object* v_p_280_){
_start:
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; uint8_t v___x_285_; 
v___x_281_ = l_List_lengthTR___redArg(v_p_280_);
v___x_282_ = lean_unsigned_to_nat(2u);
v___x_283_ = lean_nat_mod(v___x_281_, v___x_282_);
v___x_284_ = lean_unsigned_to_nat(1u);
v___x_285_ = lean_nat_dec_eq(v___x_283_, v___x_284_);
lean_dec(v___x_283_);
if (v___x_285_ == 0)
{
lean_dec(v___x_281_);
lean_dec(v_p_280_);
return v___x_285_;
}
else
{
lean_object* v___x_286_; uint8_t v___x_287_; 
v___x_286_ = lean_unsigned_to_nat(5u);
v___x_287_ = lean_nat_dec_lt(v___x_281_, v___x_286_);
if (v___x_287_ == 0)
{
lean_object* v_ps_288_; uint8_t v___x_289_; 
v_ps_288_ = lp_HardPetal_HardPetal_pairsAtZero(v_p_280_);
v___x_289_ = lp_HardPetal_List_any___at___00HardPetal_hasXMoveAtZeroB_spec__0(v_ps_288_, v___x_281_, v___x_281_, v_ps_288_);
lean_dec(v___x_281_);
lean_dec(v_ps_288_);
return v___x_289_;
}
else
{
uint8_t v___x_290_; 
lean_dec(v___x_281_);
lean_dec(v_p_280_);
v___x_290_ = 0;
return v___x_290_;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_hasXMoveAtZeroB___boxed(lean_object* v_p_291_){
_start:
{
uint8_t v_res_292_; lean_object* v_r_293_; 
v_res_292_ = lp_HardPetal_HardPetal_hasXMoveAtZeroB(v_p_291_);
v_r_293_ = lean_box(v_res_292_);
return v_r_293_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_ctorIdx___impl(lean_object* v_x_294_){
_start:
{
lean_object* v___x_295_; 
v___x_295_ = lean_obj_tag_nat(v_x_294_);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_ctorIdx___impl___boxed(lean_object* v_x_296_){
_start:
{
lean_object* v_res_297_; 
v_res_297_ = lp_HardPetal_HardPetal_StepWitness_ctorIdx___impl(v_x_296_);
lean_dec(v_x_296_);
return v_res_297_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_ctorElim___redArg(lean_object* v_t_298_, lean_object* v_k_299_){
_start:
{
switch(lean_obj_tag(v_t_298_))
{
case 0:
{
lean_object* v_k_300_; lean_object* v___x_301_; 
v_k_300_ = lean_ctor_get(v_t_298_, 0);
lean_inc(v_k_300_);
lean_dec_ref_known(v_t_298_, 1);
v___x_301_ = lean_apply_1(v_k_299_, v_k_300_);
return v___x_301_;
}
case 3:
{
lean_object* v_j_302_; lean_object* v_m_303_; uint8_t v_rev_304_; lean_object* v___x_305_; lean_object* v___x_306_; 
v_j_302_ = lean_ctor_get(v_t_298_, 0);
lean_inc(v_j_302_);
v_m_303_ = lean_ctor_get(v_t_298_, 1);
lean_inc(v_m_303_);
v_rev_304_ = lean_ctor_get_uint8(v_t_298_, sizeof(void*)*2);
lean_dec_ref_known(v_t_298_, 2);
v___x_305_ = lean_box(v_rev_304_);
v___x_306_ = lean_apply_3(v_k_299_, v_j_302_, v_m_303_, v___x_305_);
return v___x_306_;
}
case 5:
{
lean_object* v_m_307_; lean_object* v_w_308_; lean_object* v___x_309_; 
v_m_307_ = lean_ctor_get(v_t_298_, 0);
lean_inc(v_m_307_);
v_w_308_ = lean_ctor_get(v_t_298_, 1);
lean_inc(v_w_308_);
lean_dec_ref_known(v_t_298_, 2);
v___x_309_ = lean_apply_2(v_k_299_, v_m_307_, v_w_308_);
return v___x_309_;
}
default: 
{
lean_dec(v_t_298_);
return v_k_299_;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_ctorElim(lean_object* v_motive_310_, lean_object* v_ctorIdx_311_, lean_object* v_t_312_, lean_object* v_h_313_, lean_object* v_k_314_){
_start:
{
lean_object* v___x_315_; 
v___x_315_ = lp_HardPetal_HardPetal_StepWitness_ctorElim___redArg(v_t_312_, v_k_314_);
return v___x_315_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_ctorElim___boxed(lean_object* v_motive_316_, lean_object* v_ctorIdx_317_, lean_object* v_t_318_, lean_object* v_h_319_, lean_object* v_k_320_){
_start:
{
lean_object* v_res_321_; 
v_res_321_ = lp_HardPetal_HardPetal_StepWitness_ctorElim(v_motive_316_, v_ctorIdx_317_, v_t_318_, v_h_319_, v_k_320_);
lean_dec(v_ctorIdx_317_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_cyc_elim___redArg(lean_object* v_t_322_, lean_object* v_cyc_323_){
_start:
{
lean_object* v___x_324_; 
v___x_324_ = lp_HardPetal_HardPetal_StepWitness_ctorElim___redArg(v_t_322_, v_cyc_323_);
return v___x_324_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_cyc_elim(lean_object* v_motive_325_, lean_object* v_t_326_, lean_object* v_h_327_, lean_object* v_cyc_328_){
_start:
{
lean_object* v___x_329_; 
v___x_329_ = lp_HardPetal_HardPetal_StepWitness_ctorElim___redArg(v_t_326_, v_cyc_328_);
return v___x_329_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_rot_elim___redArg(lean_object* v_t_330_, lean_object* v_rot_331_){
_start:
{
lean_object* v___x_332_; 
v___x_332_ = lp_HardPetal_HardPetal_StepWitness_ctorElim___redArg(v_t_330_, v_rot_331_);
return v___x_332_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_rot_elim(lean_object* v_motive_333_, lean_object* v_t_334_, lean_object* v_h_335_, lean_object* v_rot_336_){
_start:
{
lean_object* v___x_337_; 
v___x_337_ = lp_HardPetal_HardPetal_StepWitness_ctorElim___redArg(v_t_334_, v_rot_336_);
return v___x_337_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_sym_elim___redArg(lean_object* v_t_338_, lean_object* v_sym_339_){
_start:
{
lean_object* v___x_340_; 
v___x_340_ = lp_HardPetal_HardPetal_StepWitness_ctorElim___redArg(v_t_338_, v_sym_339_);
return v___x_340_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_sym_elim(lean_object* v_motive_341_, lean_object* v_t_342_, lean_object* v_h_343_, lean_object* v_sym_344_){
_start:
{
lean_object* v___x_345_; 
v___x_345_ = lp_HardPetal_HardPetal_StepWitness_ctorElim___redArg(v_t_342_, v_sym_344_);
return v___x_345_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_tPlus_elim___redArg(lean_object* v_t_346_, lean_object* v_tPlus_347_){
_start:
{
lean_object* v___x_348_; 
v___x_348_ = lp_HardPetal_HardPetal_StepWitness_ctorElim___redArg(v_t_346_, v_tPlus_347_);
return v___x_348_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_tPlus_elim(lean_object* v_motive_349_, lean_object* v_t_350_, lean_object* v_h_351_, lean_object* v_tPlus_352_){
_start:
{
lean_object* v___x_353_; 
v___x_353_ = lp_HardPetal_HardPetal_StepWitness_ctorElim___redArg(v_t_350_, v_tPlus_352_);
return v___x_353_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_tMinus_elim___redArg(lean_object* v_t_354_, lean_object* v_tMinus_355_){
_start:
{
lean_object* v___x_356_; 
v___x_356_ = lp_HardPetal_HardPetal_StepWitness_ctorElim___redArg(v_t_354_, v_tMinus_355_);
return v___x_356_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_tMinus_elim(lean_object* v_motive_357_, lean_object* v_t_358_, lean_object* v_h_359_, lean_object* v_tMinus_360_){
_start:
{
lean_object* v___x_361_; 
v___x_361_ = lp_HardPetal_HardPetal_StepWitness_ctorElim___redArg(v_t_358_, v_tMinus_360_);
return v___x_361_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_xMove_elim___redArg(lean_object* v_t_362_, lean_object* v_xMove_363_){
_start:
{
lean_object* v___x_364_; 
v___x_364_ = lp_HardPetal_HardPetal_StepWitness_ctorElim___redArg(v_t_362_, v_xMove_363_);
return v___x_364_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_StepWitness_xMove_elim(lean_object* v_motive_365_, lean_object* v_t_366_, lean_object* v_h_367_, lean_object* v_xMove_368_){
_start:
{
lean_object* v___x_369_; 
v___x_369_ = lp_HardPetal_HardPetal_StepWitness_ctorElim___redArg(v_t_366_, v_xMove_368_);
return v___x_369_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9(void){
_start:
{
lean_object* v___x_385_; lean_object* v___x_386_; 
v___x_385_ = lean_unsigned_to_nat(2u);
v___x_386_ = lean_nat_to_int(v___x_385_);
return v___x_386_;
}
}
static lean_object* _init_lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10(void){
_start:
{
lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_387_ = lean_unsigned_to_nat(1u);
v___x_388_ = lean_nat_to_int(v___x_387_);
return v___x_388_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr(lean_object* v_x_401_, lean_object* v_prec_402_){
_start:
{
lean_object* v___y_404_; lean_object* v___y_411_; lean_object* v___y_418_; 
switch(lean_obj_tag(v_x_401_))
{
case 0:
{
lean_object* v_k_424_; lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_444_; 
v_k_424_ = lean_ctor_get(v_x_401_, 0);
v_isSharedCheck_444_ = !lean_is_exclusive(v_x_401_);
if (v_isSharedCheck_444_ == 0)
{
v___x_426_ = v_x_401_;
v_isShared_427_ = v_isSharedCheck_444_;
goto v_resetjp_425_;
}
else
{
lean_inc(v_k_424_);
lean_dec(v_x_401_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_444_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
lean_object* v___y_429_; lean_object* v___x_440_; uint8_t v___x_441_; 
v___x_440_ = lean_unsigned_to_nat(1024u);
v___x_441_ = lean_nat_dec_le(v___x_440_, v_prec_402_);
if (v___x_441_ == 0)
{
lean_object* v___x_442_; 
v___x_442_ = lean_obj_once(&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9, &lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9_once, _init_lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9);
v___y_429_ = v___x_442_;
goto v___jp_428_;
}
else
{
lean_object* v___x_443_; 
v___x_443_ = lean_obj_once(&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10, &lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10_once, _init_lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10);
v___y_429_ = v___x_443_;
goto v___jp_428_;
}
v___jp_428_:
{
lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_433_; 
v___x_430_ = ((lean_object*)(lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__8));
v___x_431_ = l_Nat_reprFast(v_k_424_);
if (v_isShared_427_ == 0)
{
lean_ctor_set_tag(v___x_426_, 3);
lean_ctor_set(v___x_426_, 0, v___x_431_);
v___x_433_ = v___x_426_;
goto v_reusejp_432_;
}
else
{
lean_object* v_reuseFailAlloc_439_; 
v_reuseFailAlloc_439_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_439_, 0, v___x_431_);
v___x_433_ = v_reuseFailAlloc_439_;
goto v_reusejp_432_;
}
v_reusejp_432_:
{
lean_object* v___x_434_; lean_object* v___x_435_; uint8_t v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_434_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_434_, 0, v___x_430_);
lean_ctor_set(v___x_434_, 1, v___x_433_);
lean_inc(v___y_429_);
v___x_435_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_435_, 0, v___y_429_);
lean_ctor_set(v___x_435_, 1, v___x_434_);
v___x_436_ = 0;
v___x_437_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_437_, 0, v___x_435_);
lean_ctor_set_uint8(v___x_437_, sizeof(void*)*1, v___x_436_);
v___x_438_ = l_Repr_addAppParen(v___x_437_, v_prec_402_);
return v___x_438_;
}
}
}
}
case 1:
{
lean_object* v___x_445_; uint8_t v___x_446_; 
v___x_445_ = lean_unsigned_to_nat(1024u);
v___x_446_ = lean_nat_dec_le(v___x_445_, v_prec_402_);
if (v___x_446_ == 0)
{
lean_object* v___x_447_; 
v___x_447_ = lean_obj_once(&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9, &lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9_once, _init_lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9);
v___y_411_ = v___x_447_;
goto v___jp_410_;
}
else
{
lean_object* v___x_448_; 
v___x_448_ = lean_obj_once(&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10, &lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10_once, _init_lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10);
v___y_411_ = v___x_448_;
goto v___jp_410_;
}
}
case 2:
{
lean_object* v___x_449_; uint8_t v___x_450_; 
v___x_449_ = lean_unsigned_to_nat(1024u);
v___x_450_ = lean_nat_dec_le(v___x_449_, v_prec_402_);
if (v___x_450_ == 0)
{
lean_object* v___x_451_; 
v___x_451_ = lean_obj_once(&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9, &lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9_once, _init_lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9);
v___y_418_ = v___x_451_;
goto v___jp_417_;
}
else
{
lean_object* v___x_452_; 
v___x_452_ = lean_obj_once(&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10, &lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10_once, _init_lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10);
v___y_418_ = v___x_452_;
goto v___jp_417_;
}
}
case 3:
{
lean_object* v_j_453_; lean_object* v_m_454_; uint8_t v_rev_455_; lean_object* v___y_457_; lean_object* v___x_474_; uint8_t v___x_475_; 
v_j_453_ = lean_ctor_get(v_x_401_, 0);
lean_inc(v_j_453_);
v_m_454_ = lean_ctor_get(v_x_401_, 1);
lean_inc(v_m_454_);
v_rev_455_ = lean_ctor_get_uint8(v_x_401_, sizeof(void*)*2);
lean_dec_ref_known(v_x_401_, 2);
v___x_474_ = lean_unsigned_to_nat(1024u);
v___x_475_ = lean_nat_dec_le(v___x_474_, v_prec_402_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; 
v___x_476_ = lean_obj_once(&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9, &lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9_once, _init_lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9);
v___y_457_ = v___x_476_;
goto v___jp_456_;
}
else
{
lean_object* v___x_477_; 
v___x_477_ = lean_obj_once(&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10, &lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10_once, _init_lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10);
v___y_457_ = v___x_477_;
goto v___jp_456_;
}
v___jp_456_:
{
lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; uint8_t v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_458_ = lean_box(1);
v___x_459_ = ((lean_object*)(lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__13));
v___x_460_ = l_Nat_reprFast(v_j_453_);
v___x_461_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_461_, 0, v___x_460_);
v___x_462_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_462_, 0, v___x_459_);
lean_ctor_set(v___x_462_, 1, v___x_461_);
v___x_463_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_463_, 0, v___x_462_);
lean_ctor_set(v___x_463_, 1, v___x_458_);
v___x_464_ = l_Nat_reprFast(v_m_454_);
v___x_465_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_465_, 0, v___x_464_);
v___x_466_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_466_, 0, v___x_463_);
lean_ctor_set(v___x_466_, 1, v___x_465_);
v___x_467_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_467_, 0, v___x_466_);
lean_ctor_set(v___x_467_, 1, v___x_458_);
v___x_468_ = l_Bool_repr___redArg(v_rev_455_);
v___x_469_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_469_, 0, v___x_467_);
lean_ctor_set(v___x_469_, 1, v___x_468_);
lean_inc(v___y_457_);
v___x_470_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_470_, 0, v___y_457_);
lean_ctor_set(v___x_470_, 1, v___x_469_);
v___x_471_ = 0;
v___x_472_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_472_, 0, v___x_470_);
lean_ctor_set_uint8(v___x_472_, sizeof(void*)*1, v___x_471_);
v___x_473_ = l_Repr_addAppParen(v___x_472_, v_prec_402_);
return v___x_473_;
}
}
case 4:
{
lean_object* v___x_478_; uint8_t v___x_479_; 
v___x_478_ = lean_unsigned_to_nat(1024u);
v___x_479_ = lean_nat_dec_le(v___x_478_, v_prec_402_);
if (v___x_479_ == 0)
{
lean_object* v___x_480_; 
v___x_480_ = lean_obj_once(&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9, &lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9_once, _init_lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9);
v___y_404_ = v___x_480_;
goto v___jp_403_;
}
else
{
lean_object* v___x_481_; 
v___x_481_ = lean_obj_once(&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10, &lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10_once, _init_lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10);
v___y_404_ = v___x_481_;
goto v___jp_403_;
}
}
default: 
{
lean_object* v_m_482_; lean_object* v_w_483_; lean_object* v___x_485_; uint8_t v_isShared_486_; uint8_t v_isSharedCheck_508_; 
v_m_482_ = lean_ctor_get(v_x_401_, 0);
v_w_483_ = lean_ctor_get(v_x_401_, 1);
v_isSharedCheck_508_ = !lean_is_exclusive(v_x_401_);
if (v_isSharedCheck_508_ == 0)
{
v___x_485_ = v_x_401_;
v_isShared_486_ = v_isSharedCheck_508_;
goto v_resetjp_484_;
}
else
{
lean_inc(v_w_483_);
lean_inc(v_m_482_);
lean_dec(v_x_401_);
v___x_485_ = lean_box(0);
v_isShared_486_ = v_isSharedCheck_508_;
goto v_resetjp_484_;
}
v_resetjp_484_:
{
lean_object* v___y_488_; lean_object* v___x_504_; uint8_t v___x_505_; 
v___x_504_ = lean_unsigned_to_nat(1024u);
v___x_505_ = lean_nat_dec_le(v___x_504_, v_prec_402_);
if (v___x_505_ == 0)
{
lean_object* v___x_506_; 
v___x_506_ = lean_obj_once(&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9, &lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9_once, _init_lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__9);
v___y_488_ = v___x_506_;
goto v___jp_487_;
}
else
{
lean_object* v___x_507_; 
v___x_507_ = lean_obj_once(&lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10, &lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10_once, _init_lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__10);
v___y_488_ = v___x_507_;
goto v___jp_487_;
}
v___jp_487_:
{
lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_494_; 
v___x_489_ = lean_box(1);
v___x_490_ = ((lean_object*)(lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__16));
v___x_491_ = l_Nat_reprFast(v_m_482_);
v___x_492_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_492_, 0, v___x_491_);
if (v_isShared_486_ == 0)
{
lean_ctor_set(v___x_485_, 1, v___x_492_);
lean_ctor_set(v___x_485_, 0, v___x_490_);
v___x_494_ = v___x_485_;
goto v_reusejp_493_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v___x_490_);
lean_ctor_set(v_reuseFailAlloc_503_, 1, v___x_492_);
v___x_494_ = v_reuseFailAlloc_503_;
goto v_reusejp_493_;
}
v_reusejp_493_:
{
lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; uint8_t v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; 
v___x_495_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_495_, 0, v___x_494_);
lean_ctor_set(v___x_495_, 1, v___x_489_);
v___x_496_ = l_Nat_reprFast(v_w_483_);
v___x_497_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_497_, 0, v___x_496_);
v___x_498_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_498_, 0, v___x_495_);
lean_ctor_set(v___x_498_, 1, v___x_497_);
lean_inc(v___y_488_);
v___x_499_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_499_, 0, v___y_488_);
lean_ctor_set(v___x_499_, 1, v___x_498_);
v___x_500_ = 0;
v___x_501_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_501_, 0, v___x_499_);
lean_ctor_set_uint8(v___x_501_, sizeof(void*)*1, v___x_500_);
v___x_502_ = l_Repr_addAppParen(v___x_501_, v_prec_402_);
return v___x_502_;
}
}
}
}
}
v___jp_403_:
{
lean_object* v___x_405_; lean_object* v___x_406_; uint8_t v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_405_ = ((lean_object*)(lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__1));
lean_inc(v___y_404_);
v___x_406_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_406_, 0, v___y_404_);
lean_ctor_set(v___x_406_, 1, v___x_405_);
v___x_407_ = 0;
v___x_408_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_408_, 0, v___x_406_);
lean_ctor_set_uint8(v___x_408_, sizeof(void*)*1, v___x_407_);
v___x_409_ = l_Repr_addAppParen(v___x_408_, v_prec_402_);
return v___x_409_;
}
v___jp_410_:
{
lean_object* v___x_412_; lean_object* v___x_413_; uint8_t v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; 
v___x_412_ = ((lean_object*)(lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__3));
lean_inc(v___y_411_);
v___x_413_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_413_, 0, v___y_411_);
lean_ctor_set(v___x_413_, 1, v___x_412_);
v___x_414_ = 0;
v___x_415_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_415_, 0, v___x_413_);
lean_ctor_set_uint8(v___x_415_, sizeof(void*)*1, v___x_414_);
v___x_416_ = l_Repr_addAppParen(v___x_415_, v_prec_402_);
return v___x_416_;
}
v___jp_417_:
{
lean_object* v___x_419_; lean_object* v___x_420_; uint8_t v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_419_ = ((lean_object*)(lp_HardPetal_HardPetal_instReprStepWitness_repr___closed__5));
lean_inc(v___y_418_);
v___x_420_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_420_, 0, v___y_418_);
lean_ctor_set(v___x_420_, 1, v___x_419_);
v___x_421_ = 0;
v___x_422_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_422_, 0, v___x_420_);
lean_ctor_set_uint8(v___x_422_, sizeof(void*)*1, v___x_421_);
v___x_423_ = l_Repr_addAppParen(v___x_422_, v_prec_402_);
return v___x_423_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_instReprStepWitness_repr___boxed(lean_object* v_x_509_, lean_object* v_prec_510_){
_start:
{
lean_object* v_res_511_; 
v_res_511_ = lp_HardPetal_HardPetal_instReprStepWitness_repr(v_x_509_, v_prec_510_);
lean_dec(v_prec_510_);
return v_res_511_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_instDecidableEqStepWitness_decEq(lean_object* v_x_514_, lean_object* v_x_515_){
_start:
{
switch(lean_obj_tag(v_x_514_))
{
case 0:
{
if (lean_obj_tag(v_x_515_) == 0)
{
lean_object* v_k_516_; lean_object* v_k_517_; uint8_t v___x_518_; 
v_k_516_ = lean_ctor_get(v_x_514_, 0);
v_k_517_ = lean_ctor_get(v_x_515_, 0);
v___x_518_ = lean_nat_dec_eq(v_k_516_, v_k_517_);
return v___x_518_;
}
else
{
uint8_t v___x_519_; 
v___x_519_ = 0;
return v___x_519_;
}
}
case 1:
{
if (lean_obj_tag(v_x_515_) == 1)
{
uint8_t v___x_520_; 
v___x_520_ = 1;
return v___x_520_;
}
else
{
uint8_t v___x_521_; 
v___x_521_ = 0;
return v___x_521_;
}
}
case 2:
{
if (lean_obj_tag(v_x_515_) == 2)
{
uint8_t v___x_522_; 
v___x_522_ = 1;
return v___x_522_;
}
else
{
uint8_t v___x_523_; 
v___x_523_ = 0;
return v___x_523_;
}
}
case 3:
{
if (lean_obj_tag(v_x_515_) == 3)
{
lean_object* v_j_524_; lean_object* v_m_525_; uint8_t v_rev_526_; lean_object* v_j_527_; lean_object* v_m_528_; uint8_t v_rev_529_; uint8_t v___x_530_; 
v_j_524_ = lean_ctor_get(v_x_514_, 0);
v_m_525_ = lean_ctor_get(v_x_514_, 1);
v_rev_526_ = lean_ctor_get_uint8(v_x_514_, sizeof(void*)*2);
v_j_527_ = lean_ctor_get(v_x_515_, 0);
v_m_528_ = lean_ctor_get(v_x_515_, 1);
v_rev_529_ = lean_ctor_get_uint8(v_x_515_, sizeof(void*)*2);
v___x_530_ = lean_nat_dec_eq(v_j_524_, v_j_527_);
if (v___x_530_ == 0)
{
return v___x_530_;
}
else
{
uint8_t v___x_531_; 
v___x_531_ = lean_nat_dec_eq(v_m_525_, v_m_528_);
if (v___x_531_ == 0)
{
return v___x_531_;
}
else
{
if (v_rev_529_ == 0)
{
if (v_rev_526_ == 0)
{
return v___x_531_;
}
else
{
return v_rev_529_;
}
}
else
{
return v_rev_526_;
}
}
}
}
else
{
uint8_t v___x_532_; 
v___x_532_ = 0;
return v___x_532_;
}
}
case 4:
{
if (lean_obj_tag(v_x_515_) == 4)
{
uint8_t v___x_533_; 
v___x_533_ = 1;
return v___x_533_;
}
else
{
uint8_t v___x_534_; 
v___x_534_ = 0;
return v___x_534_;
}
}
default: 
{
if (lean_obj_tag(v_x_515_) == 5)
{
lean_object* v_m_535_; lean_object* v_w_536_; lean_object* v_m_537_; lean_object* v_w_538_; uint8_t v___x_539_; 
v_m_535_ = lean_ctor_get(v_x_514_, 0);
v_w_536_ = lean_ctor_get(v_x_514_, 1);
v_m_537_ = lean_ctor_get(v_x_515_, 0);
v_w_538_ = lean_ctor_get(v_x_515_, 1);
v___x_539_ = lean_nat_dec_eq(v_m_535_, v_m_537_);
if (v___x_539_ == 0)
{
return v___x_539_;
}
else
{
uint8_t v___x_540_; 
v___x_540_ = lean_nat_dec_eq(v_w_536_, v_w_538_);
return v___x_540_;
}
}
else
{
uint8_t v___x_541_; 
v___x_541_ = 0;
return v___x_541_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_instDecidableEqStepWitness_decEq___boxed(lean_object* v_x_542_, lean_object* v_x_543_){
_start:
{
uint8_t v_res_544_; lean_object* v_r_545_; 
v_res_544_ = lp_HardPetal_HardPetal_instDecidableEqStepWitness_decEq(v_x_542_, v_x_543_);
lean_dec(v_x_543_);
lean_dec(v_x_542_);
v_r_545_ = lean_box(v_res_544_);
return v_r_545_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_instDecidableEqStepWitness(lean_object* v_x_546_, lean_object* v_x_547_){
_start:
{
uint8_t v___x_548_; 
v___x_548_ = lp_HardPetal_HardPetal_instDecidableEqStepWitness_decEq(v_x_546_, v_x_547_);
return v___x_548_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_instDecidableEqStepWitness___boxed(lean_object* v_x_549_, lean_object* v_x_550_){
_start:
{
uint8_t v_res_551_; lean_object* v_r_552_; 
v_res_551_ = lp_HardPetal_HardPetal_instDecidableEqStepWitness(v_x_549_, v_x_550_);
lean_dec(v_x_550_);
lean_dec(v_x_549_);
v_r_552_ = lean_box(v_res_551_);
return v_r_552_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_applyWitness_spec__0(lean_object* v_head_553_, lean_object* v_head_554_, lean_object* v_a_555_, lean_object* v_a_556_){
_start:
{
if (lean_obj_tag(v_a_555_) == 0)
{
lean_object* v___x_557_; 
v___x_557_ = l_List_reverse___redArg(v_a_556_);
return v___x_557_;
}
else
{
lean_object* v_head_558_; lean_object* v_tail_559_; lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_575_; 
v_head_558_ = lean_ctor_get(v_a_555_, 0);
v_tail_559_ = lean_ctor_get(v_a_555_, 1);
v_isSharedCheck_575_ = !lean_is_exclusive(v_a_555_);
if (v_isSharedCheck_575_ == 0)
{
v___x_561_ = v_a_555_;
v_isShared_562_ = v_isSharedCheck_575_;
goto v_resetjp_560_;
}
else
{
lean_inc(v_tail_559_);
lean_inc(v_head_558_);
lean_dec(v_a_555_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_575_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
lean_object* v___y_564_; lean_object* v___y_570_; uint8_t v___x_574_; 
v___x_574_ = lean_nat_dec_le(v_head_553_, v_head_554_);
if (v___x_574_ == 0)
{
v___y_570_ = v_head_554_;
goto v___jp_569_;
}
else
{
v___y_570_ = v_head_553_;
goto v___jp_569_;
}
v___jp_563_:
{
lean_object* v___x_566_; 
if (v_isShared_562_ == 0)
{
lean_ctor_set(v___x_561_, 1, v_a_556_);
lean_ctor_set(v___x_561_, 0, v___y_564_);
v___x_566_ = v___x_561_;
goto v_reusejp_565_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v___y_564_);
lean_ctor_set(v_reuseFailAlloc_568_, 1, v_a_556_);
v___x_566_ = v_reuseFailAlloc_568_;
goto v_reusejp_565_;
}
v_reusejp_565_:
{
v_a_555_ = v_tail_559_;
v_a_556_ = v___x_566_;
goto _start;
}
}
v___jp_569_:
{
uint8_t v___x_571_; 
v___x_571_ = lean_nat_dec_lt(v_head_558_, v___y_570_);
if (v___x_571_ == 0)
{
lean_object* v___x_572_; lean_object* v___x_573_; 
v___x_572_ = lean_unsigned_to_nat(2u);
v___x_573_ = lean_nat_sub(v_head_558_, v___x_572_);
lean_dec(v_head_558_);
v___y_564_ = v___x_573_;
goto v___jp_563_;
}
else
{
v___y_564_ = v_head_558_;
goto v___jp_563_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_applyWitness_spec__0___boxed(lean_object* v_head_576_, lean_object* v_head_577_, lean_object* v_a_578_, lean_object* v_a_579_){
_start:
{
lean_object* v_res_580_; 
v_res_580_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_applyWitness_spec__0(v_head_576_, v_head_577_, v_a_578_, v_a_579_);
lean_dec(v_head_577_);
lean_dec(v_head_576_);
return v_res_580_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_applyWitness_spec__1(lean_object* v_m_581_, lean_object* v_w_582_, lean_object* v_a_583_, lean_object* v_a_584_){
_start:
{
if (lean_obj_tag(v_a_583_) == 0)
{
lean_object* v___x_585_; 
v___x_585_ = l_List_reverse___redArg(v_a_584_);
return v___x_585_;
}
else
{
lean_object* v_head_586_; lean_object* v_tail_587_; lean_object* v___x_589_; uint8_t v_isShared_590_; uint8_t v_isSharedCheck_596_; 
v_head_586_ = lean_ctor_get(v_a_583_, 0);
v_tail_587_ = lean_ctor_get(v_a_583_, 1);
v_isSharedCheck_596_ = !lean_is_exclusive(v_a_583_);
if (v_isSharedCheck_596_ == 0)
{
v___x_589_ = v_a_583_;
v_isShared_590_ = v_isSharedCheck_596_;
goto v_resetjp_588_;
}
else
{
lean_inc(v_tail_587_);
lean_inc(v_head_586_);
lean_dec(v_a_583_);
v___x_589_ = lean_box(0);
v_isShared_590_ = v_isSharedCheck_596_;
goto v_resetjp_588_;
}
v_resetjp_588_:
{
lean_object* v___x_591_; lean_object* v___x_593_; 
v___x_591_ = lp_HardPetal_HardPetal_swapMW(v_m_581_, v_w_582_, v_head_586_);
lean_dec(v_head_586_);
if (v_isShared_590_ == 0)
{
lean_ctor_set(v___x_589_, 1, v_a_584_);
lean_ctor_set(v___x_589_, 0, v___x_591_);
v___x_593_ = v___x_589_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_595_; 
v_reuseFailAlloc_595_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_595_, 0, v___x_591_);
lean_ctor_set(v_reuseFailAlloc_595_, 1, v_a_584_);
v___x_593_ = v_reuseFailAlloc_595_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
v_a_583_ = v_tail_587_;
v_a_584_ = v___x_593_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_applyWitness_spec__1___boxed(lean_object* v_m_597_, lean_object* v_w_598_, lean_object* v_a_599_, lean_object* v_a_600_){
_start:
{
lean_object* v_res_601_; 
v_res_601_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_applyWitness_spec__1(v_m_597_, v_w_598_, v_a_599_, v_a_600_);
lean_dec(v_w_598_);
lean_dec(v_m_597_);
return v_res_601_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_applyWitness(lean_object* v_B_602_, lean_object* v_p_603_, lean_object* v_s_604_){
_start:
{
lean_object* v___x_605_; uint8_t v___x_606_; 
v___x_605_ = l_List_lengthTR___redArg(v_p_603_);
v___x_606_ = lean_nat_dec_lt(v_B_602_, v___x_605_);
if (v___x_606_ == 0)
{
switch(lean_obj_tag(v_s_604_))
{
case 0:
{
lean_object* v_k_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_615_; 
lean_dec(v___x_605_);
v_k_607_ = lean_ctor_get(v_s_604_, 0);
v_isSharedCheck_615_ = !lean_is_exclusive(v_s_604_);
if (v_isSharedCheck_615_ == 0)
{
v___x_609_ = v_s_604_;
v_isShared_610_ = v_isSharedCheck_615_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_k_607_);
lean_dec(v_s_604_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_615_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
lean_object* v___x_611_; lean_object* v___x_613_; 
v___x_611_ = lp_HardPetal_HardPetal_rotPos(v_k_607_, v_p_603_);
lean_dec(v_k_607_);
if (v_isShared_610_ == 0)
{
lean_ctor_set_tag(v___x_609_, 1);
lean_ctor_set(v___x_609_, 0, v___x_611_);
v___x_613_ = v___x_609_;
goto v_reusejp_612_;
}
else
{
lean_object* v_reuseFailAlloc_614_; 
v_reuseFailAlloc_614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_614_, 0, v___x_611_);
v___x_613_ = v_reuseFailAlloc_614_;
goto v_reusejp_612_;
}
v_reusejp_612_:
{
return v___x_613_;
}
}
}
case 1:
{
lean_object* v___x_616_; lean_object* v___x_617_; 
lean_dec(v___x_605_);
v___x_616_ = lp_HardPetal_HardPetal_rotHeight(v_p_603_);
v___x_617_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_617_, 0, v___x_616_);
return v___x_617_;
}
case 2:
{
lean_object* v___x_618_; lean_object* v___x_619_; 
lean_dec(v___x_605_);
v___x_618_ = lp_HardPetal_HardPetal_symWord(v_p_603_);
v___x_619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_619_, 0, v___x_618_);
return v___x_619_;
}
case 3:
{
lean_object* v_j_620_; lean_object* v_m_621_; uint8_t v_rev_622_; uint8_t v___x_623_; 
v_j_620_ = lean_ctor_get(v_s_604_, 0);
lean_inc(v_j_620_);
v_m_621_ = lean_ctor_get(v_s_604_, 1);
lean_inc(v_m_621_);
v_rev_622_ = lean_ctor_get_uint8(v_s_604_, sizeof(void*)*2);
lean_dec_ref_known(v_s_604_, 2);
v___x_623_ = lean_nat_dec_le(v_j_620_, v___x_605_);
if (v___x_623_ == 0)
{
lean_object* v___x_624_; 
lean_dec(v_m_621_);
lean_dec(v_j_620_);
lean_dec(v___x_605_);
lean_dec(v_p_603_);
v___x_624_ = lean_box(0);
return v___x_624_;
}
else
{
uint8_t v___x_625_; 
v___x_625_ = lean_nat_dec_le(v_m_621_, v___x_605_);
if (v___x_625_ == 0)
{
lean_object* v___x_626_; 
lean_dec(v_m_621_);
lean_dec(v_j_620_);
lean_dec(v___x_605_);
lean_dec(v_p_603_);
v___x_626_ = lean_box(0);
return v___x_626_;
}
else
{
lean_object* v___x_627_; lean_object* v___x_628_; uint8_t v___x_629_; 
v___x_627_ = lean_unsigned_to_nat(2u);
v___x_628_ = lean_nat_add(v___x_605_, v___x_627_);
lean_dec(v___x_605_);
v___x_629_ = lean_nat_dec_le(v___x_628_, v_B_602_);
lean_dec(v___x_628_);
if (v___x_629_ == 0)
{
lean_object* v___x_630_; 
lean_dec(v_m_621_);
lean_dec(v_j_620_);
lean_dec(v_p_603_);
v___x_630_ = lean_box(0);
return v___x_630_;
}
else
{
lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_631_ = lp_HardPetal_HardPetal_tPlusAt(v_p_603_, v_j_620_, v_m_621_, v_rev_622_);
v___x_632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_632_, 0, v___x_631_);
return v___x_632_;
}
}
}
}
case 4:
{
lean_dec(v___x_605_);
if (lean_obj_tag(v_p_603_) == 1)
{
lean_object* v_tail_633_; 
v_tail_633_ = lean_ctor_get(v_p_603_, 1);
lean_inc(v_tail_633_);
if (lean_obj_tag(v_tail_633_) == 1)
{
lean_object* v_head_634_; lean_object* v_head_635_; lean_object* v_tail_636_; lean_object* v___x_641_; lean_object* v___x_642_; uint8_t v___x_643_; 
v_head_634_ = lean_ctor_get(v_p_603_, 0);
lean_inc(v_head_634_);
lean_dec_ref_known(v_p_603_, 2);
v_head_635_ = lean_ctor_get(v_tail_633_, 0);
lean_inc(v_head_635_);
v_tail_636_ = lean_ctor_get(v_tail_633_, 1);
lean_inc(v_tail_636_);
lean_dec_ref_known(v_tail_633_, 2);
v___x_641_ = lean_unsigned_to_nat(1u);
v___x_642_ = lean_nat_add(v_head_634_, v___x_641_);
v___x_643_ = lean_nat_dec_eq(v___x_642_, v_head_635_);
lean_dec(v___x_642_);
if (v___x_643_ == 0)
{
lean_object* v___x_644_; uint8_t v___x_645_; 
v___x_644_ = lean_nat_add(v_head_635_, v___x_641_);
v___x_645_ = lean_nat_dec_eq(v___x_644_, v_head_634_);
lean_dec(v___x_644_);
if (v___x_645_ == 0)
{
lean_object* v___x_646_; 
lean_dec(v_tail_636_);
lean_dec(v_head_635_);
lean_dec(v_head_634_);
v___x_646_ = lean_box(0);
return v___x_646_;
}
else
{
goto v___jp_637_;
}
}
else
{
goto v___jp_637_;
}
v___jp_637_:
{
lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; 
v___x_638_ = lean_box(0);
v___x_639_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_applyWitness_spec__0(v_head_634_, v_head_635_, v_tail_636_, v___x_638_);
lean_dec(v_head_635_);
lean_dec(v_head_634_);
v___x_640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_640_, 0, v___x_639_);
return v___x_640_;
}
}
else
{
lean_object* v___x_647_; 
lean_dec_ref_known(v_p_603_, 2);
lean_dec(v_tail_633_);
v___x_647_ = lean_box(0);
return v___x_647_;
}
}
else
{
lean_object* v___x_648_; 
lean_dec(v_p_603_);
v___x_648_ = lean_box(0);
return v___x_648_;
}
}
default: 
{
lean_object* v_m_649_; lean_object* v_w_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; uint8_t v___x_654_; 
v_m_649_ = lean_ctor_get(v_s_604_, 0);
lean_inc(v_m_649_);
v_w_650_ = lean_ctor_get(v_s_604_, 1);
lean_inc(v_w_650_);
lean_dec_ref_known(v_s_604_, 2);
v___x_651_ = lean_unsigned_to_nat(2u);
v___x_652_ = lean_nat_mod(v___x_605_, v___x_651_);
v___x_653_ = lean_unsigned_to_nat(1u);
v___x_654_ = lean_nat_dec_eq(v___x_652_, v___x_653_);
lean_dec(v___x_652_);
if (v___x_654_ == 0)
{
lean_object* v___x_655_; 
lean_dec(v_w_650_);
lean_dec(v_m_649_);
lean_dec(v___x_605_);
lean_dec(v_p_603_);
v___x_655_ = lean_box(0);
return v___x_655_;
}
else
{
lean_object* v___x_656_; uint8_t v___x_657_; 
v___x_656_ = lean_unsigned_to_nat(5u);
v___x_657_ = lean_nat_dec_le(v___x_656_, v___x_605_);
if (v___x_657_ == 0)
{
lean_object* v___x_658_; 
lean_dec(v_w_650_);
lean_dec(v_m_649_);
lean_dec(v___x_605_);
lean_dec(v_p_603_);
v___x_658_ = lean_box(0);
return v___x_658_;
}
else
{
lean_object* v_ps_659_; uint8_t v___x_660_; 
lean_inc(v_p_603_);
v_ps_659_ = lp_HardPetal_HardPetal_pairsAtZero(v_p_603_);
v___x_660_ = lp_HardPetal_HardPetal_isValidXMW(v_ps_659_, v___x_605_, v_m_649_, v_w_650_);
lean_dec(v___x_605_);
lean_dec(v_ps_659_);
if (v___x_660_ == 0)
{
lean_object* v___x_661_; 
lean_dec(v_w_650_);
lean_dec(v_m_649_);
lean_dec(v_p_603_);
v___x_661_ = lean_box(0);
return v___x_661_;
}
else
{
lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_662_ = lean_box(0);
v___x_663_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_applyWitness_spec__1(v_m_649_, v_w_650_, v_p_603_, v___x_662_);
lean_dec(v_w_650_);
lean_dec(v_m_649_);
v___x_664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_664_, 0, v___x_663_);
return v___x_664_;
}
}
}
}
}
}
else
{
lean_object* v___x_665_; 
lean_dec(v___x_605_);
lean_dec(v_s_604_);
lean_dec(v_p_603_);
v___x_665_ = lean_box(0);
return v___x_665_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_applyWitness___boxed(lean_object* v_B_666_, lean_object* v_p_667_, lean_object* v_s_668_){
_start:
{
lean_object* v_res_669_; 
v_res_669_ = lp_HardPetal_HardPetal_applyWitness(v_B_666_, v_p_667_, v_s_668_);
lean_dec(v_B_666_);
return v_res_669_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_verifyTranscriptB(lean_object* v_B_670_, lean_object* v_p_671_, lean_object* v_q_672_, lean_object* v_x_673_){
_start:
{
if (lean_obj_tag(v_x_673_) == 0)
{
lean_object* v___x_674_; uint8_t v___x_675_; 
v___x_674_ = l_List_lengthTR___redArg(v_p_671_);
v___x_675_ = lean_nat_dec_le(v___x_674_, v_B_670_);
lean_dec(v___x_674_);
if (v___x_675_ == 0)
{
lean_dec(v_p_671_);
return v___x_675_;
}
else
{
uint8_t v___x_676_; 
v___x_676_ = lp_HardPetal_List_beq___at___00HardPetal_cyclicEqB_spec__0(v_p_671_, v_q_672_);
lean_dec(v_p_671_);
return v___x_676_;
}
}
else
{
lean_object* v_head_677_; lean_object* v_tail_678_; lean_object* v___x_679_; 
v_head_677_ = lean_ctor_get(v_x_673_, 0);
lean_inc(v_head_677_);
v_tail_678_ = lean_ctor_get(v_x_673_, 1);
lean_inc(v_tail_678_);
lean_dec_ref_known(v_x_673_, 2);
v___x_679_ = lp_HardPetal_HardPetal_applyWitness(v_B_670_, v_p_671_, v_head_677_);
if (lean_obj_tag(v___x_679_) == 0)
{
uint8_t v___x_680_; 
lean_dec(v_tail_678_);
v___x_680_ = 0;
return v___x_680_;
}
else
{
lean_object* v_val_681_; 
v_val_681_ = lean_ctor_get(v___x_679_, 0);
lean_inc(v_val_681_);
lean_dec_ref_known(v___x_679_, 1);
v_p_671_ = v_val_681_;
v_x_673_ = v_tail_678_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_verifyTranscriptB___boxed(lean_object* v_B_683_, lean_object* v_p_684_, lean_object* v_q_685_, lean_object* v_x_686_){
_start:
{
uint8_t v_res_687_; lean_object* v_r_688_; 
v_res_687_ = lp_HardPetal_HardPetal_verifyTranscriptB(v_B_683_, v_p_684_, v_q_685_, v_x_686_);
lean_dec(v_q_685_);
lean_dec(v_B_683_);
v_r_688_ = lean_box(v_res_687_);
return v_r_688_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_Moves_0__HardPetal_verifyTranscriptB_match__1_splitter___redArg(lean_object* v_x_689_, lean_object* v_h__1_690_, lean_object* v_h__2_691_){
_start:
{
if (lean_obj_tag(v_x_689_) == 0)
{
lean_object* v___x_692_; lean_object* v___x_693_; 
lean_dec(v_h__2_691_);
v___x_692_ = lean_box(0);
v___x_693_ = lean_apply_1(v_h__1_690_, v___x_692_);
return v___x_693_;
}
else
{
lean_object* v_val_694_; lean_object* v___x_695_; 
lean_dec(v_h__1_690_);
v_val_694_ = lean_ctor_get(v_x_689_, 0);
lean_inc(v_val_694_);
lean_dec_ref_known(v_x_689_, 1);
v___x_695_ = lean_apply_1(v_h__2_691_, v_val_694_);
return v___x_695_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_Moves_0__HardPetal_verifyTranscriptB_match__1_splitter(lean_object* v_motive_696_, lean_object* v_x_697_, lean_object* v_h__1_698_, lean_object* v_h__2_699_){
_start:
{
if (lean_obj_tag(v_x_697_) == 0)
{
lean_object* v___x_700_; lean_object* v___x_701_; 
lean_dec(v_h__2_699_);
v___x_700_ = lean_box(0);
v___x_701_ = lean_apply_1(v_h__1_698_, v___x_700_);
return v___x_701_;
}
else
{
lean_object* v_val_702_; lean_object* v___x_703_; 
lean_dec(v_h__1_698_);
v_val_702_ = lean_ctor_get(v_x_697_, 0);
lean_inc(v_val_702_);
lean_dec_ref_known(v_x_697_, 1);
v___x_703_ = lean_apply_1(v_h__2_699_, v_val_702_);
return v___x_703_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_Moves_0__HardPetal_pairsAdj_match__1_splitter___redArg(lean_object* v_x_704_, lean_object* v_h__1_705_, lean_object* v_h__2_706_){
_start:
{
if (lean_obj_tag(v_x_704_) == 1)
{
lean_object* v_tail_707_; 
v_tail_707_ = lean_ctor_get(v_x_704_, 1);
if (lean_obj_tag(v_tail_707_) == 1)
{
lean_object* v_head_708_; lean_object* v_head_709_; lean_object* v_tail_710_; lean_object* v___x_711_; 
lean_inc_ref(v_tail_707_);
lean_dec(v_h__2_706_);
v_head_708_ = lean_ctor_get(v_x_704_, 0);
lean_inc(v_head_708_);
lean_dec_ref_known(v_x_704_, 2);
v_head_709_ = lean_ctor_get(v_tail_707_, 0);
lean_inc(v_head_709_);
v_tail_710_ = lean_ctor_get(v_tail_707_, 1);
lean_inc(v_tail_710_);
lean_dec_ref_known(v_tail_707_, 2);
v___x_711_ = lean_apply_3(v_h__1_705_, v_head_708_, v_head_709_, v_tail_710_);
return v___x_711_;
}
else
{
lean_object* v___x_712_; 
lean_dec(v_h__1_705_);
v___x_712_ = lean_apply_2(v_h__2_706_, v_x_704_, lean_box(0));
return v___x_712_;
}
}
else
{
lean_object* v___x_713_; 
lean_dec(v_h__1_705_);
v___x_713_ = lean_apply_2(v_h__2_706_, v_x_704_, lean_box(0));
return v___x_713_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_Moves_0__HardPetal_pairsAdj_match__1_splitter(lean_object* v_motive_714_, lean_object* v_x_715_, lean_object* v_h__1_716_, lean_object* v_h__2_717_){
_start:
{
if (lean_obj_tag(v_x_715_) == 1)
{
lean_object* v_tail_718_; 
v_tail_718_ = lean_ctor_get(v_x_715_, 1);
if (lean_obj_tag(v_tail_718_) == 1)
{
lean_object* v_head_719_; lean_object* v_head_720_; lean_object* v_tail_721_; lean_object* v___x_722_; 
lean_inc_ref(v_tail_718_);
lean_dec(v_h__2_717_);
v_head_719_ = lean_ctor_get(v_x_715_, 0);
lean_inc(v_head_719_);
lean_dec_ref_known(v_x_715_, 2);
v_head_720_ = lean_ctor_get(v_tail_718_, 0);
lean_inc(v_head_720_);
v_tail_721_ = lean_ctor_get(v_tail_718_, 1);
lean_inc(v_tail_721_);
lean_dec_ref_known(v_tail_718_, 2);
v___x_722_ = lean_apply_3(v_h__1_716_, v_head_719_, v_head_720_, v_tail_721_);
return v___x_722_;
}
else
{
lean_object* v___x_723_; 
lean_dec(v_h__1_716_);
v___x_723_ = lean_apply_2(v_h__2_717_, v_x_715_, lean_box(0));
return v___x_723_;
}
}
else
{
lean_object* v___x_724_; 
lean_dec(v_h__1_716_);
v___x_724_ = lean_apply_2(v_h__2_717_, v_x_715_, lean_box(0));
return v___x_724_;
}
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_HardPetal_HardPetal_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_HardPetal_HardPetal_Moves(uint8_t builtin) {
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
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
