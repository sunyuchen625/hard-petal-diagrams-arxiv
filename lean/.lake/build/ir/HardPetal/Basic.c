// Lean compiler output
// Module: HardPetal.Basic
// Imports: public import Init public meta import Init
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_List_drop___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_List_range(lean_object*);
lean_object* l_List_zipWith___at___00List_zip_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_countP_go___at___00HardPetal_isPetalWordB_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_countP_go___at___00HardPetal_isPetalWordB_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_isPetalWordB_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_isPetalWordB_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_isPetalWordB(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_isPetalWordB___boxed(lean_object*);
static const lean_array_object lp_HardPetal_HardPetal_rotPos___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* lp_HardPetal_HardPetal_rotPos___closed__0 = (const lean_object*)&lp_HardPetal_HardPetal_rotPos___closed__0_value;
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_rotPos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_rotPos___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_List_beq___at___00HardPetal_cyclicEqB_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_beq___at___00HardPetal_cyclicEqB_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_List_any___at___00HardPetal_cyclicEqB_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_any___at___00HardPetal_cyclicEqB_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_cyclicEqB(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_cyclicEqB___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_rotHeight_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_rotHeight_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_rotHeight(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_symWord_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_symWord_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_symWord(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_adjPairs(lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_List_countP_go___at___00HardPetal_isPetalWordB_spec__0(lean_object* v_x_1_, lean_object* v_a_2_, lean_object* v_a_3_){
_start:
{
if (lean_obj_tag(v_a_2_) == 0)
{
return v_a_3_;
}
else
{
lean_object* v_head_4_; lean_object* v_tail_5_; uint8_t v___x_6_; 
v_head_4_ = lean_ctor_get(v_a_2_, 0);
v_tail_5_ = lean_ctor_get(v_a_2_, 1);
v___x_6_ = lean_nat_dec_eq(v_head_4_, v_x_1_);
if (v___x_6_ == 0)
{
v_a_2_ = v_tail_5_;
goto _start;
}
else
{
lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_8_ = lean_unsigned_to_nat(1u);
v___x_9_ = lean_nat_add(v_a_3_, v___x_8_);
lean_dec(v_a_3_);
v_a_2_ = v_tail_5_;
v_a_3_ = v___x_9_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_countP_go___at___00HardPetal_isPetalWordB_spec__0___boxed(lean_object* v_x_11_, lean_object* v_a_12_, lean_object* v_a_13_){
_start:
{
lean_object* v_res_14_; 
v_res_14_ = lp_HardPetal_List_countP_go___at___00HardPetal_isPetalWordB_spec__0(v_x_11_, v_a_12_, v_a_13_);
lean_dec(v_a_12_);
lean_dec(v_x_11_);
return v_res_14_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_all___at___00HardPetal_isPetalWordB_spec__1(lean_object* v_p_15_, lean_object* v_x_16_){
_start:
{
if (lean_obj_tag(v_x_16_) == 0)
{
uint8_t v___x_17_; 
v___x_17_ = 1;
return v___x_17_;
}
else
{
lean_object* v_head_18_; lean_object* v_tail_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; uint8_t v___x_23_; 
v_head_18_ = lean_ctor_get(v_x_16_, 0);
v_tail_19_ = lean_ctor_get(v_x_16_, 1);
v___x_20_ = lean_unsigned_to_nat(0u);
v___x_21_ = lp_HardPetal_List_countP_go___at___00HardPetal_isPetalWordB_spec__0(v_head_18_, v_p_15_, v___x_20_);
v___x_22_ = lean_unsigned_to_nat(1u);
v___x_23_ = lean_nat_dec_eq(v___x_21_, v___x_22_);
lean_dec(v___x_21_);
if (v___x_23_ == 0)
{
return v___x_23_;
}
else
{
v_x_16_ = v_tail_19_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_all___at___00HardPetal_isPetalWordB_spec__1___boxed(lean_object* v_p_25_, lean_object* v_x_26_){
_start:
{
uint8_t v_res_27_; lean_object* v_r_28_; 
v_res_27_ = lp_HardPetal_List_all___at___00HardPetal_isPetalWordB_spec__1(v_p_25_, v_x_26_);
lean_dec(v_x_26_);
lean_dec(v_p_25_);
v_r_28_ = lean_box(v_res_27_);
return v_r_28_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_isPetalWordB(lean_object* v_p_29_){
_start:
{
lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; uint8_t v___x_34_; 
v___x_30_ = l_List_lengthTR___redArg(v_p_29_);
v___x_31_ = lean_unsigned_to_nat(2u);
v___x_32_ = lean_nat_mod(v___x_30_, v___x_31_);
v___x_33_ = lean_unsigned_to_nat(1u);
v___x_34_ = lean_nat_dec_eq(v___x_32_, v___x_33_);
lean_dec(v___x_32_);
if (v___x_34_ == 0)
{
lean_dec(v___x_30_);
return v___x_34_;
}
else
{
uint8_t v___x_35_; 
v___x_35_ = lean_nat_dec_le(v___x_33_, v___x_30_);
if (v___x_35_ == 0)
{
lean_dec(v___x_30_);
return v___x_35_;
}
else
{
lean_object* v___x_36_; uint8_t v___x_37_; 
v___x_36_ = l_List_range(v___x_30_);
v___x_37_ = lp_HardPetal_List_all___at___00HardPetal_isPetalWordB_spec__1(v_p_29_, v___x_36_);
lean_dec(v___x_36_);
return v___x_37_;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_isPetalWordB___boxed(lean_object* v_p_38_){
_start:
{
uint8_t v_res_39_; lean_object* v_r_40_; 
v_res_39_ = lp_HardPetal_HardPetal_isPetalWordB(v_p_38_);
lean_dec(v_p_38_);
v_r_40_ = lean_box(v_res_39_);
return v_r_40_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_rotPos(lean_object* v_k_43_, lean_object* v_p_44_){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; uint8_t v___x_47_; 
v___x_45_ = l_List_lengthTR___redArg(v_p_44_);
v___x_46_ = lean_unsigned_to_nat(0u);
v___x_47_ = lean_nat_dec_eq(v___x_45_, v___x_46_);
if (v___x_47_ == 0)
{
lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_48_ = lean_nat_mod(v_k_43_, v___x_45_);
lean_dec(v___x_45_);
lean_inc(v___x_48_);
v___x_49_ = l_List_drop___redArg(v___x_48_, v_p_44_);
v___x_50_ = ((lean_object*)(lp_HardPetal_HardPetal_rotPos___closed__0));
lean_inc(v_p_44_);
v___x_51_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v_p_44_, v_p_44_, v___x_48_, v___x_50_);
lean_dec(v_p_44_);
v___x_52_ = l_List_appendTR___redArg(v___x_49_, v___x_51_);
return v___x_52_;
}
else
{
lean_object* v___x_53_; 
lean_dec(v___x_45_);
lean_dec(v_p_44_);
v___x_53_ = lean_box(0);
return v___x_53_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_rotPos___boxed(lean_object* v_k_54_, lean_object* v_p_55_){
_start:
{
lean_object* v_res_56_; 
v_res_56_ = lp_HardPetal_HardPetal_rotPos(v_k_54_, v_p_55_);
lean_dec(v_k_54_);
return v_res_56_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_beq___at___00HardPetal_cyclicEqB_spec__0(lean_object* v_x_57_, lean_object* v_x_58_){
_start:
{
if (lean_obj_tag(v_x_57_) == 0)
{
if (lean_obj_tag(v_x_58_) == 0)
{
uint8_t v___x_59_; 
v___x_59_ = 1;
return v___x_59_;
}
else
{
uint8_t v___x_60_; 
v___x_60_ = 0;
return v___x_60_;
}
}
else
{
if (lean_obj_tag(v_x_58_) == 0)
{
uint8_t v___x_61_; 
v___x_61_ = 0;
return v___x_61_;
}
else
{
lean_object* v_head_62_; lean_object* v_tail_63_; lean_object* v_head_64_; lean_object* v_tail_65_; uint8_t v___x_66_; 
v_head_62_ = lean_ctor_get(v_x_57_, 0);
v_tail_63_ = lean_ctor_get(v_x_57_, 1);
v_head_64_ = lean_ctor_get(v_x_58_, 0);
v_tail_65_ = lean_ctor_get(v_x_58_, 1);
v___x_66_ = lean_nat_dec_eq(v_head_62_, v_head_64_);
if (v___x_66_ == 0)
{
return v___x_66_;
}
else
{
v_x_57_ = v_tail_63_;
v_x_58_ = v_tail_65_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_beq___at___00HardPetal_cyclicEqB_spec__0___boxed(lean_object* v_x_68_, lean_object* v_x_69_){
_start:
{
uint8_t v_res_70_; lean_object* v_r_71_; 
v_res_70_ = lp_HardPetal_List_beq___at___00HardPetal_cyclicEqB_spec__0(v_x_68_, v_x_69_);
lean_dec(v_x_69_);
lean_dec(v_x_68_);
v_r_71_ = lean_box(v_res_70_);
return v_r_71_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_List_any___at___00HardPetal_cyclicEqB_spec__1(lean_object* v_p_72_, lean_object* v_q_73_, lean_object* v_x_74_){
_start:
{
if (lean_obj_tag(v_x_74_) == 0)
{
uint8_t v___x_75_; 
lean_dec(v_p_72_);
v___x_75_ = 0;
return v___x_75_;
}
else
{
lean_object* v_head_76_; lean_object* v_tail_77_; lean_object* v___x_78_; uint8_t v___x_79_; 
v_head_76_ = lean_ctor_get(v_x_74_, 0);
v_tail_77_ = lean_ctor_get(v_x_74_, 1);
lean_inc(v_p_72_);
v___x_78_ = lp_HardPetal_HardPetal_rotPos(v_head_76_, v_p_72_);
v___x_79_ = lp_HardPetal_List_beq___at___00HardPetal_cyclicEqB_spec__0(v___x_78_, v_q_73_);
lean_dec(v___x_78_);
if (v___x_79_ == 0)
{
v_x_74_ = v_tail_77_;
goto _start;
}
else
{
lean_dec(v_p_72_);
return v___x_79_;
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_any___at___00HardPetal_cyclicEqB_spec__1___boxed(lean_object* v_p_81_, lean_object* v_q_82_, lean_object* v_x_83_){
_start:
{
uint8_t v_res_84_; lean_object* v_r_85_; 
v_res_84_ = lp_HardPetal_List_any___at___00HardPetal_cyclicEqB_spec__1(v_p_81_, v_q_82_, v_x_83_);
lean_dec(v_x_83_);
lean_dec(v_q_82_);
v_r_85_ = lean_box(v_res_84_);
return v_r_85_;
}
}
LEAN_EXPORT uint8_t lp_HardPetal_HardPetal_cyclicEqB(lean_object* v_p_86_, lean_object* v_q_87_){
_start:
{
lean_object* v___x_88_; lean_object* v___x_89_; uint8_t v___x_90_; 
v___x_88_ = l_List_lengthTR___redArg(v_p_86_);
v___x_89_ = l_List_lengthTR___redArg(v_q_87_);
v___x_90_ = lean_nat_dec_eq(v___x_88_, v___x_89_);
lean_dec(v___x_89_);
if (v___x_90_ == 0)
{
lean_dec(v___x_88_);
lean_dec(v_p_86_);
return v___x_90_;
}
else
{
lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; uint8_t v___x_94_; 
v___x_91_ = lean_unsigned_to_nat(1u);
v___x_92_ = lean_nat_add(v___x_88_, v___x_91_);
lean_dec(v___x_88_);
v___x_93_ = l_List_range(v___x_92_);
v___x_94_ = lp_HardPetal_List_any___at___00HardPetal_cyclicEqB_spec__1(v_p_86_, v_q_87_, v___x_93_);
lean_dec(v___x_93_);
return v___x_94_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_cyclicEqB___boxed(lean_object* v_p_95_, lean_object* v_q_96_){
_start:
{
uint8_t v_res_97_; lean_object* v_r_98_; 
v_res_97_ = lp_HardPetal_HardPetal_cyclicEqB(v_p_95_, v_q_96_);
lean_dec(v_q_96_);
v_r_98_ = lean_box(v_res_97_);
return v_r_98_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_rotHeight_spec__0(lean_object* v_p_99_, lean_object* v_a_100_, lean_object* v_a_101_){
_start:
{
if (lean_obj_tag(v_a_100_) == 0)
{
lean_object* v___x_102_; 
v___x_102_ = l_List_reverse___redArg(v_a_101_);
return v___x_102_;
}
else
{
lean_object* v_head_103_; lean_object* v_tail_104_; lean_object* v___x_106_; uint8_t v_isShared_107_; uint8_t v_isSharedCheck_116_; 
v_head_103_ = lean_ctor_get(v_a_100_, 0);
v_tail_104_ = lean_ctor_get(v_a_100_, 1);
v_isSharedCheck_116_ = !lean_is_exclusive(v_a_100_);
if (v_isSharedCheck_116_ == 0)
{
v___x_106_ = v_a_100_;
v_isShared_107_ = v_isSharedCheck_116_;
goto v_resetjp_105_;
}
else
{
lean_inc(v_tail_104_);
lean_inc(v_head_103_);
lean_dec(v_a_100_);
v___x_106_ = lean_box(0);
v_isShared_107_ = v_isSharedCheck_116_;
goto v_resetjp_105_;
}
v_resetjp_105_:
{
lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_113_; 
v___x_108_ = lean_unsigned_to_nat(1u);
v___x_109_ = lean_nat_add(v_head_103_, v___x_108_);
lean_dec(v_head_103_);
v___x_110_ = l_List_lengthTR___redArg(v_p_99_);
v___x_111_ = lean_nat_mod(v___x_109_, v___x_110_);
lean_dec(v___x_110_);
lean_dec(v___x_109_);
if (v_isShared_107_ == 0)
{
lean_ctor_set(v___x_106_, 1, v_a_101_);
lean_ctor_set(v___x_106_, 0, v___x_111_);
v___x_113_ = v___x_106_;
goto v_reusejp_112_;
}
else
{
lean_object* v_reuseFailAlloc_115_; 
v_reuseFailAlloc_115_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_115_, 0, v___x_111_);
lean_ctor_set(v_reuseFailAlloc_115_, 1, v_a_101_);
v___x_113_ = v_reuseFailAlloc_115_;
goto v_reusejp_112_;
}
v_reusejp_112_:
{
v_a_100_ = v_tail_104_;
v_a_101_ = v___x_113_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_rotHeight_spec__0___boxed(lean_object* v_p_117_, lean_object* v_a_118_, lean_object* v_a_119_){
_start:
{
lean_object* v_res_120_; 
v_res_120_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_rotHeight_spec__0(v_p_117_, v_a_118_, v_a_119_);
lean_dec(v_p_117_);
return v_res_120_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_rotHeight(lean_object* v_p_121_){
_start:
{
lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_122_ = lean_box(0);
lean_inc(v_p_121_);
v___x_123_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_rotHeight_spec__0(v_p_121_, v_p_121_, v___x_122_);
lean_dec(v_p_121_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_symWord_spec__0(lean_object* v_p_124_, lean_object* v_a_125_, lean_object* v_a_126_){
_start:
{
if (lean_obj_tag(v_a_125_) == 0)
{
lean_object* v___x_127_; 
v___x_127_ = l_List_reverse___redArg(v_a_126_);
return v___x_127_;
}
else
{
lean_object* v_head_128_; lean_object* v_tail_129_; lean_object* v___x_131_; uint8_t v_isShared_132_; uint8_t v_isSharedCheck_141_; 
v_head_128_ = lean_ctor_get(v_a_125_, 0);
v_tail_129_ = lean_ctor_get(v_a_125_, 1);
v_isSharedCheck_141_ = !lean_is_exclusive(v_a_125_);
if (v_isSharedCheck_141_ == 0)
{
v___x_131_ = v_a_125_;
v_isShared_132_ = v_isSharedCheck_141_;
goto v_resetjp_130_;
}
else
{
lean_inc(v_tail_129_);
lean_inc(v_head_128_);
lean_dec(v_a_125_);
v___x_131_ = lean_box(0);
v_isShared_132_ = v_isSharedCheck_141_;
goto v_resetjp_130_;
}
v_resetjp_130_:
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_138_; 
v___x_133_ = l_List_lengthTR___redArg(v_p_124_);
v___x_134_ = lean_unsigned_to_nat(1u);
v___x_135_ = lean_nat_sub(v___x_133_, v___x_134_);
lean_dec(v___x_133_);
v___x_136_ = lean_nat_sub(v___x_135_, v_head_128_);
lean_dec(v_head_128_);
lean_dec(v___x_135_);
if (v_isShared_132_ == 0)
{
lean_ctor_set(v___x_131_, 1, v_a_126_);
lean_ctor_set(v___x_131_, 0, v___x_136_);
v___x_138_ = v___x_131_;
goto v_reusejp_137_;
}
else
{
lean_object* v_reuseFailAlloc_140_; 
v_reuseFailAlloc_140_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_140_, 0, v___x_136_);
lean_ctor_set(v_reuseFailAlloc_140_, 1, v_a_126_);
v___x_138_ = v_reuseFailAlloc_140_;
goto v_reusejp_137_;
}
v_reusejp_137_:
{
v_a_125_ = v_tail_129_;
v_a_126_ = v___x_138_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_symWord_spec__0___boxed(lean_object* v_p_142_, lean_object* v_a_143_, lean_object* v_a_144_){
_start:
{
lean_object* v_res_145_; 
v_res_145_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_symWord_spec__0(v_p_142_, v_a_143_, v_a_144_);
lean_dec(v_p_142_);
return v_res_145_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_symWord(lean_object* v_p_146_){
_start:
{
lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; 
lean_inc(v_p_146_);
v___x_147_ = l_List_reverse___redArg(v_p_146_);
v___x_148_ = lean_box(0);
v___x_149_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_symWord_spec__0(v_p_146_, v___x_147_, v___x_148_);
lean_dec(v_p_146_);
return v___x_149_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_adjPairs(lean_object* v_p_150_){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; 
v___x_151_ = lean_unsigned_to_nat(1u);
lean_inc(v_p_150_);
v___x_152_ = lp_HardPetal_HardPetal_rotPos(v___x_151_, v_p_150_);
v___x_153_ = l_List_zipWith___at___00List_zip_spec__0___redArg(v_p_150_, v___x_152_);
return v___x_153_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_HardPetal_HardPetal_Basic(uint8_t builtin) {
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
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
