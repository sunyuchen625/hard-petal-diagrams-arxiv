// Lean compiler output
// Module: HardPetal.GammaSuperRigid
// Imports: public import Init public meta import Init public import HardPetal.Basic public import HardPetal.Moves public import HardPetal.Obstruction public import HardPetal.GammaData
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
lean_object* lp_HardPetal_HardPetal_tPlusAt(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lp_HardPetal_List_mapTR_loop___at___00HardPetal_checkAll18X_spec__0(lean_object*, lean_object*, lean_object*);
lean_object* lp_HardPetal_HardPetal_symWord(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_List_drop___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_gen18(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_gen18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object lp_HardPetal_HardPetal_insertPair___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* lp_HardPetal_HardPetal_insertPair___closed__0 = (const lean_object*)&lp_HardPetal_HardPetal_insertPair___closed__0_value;
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_insertPair(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_GammaSuperRigid_0__HardPetal_hasXAnyRot11Ultra_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_GammaSuperRigid_0__HardPetal_hasXAnyRot11Ultra_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_gen18(lean_object* v_um_1_, lean_object* v_j_2_, uint8_t v_rev_3_, lean_object* v_r_4_, uint8_t v_flip_5_){
_start:
{
lean_object* v_fst_6_; lean_object* v_snd_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v_y_10_; 
v_fst_6_ = lean_ctor_get(v_um_1_, 0);
lean_inc(v_fst_6_);
v_snd_7_ = lean_ctor_get(v_um_1_, 1);
lean_inc(v_snd_7_);
lean_dec_ref(v_um_1_);
v___x_8_ = lp_HardPetal_HardPetal_tPlusAt(v_fst_6_, v_j_2_, v_snd_7_, v_rev_3_);
v___x_9_ = lean_box(0);
v_y_10_ = lp_HardPetal_List_mapTR_loop___at___00HardPetal_checkAll18X_spec__0(v_r_4_, v___x_8_, v___x_9_);
if (v_flip_5_ == 0)
{
return v_y_10_;
}
else
{
lean_object* v___x_11_; 
v___x_11_ = lp_HardPetal_HardPetal_symWord(v_y_10_);
return v___x_11_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_gen18___boxed(lean_object* v_um_12_, lean_object* v_j_13_, lean_object* v_rev_14_, lean_object* v_r_15_, lean_object* v_flip_16_){
_start:
{
uint8_t v_rev_boxed_17_; uint8_t v_flip_boxed_18_; lean_object* v_res_19_; 
v_rev_boxed_17_ = lean_unbox(v_rev_14_);
v_flip_boxed_18_ = lean_unbox(v_flip_16_);
v_res_19_ = lp_HardPetal_HardPetal_gen18(v_um_12_, v_j_13_, v_rev_boxed_17_, v_r_15_, v_flip_boxed_18_);
lean_dec(v_r_15_);
return v_res_19_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal_HardPetal_insertPair(lean_object* v_j_22_, lean_object* v_pair_23_, lean_object* v_L_24_){
_start:
{
lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_25_ = ((lean_object*)(lp_HardPetal_HardPetal_insertPair___closed__0));
lean_inc(v_j_22_);
lean_inc(v_L_24_);
v___x_26_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v_L_24_, v_L_24_, v_j_22_, v___x_25_);
v___x_27_ = l_List_appendTR___redArg(v___x_26_, v_pair_23_);
v___x_28_ = l_List_drop___redArg(v_j_22_, v_L_24_);
lean_dec(v_L_24_);
v___x_29_ = l_List_appendTR___redArg(v___x_27_, v___x_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_GammaSuperRigid_0__HardPetal_hasXAnyRot11Ultra_match__1_splitter___redArg(lean_object* v_x_30_, lean_object* v_h__1_31_, lean_object* v_h__2_32_){
_start:
{
if (lean_obj_tag(v_x_30_) == 1)
{
lean_object* v_tail_33_; 
v_tail_33_ = lean_ctor_get(v_x_30_, 1);
if (lean_obj_tag(v_tail_33_) == 1)
{
lean_object* v_tail_34_; 
v_tail_34_ = lean_ctor_get(v_tail_33_, 1);
if (lean_obj_tag(v_tail_34_) == 1)
{
lean_object* v_tail_35_; 
v_tail_35_ = lean_ctor_get(v_tail_34_, 1);
if (lean_obj_tag(v_tail_35_) == 1)
{
lean_object* v_tail_36_; 
v_tail_36_ = lean_ctor_get(v_tail_35_, 1);
if (lean_obj_tag(v_tail_36_) == 1)
{
lean_object* v_tail_37_; 
v_tail_37_ = lean_ctor_get(v_tail_36_, 1);
if (lean_obj_tag(v_tail_37_) == 1)
{
lean_object* v_tail_38_; 
v_tail_38_ = lean_ctor_get(v_tail_37_, 1);
if (lean_obj_tag(v_tail_38_) == 1)
{
lean_object* v_tail_39_; 
v_tail_39_ = lean_ctor_get(v_tail_38_, 1);
if (lean_obj_tag(v_tail_39_) == 1)
{
lean_object* v_tail_40_; 
v_tail_40_ = lean_ctor_get(v_tail_39_, 1);
if (lean_obj_tag(v_tail_40_) == 1)
{
lean_object* v_tail_41_; 
v_tail_41_ = lean_ctor_get(v_tail_40_, 1);
if (lean_obj_tag(v_tail_41_) == 1)
{
lean_object* v_tail_42_; 
v_tail_42_ = lean_ctor_get(v_tail_41_, 1);
if (lean_obj_tag(v_tail_42_) == 1)
{
lean_object* v_tail_43_; 
v_tail_43_ = lean_ctor_get(v_tail_42_, 1);
if (lean_obj_tag(v_tail_43_) == 0)
{
lean_object* v_head_44_; lean_object* v_head_45_; lean_object* v_head_46_; lean_object* v_head_47_; lean_object* v_head_48_; lean_object* v_head_49_; lean_object* v_head_50_; lean_object* v_head_51_; lean_object* v_head_52_; lean_object* v_head_53_; lean_object* v_head_54_; lean_object* v___x_55_; 
lean_inc_ref(v_tail_42_);
lean_inc_ref(v_tail_41_);
lean_inc_ref(v_tail_40_);
lean_inc_ref(v_tail_39_);
lean_inc_ref(v_tail_38_);
lean_inc_ref(v_tail_37_);
lean_inc_ref(v_tail_36_);
lean_inc_ref(v_tail_35_);
lean_inc_ref(v_tail_34_);
lean_inc_ref(v_tail_33_);
lean_dec(v_h__2_32_);
v_head_44_ = lean_ctor_get(v_x_30_, 0);
lean_inc(v_head_44_);
lean_dec_ref_known(v_x_30_, 2);
v_head_45_ = lean_ctor_get(v_tail_33_, 0);
lean_inc(v_head_45_);
lean_dec_ref_known(v_tail_33_, 2);
v_head_46_ = lean_ctor_get(v_tail_34_, 0);
lean_inc(v_head_46_);
lean_dec_ref_known(v_tail_34_, 2);
v_head_47_ = lean_ctor_get(v_tail_35_, 0);
lean_inc(v_head_47_);
lean_dec_ref_known(v_tail_35_, 2);
v_head_48_ = lean_ctor_get(v_tail_36_, 0);
lean_inc(v_head_48_);
lean_dec_ref_known(v_tail_36_, 2);
v_head_49_ = lean_ctor_get(v_tail_37_, 0);
lean_inc(v_head_49_);
lean_dec_ref_known(v_tail_37_, 2);
v_head_50_ = lean_ctor_get(v_tail_38_, 0);
lean_inc(v_head_50_);
lean_dec_ref_known(v_tail_38_, 2);
v_head_51_ = lean_ctor_get(v_tail_39_, 0);
lean_inc(v_head_51_);
lean_dec_ref_known(v_tail_39_, 2);
v_head_52_ = lean_ctor_get(v_tail_40_, 0);
lean_inc(v_head_52_);
lean_dec_ref_known(v_tail_40_, 2);
v_head_53_ = lean_ctor_get(v_tail_41_, 0);
lean_inc(v_head_53_);
lean_dec_ref_known(v_tail_41_, 2);
v_head_54_ = lean_ctor_get(v_tail_42_, 0);
lean_inc(v_head_54_);
lean_dec_ref_known(v_tail_42_, 2);
v___x_55_ = lean_apply_11(v_h__1_31_, v_head_44_, v_head_45_, v_head_46_, v_head_47_, v_head_48_, v_head_49_, v_head_50_, v_head_51_, v_head_52_, v_head_53_, v_head_54_);
return v___x_55_;
}
else
{
lean_object* v___x_56_; 
lean_dec(v_h__1_31_);
v___x_56_ = lean_apply_2(v_h__2_32_, v_x_30_, lean_box(0));
return v___x_56_;
}
}
else
{
lean_object* v___x_57_; 
lean_dec(v_h__1_31_);
v___x_57_ = lean_apply_2(v_h__2_32_, v_x_30_, lean_box(0));
return v___x_57_;
}
}
else
{
lean_object* v___x_58_; 
lean_dec(v_h__1_31_);
v___x_58_ = lean_apply_2(v_h__2_32_, v_x_30_, lean_box(0));
return v___x_58_;
}
}
else
{
lean_object* v___x_59_; 
lean_dec(v_h__1_31_);
v___x_59_ = lean_apply_2(v_h__2_32_, v_x_30_, lean_box(0));
return v___x_59_;
}
}
else
{
lean_object* v___x_60_; 
lean_dec(v_h__1_31_);
v___x_60_ = lean_apply_2(v_h__2_32_, v_x_30_, lean_box(0));
return v___x_60_;
}
}
else
{
lean_object* v___x_61_; 
lean_dec(v_h__1_31_);
v___x_61_ = lean_apply_2(v_h__2_32_, v_x_30_, lean_box(0));
return v___x_61_;
}
}
else
{
lean_object* v___x_62_; 
lean_dec(v_h__1_31_);
v___x_62_ = lean_apply_2(v_h__2_32_, v_x_30_, lean_box(0));
return v___x_62_;
}
}
else
{
lean_object* v___x_63_; 
lean_dec(v_h__1_31_);
v___x_63_ = lean_apply_2(v_h__2_32_, v_x_30_, lean_box(0));
return v___x_63_;
}
}
else
{
lean_object* v___x_64_; 
lean_dec(v_h__1_31_);
v___x_64_ = lean_apply_2(v_h__2_32_, v_x_30_, lean_box(0));
return v___x_64_;
}
}
else
{
lean_object* v___x_65_; 
lean_dec(v_h__1_31_);
v___x_65_ = lean_apply_2(v_h__2_32_, v_x_30_, lean_box(0));
return v___x_65_;
}
}
else
{
lean_object* v___x_66_; 
lean_dec(v_h__1_31_);
v___x_66_ = lean_apply_2(v_h__2_32_, v_x_30_, lean_box(0));
return v___x_66_;
}
}
else
{
lean_object* v___x_67_; 
lean_dec(v_h__1_31_);
v___x_67_ = lean_apply_2(v_h__2_32_, v_x_30_, lean_box(0));
return v___x_67_;
}
}
}
LEAN_EXPORT lean_object* lp_HardPetal___private_HardPetal_GammaSuperRigid_0__HardPetal_hasXAnyRot11Ultra_match__1_splitter(lean_object* v_motive_68_, lean_object* v_x_69_, lean_object* v_h__1_70_, lean_object* v_h__2_71_){
_start:
{
if (lean_obj_tag(v_x_69_) == 1)
{
lean_object* v_tail_72_; 
v_tail_72_ = lean_ctor_get(v_x_69_, 1);
if (lean_obj_tag(v_tail_72_) == 1)
{
lean_object* v_tail_73_; 
v_tail_73_ = lean_ctor_get(v_tail_72_, 1);
if (lean_obj_tag(v_tail_73_) == 1)
{
lean_object* v_tail_74_; 
v_tail_74_ = lean_ctor_get(v_tail_73_, 1);
if (lean_obj_tag(v_tail_74_) == 1)
{
lean_object* v_tail_75_; 
v_tail_75_ = lean_ctor_get(v_tail_74_, 1);
if (lean_obj_tag(v_tail_75_) == 1)
{
lean_object* v_tail_76_; 
v_tail_76_ = lean_ctor_get(v_tail_75_, 1);
if (lean_obj_tag(v_tail_76_) == 1)
{
lean_object* v_tail_77_; 
v_tail_77_ = lean_ctor_get(v_tail_76_, 1);
if (lean_obj_tag(v_tail_77_) == 1)
{
lean_object* v_tail_78_; 
v_tail_78_ = lean_ctor_get(v_tail_77_, 1);
if (lean_obj_tag(v_tail_78_) == 1)
{
lean_object* v_tail_79_; 
v_tail_79_ = lean_ctor_get(v_tail_78_, 1);
if (lean_obj_tag(v_tail_79_) == 1)
{
lean_object* v_tail_80_; 
v_tail_80_ = lean_ctor_get(v_tail_79_, 1);
if (lean_obj_tag(v_tail_80_) == 1)
{
lean_object* v_tail_81_; 
v_tail_81_ = lean_ctor_get(v_tail_80_, 1);
if (lean_obj_tag(v_tail_81_) == 1)
{
lean_object* v_tail_82_; 
v_tail_82_ = lean_ctor_get(v_tail_81_, 1);
if (lean_obj_tag(v_tail_82_) == 0)
{
lean_object* v_head_83_; lean_object* v_head_84_; lean_object* v_head_85_; lean_object* v_head_86_; lean_object* v_head_87_; lean_object* v_head_88_; lean_object* v_head_89_; lean_object* v_head_90_; lean_object* v_head_91_; lean_object* v_head_92_; lean_object* v_head_93_; lean_object* v___x_94_; 
lean_inc_ref(v_tail_81_);
lean_inc_ref(v_tail_80_);
lean_inc_ref(v_tail_79_);
lean_inc_ref(v_tail_78_);
lean_inc_ref(v_tail_77_);
lean_inc_ref(v_tail_76_);
lean_inc_ref(v_tail_75_);
lean_inc_ref(v_tail_74_);
lean_inc_ref(v_tail_73_);
lean_inc_ref(v_tail_72_);
lean_dec(v_h__2_71_);
v_head_83_ = lean_ctor_get(v_x_69_, 0);
lean_inc(v_head_83_);
lean_dec_ref_known(v_x_69_, 2);
v_head_84_ = lean_ctor_get(v_tail_72_, 0);
lean_inc(v_head_84_);
lean_dec_ref_known(v_tail_72_, 2);
v_head_85_ = lean_ctor_get(v_tail_73_, 0);
lean_inc(v_head_85_);
lean_dec_ref_known(v_tail_73_, 2);
v_head_86_ = lean_ctor_get(v_tail_74_, 0);
lean_inc(v_head_86_);
lean_dec_ref_known(v_tail_74_, 2);
v_head_87_ = lean_ctor_get(v_tail_75_, 0);
lean_inc(v_head_87_);
lean_dec_ref_known(v_tail_75_, 2);
v_head_88_ = lean_ctor_get(v_tail_76_, 0);
lean_inc(v_head_88_);
lean_dec_ref_known(v_tail_76_, 2);
v_head_89_ = lean_ctor_get(v_tail_77_, 0);
lean_inc(v_head_89_);
lean_dec_ref_known(v_tail_77_, 2);
v_head_90_ = lean_ctor_get(v_tail_78_, 0);
lean_inc(v_head_90_);
lean_dec_ref_known(v_tail_78_, 2);
v_head_91_ = lean_ctor_get(v_tail_79_, 0);
lean_inc(v_head_91_);
lean_dec_ref_known(v_tail_79_, 2);
v_head_92_ = lean_ctor_get(v_tail_80_, 0);
lean_inc(v_head_92_);
lean_dec_ref_known(v_tail_80_, 2);
v_head_93_ = lean_ctor_get(v_tail_81_, 0);
lean_inc(v_head_93_);
lean_dec_ref_known(v_tail_81_, 2);
v___x_94_ = lean_apply_11(v_h__1_70_, v_head_83_, v_head_84_, v_head_85_, v_head_86_, v_head_87_, v_head_88_, v_head_89_, v_head_90_, v_head_91_, v_head_92_, v_head_93_);
return v___x_94_;
}
else
{
lean_object* v___x_95_; 
lean_dec(v_h__1_70_);
v___x_95_ = lean_apply_2(v_h__2_71_, v_x_69_, lean_box(0));
return v___x_95_;
}
}
else
{
lean_object* v___x_96_; 
lean_dec(v_h__1_70_);
v___x_96_ = lean_apply_2(v_h__2_71_, v_x_69_, lean_box(0));
return v___x_96_;
}
}
else
{
lean_object* v___x_97_; 
lean_dec(v_h__1_70_);
v___x_97_ = lean_apply_2(v_h__2_71_, v_x_69_, lean_box(0));
return v___x_97_;
}
}
else
{
lean_object* v___x_98_; 
lean_dec(v_h__1_70_);
v___x_98_ = lean_apply_2(v_h__2_71_, v_x_69_, lean_box(0));
return v___x_98_;
}
}
else
{
lean_object* v___x_99_; 
lean_dec(v_h__1_70_);
v___x_99_ = lean_apply_2(v_h__2_71_, v_x_69_, lean_box(0));
return v___x_99_;
}
}
else
{
lean_object* v___x_100_; 
lean_dec(v_h__1_70_);
v___x_100_ = lean_apply_2(v_h__2_71_, v_x_69_, lean_box(0));
return v___x_100_;
}
}
else
{
lean_object* v___x_101_; 
lean_dec(v_h__1_70_);
v___x_101_ = lean_apply_2(v_h__2_71_, v_x_69_, lean_box(0));
return v___x_101_;
}
}
else
{
lean_object* v___x_102_; 
lean_dec(v_h__1_70_);
v___x_102_ = lean_apply_2(v_h__2_71_, v_x_69_, lean_box(0));
return v___x_102_;
}
}
else
{
lean_object* v___x_103_; 
lean_dec(v_h__1_70_);
v___x_103_ = lean_apply_2(v_h__2_71_, v_x_69_, lean_box(0));
return v___x_103_;
}
}
else
{
lean_object* v___x_104_; 
lean_dec(v_h__1_70_);
v___x_104_ = lean_apply_2(v_h__2_71_, v_x_69_, lean_box(0));
return v___x_104_;
}
}
else
{
lean_object* v___x_105_; 
lean_dec(v_h__1_70_);
v___x_105_ = lean_apply_2(v_h__2_71_, v_x_69_, lean_box(0));
return v___x_105_;
}
}
else
{
lean_object* v___x_106_; 
lean_dec(v_h__1_70_);
v___x_106_ = lean_apply_2(v_h__2_71_, v_x_69_, lean_box(0));
return v___x_106_;
}
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_HardPetal_HardPetal_Basic(uint8_t builtin);
lean_object* initialize_HardPetal_HardPetal_Moves(uint8_t builtin);
lean_object* initialize_HardPetal_HardPetal_Obstruction(uint8_t builtin);
lean_object* initialize_HardPetal_HardPetal_GammaData(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_HardPetal_HardPetal_GammaSuperRigid(uint8_t builtin) {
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
res = initialize_HardPetal_HardPetal_GammaData(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
