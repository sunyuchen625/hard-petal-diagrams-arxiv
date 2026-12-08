// Lean compiler output
// Module: HardPetal
// Imports: public import Init public meta import Init public import HardPetal.Basic public import HardPetal.Moves public import HardPetal.Obstruction public import HardPetal.LinearFamily public import HardPetal.GammaData public import HardPetal.GammaSuperRigid public import HardPetal.UnknotSpectrum public import HardPetal.Main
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
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_HardPetal_HardPetal_Basic(uint8_t builtin);
lean_object* initialize_HardPetal_HardPetal_Moves(uint8_t builtin);
lean_object* initialize_HardPetal_HardPetal_Obstruction(uint8_t builtin);
lean_object* initialize_HardPetal_HardPetal_LinearFamily(uint8_t builtin);
lean_object* initialize_HardPetal_HardPetal_GammaData(uint8_t builtin);
lean_object* initialize_HardPetal_HardPetal_GammaSuperRigid(uint8_t builtin);
lean_object* initialize_HardPetal_HardPetal_UnknotSpectrum(uint8_t builtin);
lean_object* initialize_HardPetal_HardPetal_Main(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_HardPetal_HardPetal(uint8_t builtin) {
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
res = initialize_HardPetal_HardPetal_LinearFamily(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_HardPetal_HardPetal_GammaData(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_HardPetal_HardPetal_GammaSuperRigid(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_HardPetal_HardPetal_UnknotSpectrum(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_HardPetal_HardPetal_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
