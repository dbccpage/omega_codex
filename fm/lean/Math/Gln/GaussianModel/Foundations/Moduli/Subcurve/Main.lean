import Gln.GaussianModel.Foundations.Moduli.Subcurve.Smooth
import Gln.GaussianModel.Foundations.Moduli.Subcurve.Periods
import Gln.GaussianModel.Foundations.Moduli.Subcurve.Tangent
import Gln.GaussianModel.Foundations.Moduli.Subcurve.Finiteness.Main

noncomputable section
namespace GaussianFoundations.Moduli
open Subcurve GaussianFoundations.Flow
variable {L : Lin} [World L] [Sheaves L] [Places L] {c : SmoothCurve L}

def Subcurve.Seed.smoothCurve (b : Seed c.toCurve) : SmoothCurve L := ⟨b.curve, c.swaps, b.smooth c.smooth⟩

theorem Subcurve.Seed.under (b : Seed c.toCurve) : Under b.smoothCurve c b.ratio := ⟨b.ratio_pos, b.alg_le, rfl, fun _ _ => rfl, b.K_le, b.K_sup⟩

theorem Subcurve.injective_tr {B : L.Sub Unit} {ξ} (a : c.Alg B) (b : Bdl B) (moves : c.flow ξ B ≠ B) : Function.Injective fun z => c.tr z B := by
  intro z z' e
  replace e := congrArg ht e
  simp only [(c.bundle_translate_and_height a b _).2] at e
  exact line.ext (Real.exp_injective (mul_right_cancel₀ (fun h => moves (c.tr_const (c.const_of_neutral a ⟨b, h⟩))) e))

instance subcurves [Tripod.Quotients] [Transitive] [Converges] : HasSubcurves := by
  refine ⟨fun {L} _ _ _ c F B ξ f m bdl moves => ?_⟩
  obtain ⟨g, off⟩ := exists_on_compl c.σ.countable B
  replace moves : c.flow ξ (perm g B) ≠ perm g B := by simpa using moves
  replace m := F.perm_mem g m
  replace bdl := Invariant.bdl_perm g bdl
  obtain ⟨b, e⟩ : ∃ b : Seed c.toCurve, perm g B = b.B := ⟨⟨_, f.le m, bdl, off, injective_tr (f.le m) bdl moves⟩, rfl⟩
  rw [e] at m moves
  have flowing : c.Flowing b.smoothCurve.field := ⟨b.smoothCurve.consts_le, b.alg_le, fun ξ X x => b.tr_eq _ x ▸ b.curve.alg_tr _ x,
    _, inferInstance, b.B, ξ, c.tr_one b.B ▸ b.curve.alg_code 1, moves⟩
  exact ⟨b.smoothCurve, b.curve.alg_le F.closed f.consts_le fun g z => F.perm_mem g (f.flow (line.pos z) m),
    ⟨rfl, b.alg_le, fun _ _ => b.tr_eq _, Finiteness.out c flowing⟩, ⟨_, inv_pos.2 b.ratio_pos, b.under.sameTangent⟩,
    fun p ⟨prime, v, n, len⟩ => (b.hasLength len).elim fun k len => ⟨prime, v, n * k, by rwa [pow_mul, Real.log_pow]⟩⟩

end GaussianFoundations.Moduli
