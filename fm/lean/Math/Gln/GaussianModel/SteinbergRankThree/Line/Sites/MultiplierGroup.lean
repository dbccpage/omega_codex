import Gln.GaussianModel.SteinbergRankThree.Line.Sites.Discs

noncomputable section
namespace SteinbergRankThree.Line.Embedding
open GaussianFoundations.Ideles Filter Topology WithZero
variable {K : Type} [Field K] [NumberField K] {v : Place K} {E : Type} [NormedField E]

def Circle (_ : Embedding v E) : Type := (((v.valuation K).toMonoidHom.comp (Units.coeHom K)).ker : Subgroup Kˣ)
deriving CommGroup

variable {F : Embedding v E}

instance : TopologicalSpace F.Circle := ⊥
instance : DiscreteTopology F.Circle := ⟨rfl⟩
instance : DecidableEq F.Circle := Classical.decEq _

def Circle.rat : F.Circle →* Kˣ := Subgroup.subtype _
def Circle.idele : F.Circle →* (Away v)ˣ := (principal v).comp Circle.rat

theorem Circle.ext {f g : F.Circle} (h : f.rat.1 = g.rat.1) : f = g := Subtype.ext (Units.ext h)

instance : Countable F.Circle := have := countable K; Function.Injective.countable fun _ _ => Circle.ext
instance : DistribMulAction F.Circle (Away v) := .compHom _ Circle.idele
instance : SMul F.Circle (Away v) := (inferInstance : DistribMulAction F.Circle (Away v)).toSMul
instance : DistribMulAction F.Circle K := .compHom _ Circle.rat
instance : SMul F.Circle K := (inferInstance : DistribMulAction F.Circle K).toSMul
instance : ContinuousSMul F.Circle (Away v) := ⟨((continuous_of_discreteTopology (f := Circle.idele)).comp continuous_fst).smul continuous_snd⟩

namespace Circle
variable (f : F.Circle) {r : ℤ} {a : K}

theorem smul_def (u : Away v) : f • u = f.idele • u := rfl
theorem smul_site (a : K) : f • a = f.rat.1 * a := rfl
theorem smul_eq_mul (u : Away v) : f • u = addr v f.rat * u := rfl
theorem addr_smul (a) : addr v (f • a) = f • addr v a := addr_mulVec _ _
theorem idele_smul_comm (t : (Away v)ˣ) (u : Away v) : t • f • u = f • t • u := mul_left_comm t.1 f.idele.1 u
@[simp] theorem valuation_rat : v.valuation K f.rat = 1 := f.2

variable (F) in
theorem exists_rat {γ : Kˣ} (h : v.valuation K γ = 1) : ∃ f : F.Circle, f.rat = γ := ⟨⟨γ, h⟩, rfl⟩

instance : FaithfulSMul F.Circle (Away v) := ⟨fun h => ext (addr_injective (v := v) (by simpa only [smul_eq_mul, mul_one] using h 1))⟩

def mult : F.Circle →* E := F.pos.toMonoidHom.comp ((Units.coeHom K).comp rat)

theorem mult_apply : f.mult = F.pos f.rat := rfl
theorem pos_smul (a) : F.pos (f • a) = f.mult * F.pos a := map_mul F.pos f.rat.1 a
@[simp] theorem norm_mult : ‖f.mult‖ = 1 := (F.norm_eq (r := 0) f.valuation_rat).trans (zpow_zero _)
theorem mult_injective : Function.Injective (mult (F := F)) := fun _ _ h => ext (F.pos_injective h)
@[simp] theorem smul_mem_disc : f • a ∈ disc v r ↔ a ∈ disc v r := by simp [mem_disc, smul_site]

variable {f} in
theorem exists_crossing (h : f ≠ 1) : ∃ (γ : Kˣ) (e : ℕ), ‖1 - f.mult‖ = F.base ^ (-e : ℤ) ∧ (∀ a, γ.1 * a - f • (γ.1 * a) = a) ∧
    (∀ a, γ.1 * (a - f • a) = a) ∧ (∀ u : Away v, principal v γ • (u - f • u) = u) ∧ ∀ r a, γ.1 * a ∈ disc v (r + e) ↔ a ∈ disc v r := by
  have z : 1 - f.rat.1 ≠ 0 := sub_ne_zero.2 fun e => h (ext e.symm)
  obtain ⟨j, n⟩ := exists_valuation v z
  obtain ⟨e, rfl⟩ := Int.exists_eq_neg_ofNat ((mem_disc_of_valuation n).1 (sub_mem (by simp [mem_disc]) f.valuation_rat.le))
  refine ⟨(Units.mk0 _ z)⁻¹, e, by simpa [mult_apply] using F.norm_eq n, fun a => ?_, fun a => ?_, fun u => ?_, fun r a => mul_mem_disc (by simp [n])⟩
  · rw [smul_site, ← one_sub_mul]; exact mul_inv_cancel_left₀ z a
  · rw [smul_site, ← one_sub_mul]; exact inv_mul_cancel_left₀ z a
  · rw [map_inv, inv_smul_eq_iff]; simp [smul_eq_mul, Units.smul_def, sub_mul]

variable (F) in
theorem exists_infinite_order : ∃ f : F.Circle, ¬IsOfFinOrder f := by
  obtain ⟨f, e⟩ := exists_rat F (γ := .mk0 (1 + pnorm v) (mod_cast by omega)) <| (v.valuation K).map_one_add_of_lt <| by
    simpa using (v.valuation_lt_one_iff_mem (K := K) _).2 v.asIdeal.absNorm_mem
  refine ⟨f, fun h => ?_⟩
  obtain ⟨n, p, k⟩ := (rat.isOfFinOrder h).exists_pow_eq_one
  have k : (1 + pnorm v : K) ^ n = 1 := by simpa [e] using congr($k.1)
  exact (Nat.one_lt_pow p.ne' (Nat.lt_add_left 1 (one_lt_pnorm v))).ne' (mod_cast k)

end Circle
end SteinbergRankThree.Line.Embedding
