import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.Defs
import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.SubgroupSums
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Counting
import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.BoundedGenerators

noncomputable section
namespace Automorphic.Abelian
open NumberField Finset Filter Topology ComplexConjugate GaussianFoundations.HeckeCharacters₂ GaussianFoundations.Statement.Hecke Conductor Classical
open FractionalIdeal (spanSingleton)
open Complex (I)
open Real (log exp)
open scoped nonZeroDivisors Real
variable {F : Type} [Field F] [NumberField F] {𝔪 𝔮 𝔞 𝔟 𝔡 : Ideal (𝓞 F)} {γ δ : F}

abbrev Logs (F : Type) [Field F] := (InfinitePlace F → ℂ) × ℝ

variable {z w : Logs F}

def IsLog (γ : F) (z : Logs F) : Prop := z.2 = 0 ∧ ∀ v : InfinitePlace F, v.embedding γ = (z.1 v).exp

theorem IsLog.ne_zero (h : IsLog γ z) : γ ≠ 0 := (map_ne_zero _).1 ((h.2 (Classical.arbitrary _)).trans_ne (by simp))

omit [NumberField F] in
theorem IsLog.div (h : IsLog γ z) (k : IsLog δ w) : IsLog (γ / δ) (z - w) := by simp [IsLog, h.1, h.2, k.1, k.2, Complex.exp_sub]

theorem IsLog.eq_zero (h : IsLog 1 z) (l : ‖z‖ < 2) : z = 0 := Prod.ext (funext fun v => by
  have := abs_lt.1 (((Complex.abs_im_le_norm _).trans ((norm_le_pi_norm z.1 v).trans (norm_fst_le z))).trans_lt (l.trans_le Real.two_le_pi))
  simpa [← h.2] using (Complex.log_exp this.1 this.2.le).symm) h.1

variable (F) in
def unitLogs : Submodule ℤ (Logs F) := (AddSubgroup.ofSub {z | ∃ u : (𝓞 F)ˣ, IsLog (u : F) z} ⟨0, 1, by simp [IsLog]⟩
  fun _ ⟨u, h⟩ _ ⟨v, k⟩ => ⟨u * v⁻¹, by simpa [← sub_eq_add_neg, ← div_eq_mul_inv (G := F)] using h.div k⟩).toIntSubmodule

instance : DiscreteTopology (unitLogs F) := discreteTopology_of_isOpen_singleton_zero <| Metric.isOpen_singleton_iff.2
  ⟨1 / 2, by simp, fun ⟨z, u, h⟩ l => Subtype.ext <| by
    replace l : ‖z‖ < 1 / 2 := by simpa using l
    have := Family.eq_zero_of_dvd (m := 1) (μ := u.1 - 1) (by simp) fun v => by
      have := (norm_le_pi_norm z.1 v).trans (norm_fst_le z)
      simpa [← v.norm_embedding_eq, ← h.2] using (Complex.norm_exp_sub_one_le (x := z.1 v) (by linarith)).trans_lt (c := 1) (by linarith)
    exact IsLog.eq_zero (by simpa [sub_eq_zero.1 this] using h) (l.trans (by norm_num))⟩

def Congruent (𝔪 : Ideal (𝓞 F)) (γ : F) : Prop := ∃ a b : 𝓞 F, a - 1 ∈ 𝔪 ∧ b - 1 ∈ 𝔪 ∧ a = γ * b

def Generates (𝔪 : Ideal (𝓞 F)) (g : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (z : Logs F) : Prop := ∃ γ, IsLog γ z ∧ spanSingleton _ γ = g.1 ∧ Congruent 𝔪 γ

theorem IsLog.generates (h : IsLog 1 z) : Generates 𝔪 1 z := ⟨1, h, by simp, 1, 1, by simp⟩

theorem related (𝔪 : Ideal (𝓞 F)) : Related (unitLogs F : Set (Logs F)) (Generates 𝔪) where
  one := IsLog.generates (by simp [IsLog])
  div := fun ⟨γ, l, g, a, b, m, n, e⟩ ⟨δ, l', g', a', b', m', n', e'⟩ => ⟨_, l.div l',
    by rw [Units.val_div_eq_div_val, ← g, ← g', FractionalIdeal.spanSingleton_div_spanSingleton], _, _, mul_sub_one m n', mul_sub_one n m', by
      have := l'.ne_zero; push_cast [e, e']; field_simp⟩
  mem := fun ⟨γ, l, g, _⟩ => (FractionalIdeal.spanSingleton_eq_spanSingleton.1 (FractionalIdeal.spanSingleton_one.trans g.symm)).imp
    fun u e => by simpa [← e, Units.smul_def, Algebra.smul_def] using l

def unitOf (𝔞 : Ideal (𝓞 F)) : (FractionalIdeal (𝓞 F)⁰ F)ˣ := if h : 𝔞 = ⊥ then 1 else .mk0 𝔞 (by simpa)

theorem coe_unitOf (h : 𝔞 ≠ ⊥) : (unitOf 𝔞).1 = 𝔞 := by simp [unitOf, h]

theorem exists_character (h : 𝔪 ≠ ⊥) (k : _ →* Circle) (ξ : Logs F →L[ℝ] ℝ) (e : ∀ g z, Generates 𝔪 g z → k g = ec (ξ z)) :
    ∃ ψ : Hecke F, ψ.𝔪 = 𝔪 ∧ Within ψ (‖ξ‖ * 8) ∧ ∀ 𝔞 ≠ ⊥, IsCoprime 𝔞 𝔪 → ψ.χ 𝔞 = k (unitOf 𝔞) := by
  choose n int using fun v => additiveCharacter_eq_one.1 ((e 1 (Pi.single v (2 * π * I), 0) (IsLog.generates ⟨rfl, fun w => by
    by_cases h : w = v <;> simp [h]⟩)).symm.trans (by simp))
  have le (v) (y : ℂ) (l : ‖y‖ = 2 * |π|) : |ξ (Pi.single v y, 0)| ≤ ‖ξ‖ * 8 :=
    ξ.le_opNorm_of_le (by simp [Pi.norm_single, l, abs_of_pos Real.pi_pos]; linarith [Real.pi_le_four])
  have mul {𝔞 𝔟 : Ideal (𝓞 F)} (a : 𝔞 ≠ ⊥) (b : 𝔟 ≠ ⊥) : unitOf (𝔞 * 𝔟) = unitOf 𝔞 * unitOf 𝔟 := by simp [unitOf, a, b]
  refine ⟨⟨⟨⟨fun 𝔞 => if 𝔞 ≠ ⊥ ∧ IsCoprime 𝔞 𝔪 then k (unitOf 𝔞) else 0, by simp⟩, by simp [unitOf, (coprime_top 𝔪).symm], fun 𝔞 𝔟 => ?_⟩, 𝔪, h,
    by simp +contextual, by simp +contextual, fun v => ξ (Pi.single v (2 * π), 0), n, fun a z m => ?_⟩, rfl,
    fun v => ⟨le _ _ (by simp), int v ▸ le _ _ (by simp)⟩, by simp +contextual⟩
  · simp only [ne_eq, Ideal.mul_eq_bot, IsCoprime.mul_left_iff]; split_ifs <;> simp_all
  have l (v : InfinitePlace F) : v.embedding a = (v.embedding a).log.exp := (Complex.exp_log (by simpa)).symm
  refine (ite_eq_left ⟨by simpa, coprime_of_sub m⟩).trans ((e _ (fun v => (v.embedding a).log, 0)
    ⟨a, ⟨rfl, l⟩, by simp [unitOf, z], a, 1, by simpa⟩).trans (.trans ?_ arch_eq))
  rw [arch_apply, prod_congr rfl fun v _ => by rw [l v, unitaryChar_exp, Circle.coe_exp], ← Complex.exp_sum, ← sum_mul, ← Complex.ofReal_sum, ec]
  simp only [← int, mul_comm (ξ _)]
  simp only [← smul_eq_mul _ (ξ _), ← map_smul, ← map_add, ← map_sum]
  congr; ext v <;> simp [Prod.fst_sum, Prod.snd_sum, sum_add_distrib, Pi.single_apply, Complex.ext_iff, mul_comm]

def Ratio (𝔮 𝔞 𝔟 : Ideal (𝓞 F)) (z : Logs F) : Prop :=
  ∃ γ, IsLog γ z ∧ spanSingleton (𝓞 F)⁰ γ * 𝔞 = 𝔟 ∧ spanSingleton (𝓞 F)⁰ (γ - 1) * 𝔞 ≤ 𝔮

theorem scale_le : spanSingleton (𝓞 F)⁰ γ * 𝔞 ≤ 𝔮 ↔ ∀ b ∈ 𝔞, ∃ a ∈ 𝔮, a = γ * b := by
  simp [FractionalIdeal.spanSingleton_mul_le_iff, FractionalIdeal.mem_coeIdeal]

theorem ratio_iff (a : 𝔞 ≠ ⊥) (b : 𝔟 ≠ ⊥) (c : IsCoprime 𝔞 𝔪) : Ratio 𝔪 𝔞 𝔟 z ↔ Generates 𝔪 (unitOf 𝔟 / unitOf 𝔞) z := by
  simp only [Generates, Units.val_div_eq_div_val, coe_unitOf a, coe_unitOf b, eq_div_iff ((FractionalIdeal.coeIdeal_ne_zero (K := F)).2 a)]
  refine exists_congr fun γ => and_congr .rfl (and_congr_right fun k => scale_le.trans ⟨fun h => ?_, fun ⟨a, b, m, n, e⟩ x i => ?_⟩)
  · obtain ⟨x, i, y, j, e⟩ := Ideal.isCoprime_iff_exists.1 c
    obtain ⟨u, m, k⟩ := h x i
    have : x - 1 ∈ 𝔪 := by simpa [← e]
    exact ⟨u + x, x, add_sub_assoc u x 1 ▸ add_mem m this, this, by push_cast [k]; ring⟩
  obtain ⟨y, -, k⟩ := scale_le.1 k.le x i
  refine ⟨(a - 1) * x - (b - 1) * y, sub_mem (𝔪.mul_mem_right _ m) (𝔪.mul_mem_right _ n), by push_cast [k, e]; ring⟩

theorem ratio_mul (h : 𝔡 ≠ ⊥) : Ratio (𝔡 * 𝔪) (𝔡 * 𝔞) (𝔡 * 𝔟) z ↔ Ratio 𝔪 𝔞 𝔟 z := by
  have := (FractionalIdeal.zero_le _).lt_of_ne' ((FractionalIdeal.coeIdeal_ne_zero (K := F)).2 h)
  simp [Ratio, mul_left_comm (spanSingleton ..), h, this]

theorem Ratio.sup_eq : Ratio 𝔮 𝔞 𝔟 z → 𝔟 ⊔ 𝔮 = 𝔞 ⊔ 𝔮 := by
  rintro ⟨γ, -, e, l⟩
  have k (x) (i : x ∈ 𝔞) (y : 𝓞 F) (e : y = γ * x) : y - x ∈ 𝔮 := by
    obtain ⟨u, m, k⟩ := scale_le.1 l x i
    convert m; ext; push_cast [e, k]; ring
  refine le_antisymm (sup_le (fun y j => ?_) le_sup_right) (sup_le (fun x i => ?_) le_sup_right)
  · obtain ⟨_, ⟨x, i, rfl⟩, e⟩ := FractionalIdeal.mem_singleton_mul.1 (e.ge (FractionalIdeal.mem_coeIdeal_of_mem _ j))
    simpa using Submodule.add_mem_sup i (k x i y e)
  obtain ⟨y, j, e⟩ := scale_le.1 e.le x i
  simpa using Submodule.sub_mem_sup j (k x i y e)

end Automorphic.Abelian
