import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Defs
import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.SubgroupSums
import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.HeckeCharacters

noncomputable section
namespace Automorphic.Fourth.Resolve
open NumberField Finset ComplexConjugate GaussianFoundations.HeckeCharacters₂ GaussianFoundations.Statement.Hecke Classical
open Abelian (exists_lattice exists_frequency)
open Complex (I)
open scoped nonZeroDivisors Real
variable {F : Type} [Field F] [NumberField F] {𝔪 𝔞 𝔟 : Ideal (𝓞 F)} {γ δ : F} {ξ ζ z w : Point F} {ν : 𝓞 F}

theorem plane_add : plane ξ (z + w) = plane ξ z * plane ξ w := by
  simp only [plane, Pi.add_apply, mul_add, Complex.add_re, sum_add_distrib, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem plane_comm (ξ z : Point F) : plane ξ z = plane z ξ := by simp only [plane, mul_comm]

theorem add_plane : plane (ξ + ζ) z = plane ξ z * plane ζ z := by simp only [plane_comm _ z, plane_add]

@[simp] theorem norm_plane : ‖plane ξ z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem exists_plane (l : Point F →L[ℝ] ℝ) : ∃ ξ, ‖ξ‖ ≤ 16 * ‖l‖ ∧ ∀ z, ec (l z) = plane ξ z := by
  have le (v) (y : ℂ) (e : ‖y‖ = 2 * |π|) : |l (Pi.single v y)| ≤ ‖l‖ * 8 :=
    l.le_opNorm_of_le (by simp [Pi.norm_single, e, abs_of_pos Real.pi_pos]; linarith [Real.pi_le_four])
  refine ⟨fun v => ⟨l (Pi.single v (2 * π)), -l (Pi.single v (2 * π * I))⟩, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun v => ?_, fun z => ?_⟩
  · grw [Complex.norm_le_abs_re_add_abs_im]; dsimp only; grw [abs_neg, le _ _ (by simp), le _ _ (by simp)]; linarith
  simp only [ec, plane, Complex.mul_re, neg_mul, sub_neg_eq_add, mul_comm (l _)]
  simp only [← smul_eq_mul _ (l _), ← map_smul, ← map_add, ← map_sum]
  congr; ext v; simp [sum_add_distrib, Pi.single_apply, Complex.ext_iff, mul_comm]

def IsLog (γ : F) (z : Point F) : Prop := ∀ v : InfinitePlace F, v.embedding γ = (z v).exp

theorem IsLog.unique (h : IsLog γ z) (k : IsLog δ z) : γ = δ := RingHom.injective _ ((h (Classical.arbitrary _)).trans (k _).symm)

omit [NumberField F] in
theorem IsLog.div (h : IsLog γ z) (k : IsLog δ w) : IsLog (γ / δ) (z - w) := fun v => by simp [h v, k v, Complex.exp_sub]

theorem isLog_logs (h : ν ≠ 0) : IsLog (ν : F) (logs 0 ν) := fun v => by simpa [logs] using (Complex.exp_log (by simpa)).symm

omit [NumberField F] in
theorem IsLog.log (h : IsLog γ z) {v} (l : |(z v).im| < 1) : (v.embedding γ).log = z v := by
  rw [h, Complex.log_exp] <;> linarith [abs_lt.1 l, Real.two_le_pi]

variable (F) in
def unitLogs : Submodule ℤ (Point F) := (AddSubgroup.ofSub {z | ∃ u : (𝓞 F)ˣ, IsLog (u : F) z} ⟨0, 1, by simp [IsLog]⟩
  fun _ ⟨u, h⟩ _ ⟨v, k⟩ => ⟨u * v⁻¹, by simpa [← sub_eq_add_neg, ← div_eq_mul_inv (G := F)] using h.div k⟩).toIntSubmodule

instance : DiscreteTopology (unitLogs F) := discreteTopology_of_isOpen_singleton_zero <| Metric.isOpen_singleton_iff.2
  ⟨1 / 2, by simp, fun ⟨z, u, h⟩ l => Subtype.ext <| funext fun v => by
    replace l (v) : ‖z v‖ < 1 / 2 := (norm_le_pi_norm z v).trans_lt (by simpa using l)
    have := Family.eq_zero_of_dvd (m := 1) (μ := u.1 - 1) (by simp) fun v => by
      simpa [← v.norm_embedding_eq, ← h v] using (Complex.norm_exp_sub_one_le (x := z v) (by linarith [l v])).trans_lt (c := 1) (by linarith [l v])
    simpa [sub_eq_zero.1 this] using (h.log (v := v) (by linarith [l v, Complex.abs_im_le_norm (z v)])).symm⟩

variable (F) in
theorem exists_bounded : ∃ C, ∀ κ : AddChar (Point F) Circle, ∃ ξ, ‖ξ‖ ≤ C ∧ ∀ z ∈ unitLogs F, κ z = plane ξ z := by
  obtain ⟨ι, _, e, sub⟩ := exists_lattice (unitLogs F)
  obtain ⟨l, dot⟩ : ∃ l : (ι → ℝ) →L[ℝ] Point F →L[ℝ] ℝ, ∀ y z, l y z = y ⬝ᵥ e.symm z :=
    ⟨((dotProductBilin ℝ ℝ).compl₂ e.symm.toLinearMap).toContinuousBilinearMap, fun _ _ => rfl⟩
  refine ⟨16 * (‖l‖ * 1), fun κ => ?_⟩
  obtain ⟨τ, one, freq⟩ := exists_frequency (κ.compAddMonoidHom (e.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft ι)))
  obtain ⟨ξ, le, eq⟩ := exists_plane (l τ)
  refine ⟨ξ, by grw [le, l.le_opNorm_of_le one], fun z m => ?_⟩
  obtain ⟨n, rfl⟩ := sub z m
  rw [← eq, dot, e.symm_apply_apply]; exact freq n

def typeOf (t : InfinitePlace F → ℝ) (n : InfinitePlace F → ℤ) : Point F := fun v => ⟨t v, -n v⟩

theorem IsLog.arch (h : IsLog γ z) (t n) : arch t n γ = plane (typeOf t n) z := by
  simp [arch_apply, h _, unitaryChar_exp, plane, typeOf, sum_mul, Complex.exp_sum, -Circle.exp_add]

theorem exists_type (h : ∀ z, IsLog 1 z → plane ξ z = 1) : ∃ t n, ξ = typeOf t n := by
  choose n e using fun v => Complex.exp_eq_one_iff.1 (h (Pi.single v (2 * π * I)) fun w => by by_cases h : w = v <;> simp [h])
  refine ⟨fun v => (ξ v).re, n, funext fun v => Complex.ext rfl ?_⟩
  have := congr($(e v).im)
  simp [Pi.single_apply, apply_ite Complex.re] at this
  exact mul_right_cancel₀ Real.two_pi_pos.ne' (by simp [typeOf, ← this])

def unitOf (𝔞 : Ideal (𝓞 F)) : (FractionalIdeal (𝓞 F)⁰ F)ˣ := if h : 𝔞 = ⊥ then 1 else .mk0 𝔞 (by simpa)

theorem unitOf_mul (a : 𝔞 ≠ ⊥) (b : 𝔟 ≠ ⊥) : unitOf (𝔞 * 𝔟) = unitOf 𝔞 * unitOf 𝔟 := by simp [unitOf, a, b]

theorem exists_character (h : 𝔪 ≠ ⊥) (k : _ →* Circle) {t n} (e : ∀ a : 𝓞 F, a ≠ 0 → a - 1 ∈ 𝔪 → k (unitOf (.span {a})) = arch t n (a : F)) :
    ∃ ψ : Hecke F, ψ.𝔪 = 𝔪 ∧ ψ.t = t ∧ ψ.n = n ∧ ∀ 𝔞 ≠ ⊥, IsCoprime 𝔞 𝔪 → ψ.χ 𝔞 = k (unitOf 𝔞) := by
  refine ⟨⟨⟨⟨fun 𝔞 => if 𝔞 ≠ ⊥ ∧ IsCoprime 𝔞 𝔪 then k (unitOf 𝔞) else 0, by simp⟩, by simp [unitOf, (coprime_top 𝔪).symm], fun 𝔞 𝔟 => ?_⟩, 𝔪, h,
    by simp +contextual, by simp +contextual, t, n, fun a z m => (ite_eq_left ⟨by simpa, coprime_of_sub m⟩).trans ((e a z m).trans arch_eq)⟩,
    rfl, rfl, rfl, by simp +contextual⟩
  simp only [ne_eq, Ideal.mul_eq_bot, IsCoprime.mul_left_iff]; split_ifs <;> simp_all [unitOf_mul]

theorem isUnit_mk : IsUnit (Ideal.Quotient.mk 𝔪 ν) ↔ IsCoprime (.span {ν}) 𝔪 := by
  simp only [coprime_span, isUnit_iff_exists_inv, Ideal.Quotient.mk_surjective.exists, ← Ideal.Quotient.eq, map_mul, map_one]

theorem exists_ne_zero (h : 𝔪 ≠ ⊥) (ν) : ∃ μ ≠ 0, μ - ν ∈ 𝔪 := by
  rcases eq_or_ne ν 0 with rfl | n
  exacts [by simpa [and_comm] using 𝔪.ne_bot_iff.1 h, ⟨ν, n, by simp⟩]

variable (F) in
theorem exists_near : ∃ C, ∀ 𝔪 ≠ ⊥, ∀ (η : MulChar (𝓞 F ⧸ (𝔪 : Ideal (𝓞 F))) ℂ) (ξ), ∃ ψ : Hecke F,
    ψ.𝔪 = 𝔪 ∧ ψ.fin = η ∘ Ideal.Quotient.mk 𝔪 ∧ ‖ξ - typeOf ψ.t ψ.n‖ ≤ C := by
  refine (exists_bounded F).imp fun C bdd 𝔪 h η ξ => ?_
  have := Ideal.finiteQuotientOfFreeOfNeBot 𝔪 h
  let A := (𝓞 F)⁰ ⊓ (IsUnit.submonoid _).comap (Ideal.Quotient.mk 𝔪)
  have nz (a : A) : a.1 ≠ 0 := nonZeroDivisors.ne_zero a.2.1
  obtain ⟨ρ, rho⟩ : ∃ ρ : A →* Circle, ∀ a, ρ a = η a.1 := ⟨.mk' (fun a => ⟨η a.1, mem_sphere_zero_iff_norm.2
    ((η.toMonoidHom.comp (Units.coeHom _)).isOfFinOrder (isOfFinOrder_of_finite (IsUnit.unit a.2.2))).norm_eq_one⟩)
      fun a b => Circle.ext (map_mul η (a.1 : 𝓞 F ⧸ 𝔪) b.1), fun _ => rfl⟩
  let L : Submonoid (A × Multiplicative (Point F)) := ⟨⟨{x | IsLog (x.1.1 : F) x.2.toAdd}, fun h k v => by simp [h v, k v, Complex.exp_add]⟩, by simp [IsLog]⟩
  obtain ⟨κ, ka⟩ := Family.exists_extend ((MonoidHom.snd ..).comp L.subtype) (ρ.comp ((MonoidHom.fst ..).comp L.subtype))
    fun a b (e : a.1.2 = b.1.2) => congrArg ρ (Subtype.ext (RingOfIntegers.ext (IsLog.unique a.2 (e ▸ b.2))))
  obtain ⟨ω, om⟩ : ∃ ω : Point F → Circle, ∀ z, ω z = plane ξ z := ⟨fun _ => .exp _, fun _ => rfl⟩
  obtain ⟨ζ, le, ze⟩ := bdd ⟨fun z => κ (.ofAdd z) * ω z, Circle.ext (by simp [om, plane]), fun z w => Circle.ext (by simp [om, plane_add]; ring)⟩
  have unit (u : (𝓞 F)ˣ) (z) (l : IsLog (u : F) z) : η u.1 * plane (ξ - ζ) z = 1 := by
    refine mul_right_cancel₀ (b := plane ζ z) (Complex.exp_ne_zero _) ?_
    rw [mul_assoc, ← add_plane, sub_add_cancel, one_mul, ← ze z ⟨u, l⟩]
    exact congr($((congrArg Subtype.val (ka ⟨(⟨u, u.isUnit.mem_nonZeroDivisors, u.isUnit.map _⟩, .ofAdd z), l⟩)).trans (rho _)) * $(om z)).symm
  obtain ⟨t, n, ty⟩ := exists_type (ξ := ξ - ζ) (by simpa using unit 1)
  obtain ⟨σ, si⟩ : ∃ σ : A →* Circle, ∀ a, σ a = arch t n (a.1 : F) := ⟨.mk' (fun a => ⟨_, mem_sphere_zero_iff_norm.2
    (norm_arch (t := t) (n := n) (a := (a.1 : F)) (by simpa using nz a))⟩) fun a b => Circle.ext (map_mul (arch t n) (a.1 : F) b.1), fun _ => rfl⟩
  obtain ⟨k, e⟩ := Family.exists_extend (A := A) (.mk' (fun a => unitOf (.span {a.1})) fun a b => by
    rw [← unitOf_mul, Ideal.span_singleton_mul_span_singleton] <;> simp [nz]) (ρ * σ) fun a b e => by
      obtain ⟨u, e⟩ := (Ideal.span_singleton_eq_span_singleton (x := a.1) (y := b.1)).1 (by
        simpa [unitOf, nz, -FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_inj] using e)
      have := unit u _ (isLog_logs u.ne_zero)
      rw [ty, ← (isLog_logs u.ne_zero).arch] at this
      ext; simp [rho, si, ← e]; linear_combination -η a.1 * arch t n (a.1 : F) * this
  have span (a) (z : a ≠ 0) (c : IsCoprime (.span {a}) 𝔪) : k (unitOf (.span {a})) = η a * arch t n (a : F) := by
    simpa [rho, si] using congr(($(e ⟨a, mem_nonZeroDivisors_of_ne_zero z, isUnit_mk.2 c⟩) : ℂ))
  obtain ⟨ψ, rfl, rfl, rfl, val⟩ := exists_character h k (t := t) (n := n) fun a z m => by simp [span a z (coprime_of_sub m), Ideal.Quotient.eq.2 m]
  refine ⟨ψ, rfl, funext fun ν => ?_, by simpa [← ty]⟩
  obtain ⟨a, z, m⟩ := exists_ne_zero h ν
  rw [← ψ.fin_congr m, Function.comp, ← Ideal.Quotient.eq.2 m]
  by_cases c : IsCoprime (.span {a}) ψ.𝔪
  · exact mul_right_cancel₀ (arch_ne_zero (by simpa)) ((ψ.fin_mul_arch z).trans ((val _ (by simpa) c).trans (span a z c)))
  · rw [ψ.fin_eq_zero c, η.map_nonunit (mt isUnit_mk.1 c)]

theorem primitive_iff {ψ : Hecke F} :
    ψ.Primitive ↔ ∀ 𝔫, ψ.𝔪 ≤ 𝔫 → (∀ a ≠ 0, IsCoprime (.span {a}) ψ.𝔪 → a - 1 ∈ 𝔫 → ψ.fin a = 1) → 𝔫 ≤ ψ.𝔪 := by
  simp +contextual only [Primitive, ne_eq, not_false_eq_true, fin_eq, finitePart_eq_one]

end Automorphic.Fourth.Resolve
