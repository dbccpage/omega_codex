import Gln.GaussianModel.QuaternionForms.ModularCurves.Kummer.EichlerShimuraCongruence
import Gln.GaussianModel.QuaternionForms.ModularCurves.Kummer.Eisenstein

noncomputable section
namespace QuaternionForms.Modular
open CongruenceSubgroup Finset

structure Frame (N r : ℕ) where
  loop : Fin r → Gamma0 N
  coord : Gamma0 N → Fin r → ℤ
  coord_mul (γ δ) : coord (γ * δ) = coord γ + coord δ
  coord_shift : coord (shift N) = 0
  coord_loop (i) : coord (loop i) = Pi.single i 1
  spans : ∃ M ≠ 0, ∀ (A : Type) [CommGroup A] (φ : Gamma0 N →* A), φ (shift N) = 1 → ∀ γ, φ γ ^ (M : ℕ) = (∏ i, φ (loop i) ^ coord γ i) ^ M

variable {N r m : ℕ}

theorem exists_frame (N : ℕ) [NeZero N] : ∃ r, Nonempty (Frame N r) := by
  let G := Abelianization (Gamma0 N) ⧸ Subgroup.zpowers (Abelianization.of (shift N))
  let π : Gamma0 N →* G := (QuotientGroup.mk' _).comp Abelianization.of
  have s : Function.Surjective π := QuotientGroup.mk_surjective.comp QuotientGroup.mk_surjective
  have z : π (shift N) = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
  have := Group.fg_of_surjective s
  have : Module.Finite ℤ (Additive G) := Module.Finite.iff_addGroup_fg.2 inferInstance
  let T := Submodule.torsion ℤ (Additive G)
  let b := Module.finBasis ℤ (Additive G ⧸ T)
  choose g e using fun i => (T.mkQ_surjective.comp (Additive.ofMul.surjective.comp s)) (b i)
  simp only [Function.comp] at e
  have : Finite T := Module.finite_of_fg_torsion T Submodule.torsion_isTorsion
  refine ⟨_, g, fun γ => b.equivFun (T.mkQ (.ofMul (π γ))), fun _ _ => by simp only [map_mul, ofMul_mul, map_add], by simp only [z, ofMul_one, map_zero],
    fun i => by rw [e]; simp [Finsupp.single_eq_pi_single], Nat.card T, Nat.card_pos.ne', fun A _ φ h γ => ?_⟩
  obtain ⟨ψ, rfl⟩ : ∃ ψ : G →* A, ψ.comp π = φ := ⟨QuotientGroup.lift _ (Abelianization.lift φ) (Subgroup.zpowers_le.2 h), rfl⟩
  have := congrArg (ψ ·.1.toMul) (card_nsmul_eq_zero' (G := T) (x := ⟨.ofMul (π γ) - ∑ i, b.equivFun (T.mkQ (.ofMul (π γ))) i • .ofMul (π (g i)),
    T.ker_mkQ.le (by simp only [LinearMap.mem_ker, map_sub, map_sum, map_smul, e, b.sum_equivFun, sub_self])⟩))
  simpa only [Submodule.coe_smul_of_tower, toMul_nsmul, toMul_sub, toMul_sum, toMul_zsmul, toMul_ofMul, map_pow, map_div, map_prod, map_zpow, div_pow,
    Submodule.coe_zero, toMul_zero, map_one, div_eq_one, MonoidHom.comp_apply] using this

namespace Frame
variable (B : Frame N r) {z : Fin r → ℂ}

theorem eq_sum {φ : Gamma0 N → ℂ} (h : φ ∈ classes N ℂ) (γ) : φ γ = ∑ i, B.coord γ i * φ (B.loop i) := by
  obtain ⟨M, n, s⟩ := B.spans
  simpa [n] using! congrArg Multiplicative.toAdd (s (Multiplicative ℂ) (.mk' (fun γ => .ofAdd (φ γ)) h.1) h.2 γ)

theorem coord_upper {γ : Gamma0 N} (h : γ.1 1 0 = 0) : B.coord γ = 0 := by
  have : γ * γ = shift N ^ (2 * γ.1 0 0 * γ.1 0 1) := Subtype.ext <| Subtype.ext <| by
    have d := (Matrix.det_fin_two _).symm.trans γ.1.2
    rw [h, mul_zero, sub_zero, Int.mul_eq_one_iff_eq_one_or_neg_one] at d
    refine Eq.trans (?_ : γ.1.1 * γ.1.1 = _) (ModularGroup.coe_T_zpow _).symm
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h] <;> grind
  obtain ⟨φ, e⟩ : ∃ φ : Gamma0 N →* Multiplicative (Fin r → ℤ), ∀ γ, (φ γ).toAdd = B.coord γ := ⟨.mk' (fun γ => .ofAdd (B.coord γ)) B.coord_mul, fun _ => rfl⟩
  ext i; simpa [e, B.coord_shift] using congrArg (fun γ => (φ γ).toAdd i) this

def torus (z : Fin r → ℂ) (γ : Gamma0 N) : ℂ := ∏ i, z i ^ B.coord γ i

@[simp] theorem torus_loop (i) : B.torus z (B.loop i) = z i := by simp [torus, B.coord_loop, Pi.single_apply]

theorem torus_shift : B.torus z (shift N) = 1 := by simp [torus, B.coord_shift]

theorem torus_pow (m : ℕ) : B.torus z ^ m = B.torus (z ^ m) := funext fun γ => by
  simp only [Pi.pow_apply, torus, ← prod_pow]; simp only [← zpow_natCast, ← zpow_mul, mul_comm]

theorem torus_order (h : z ^ m = 1) : B.torus z ^ m = 1 := by rw [torus_pow, h]; ext; simp [torus]

variable [NeZero N]

theorem exists_has (hm : m ≠ 0) (h : z ^ m = 1) : ∃ w, Has (B.torus z) w :=
  have up (γ : Gamma0 N) (h : γ.1 1 0 = 0) : B.torus z γ = 1 := by simp [torus, B.coord_upper h]
  have n (i) : z i ≠ 0 := ne_zero_pow hm ((congrFun h i).trans_ne one_ne_zero)
  Modular.exists_has ⟨⟨B.torus z, up 1 rfl⟩, fun _ _ => by simp [torus, B.coord_mul, zpow_add₀ (n _), prod_mul_distrib]⟩ hm (congrFun (B.torus_order h)) up

theorem exists_conj (hm : m ≠ 0) (h : z ^ m = 1) (σ) : ∃ y, y ^ m = 1 ∧ Conj σ (B.torus z) (B.torus y) := by
  obtain ⟨M, n, s⟩ := B.spans
  choose x e using fun i => IsAlgClosed.exists_pow_nat_eq (z i) (Nat.pos_of_ne_zero n)
  obtain rfl : x ^ M = z := funext e
  obtain ⟨w, a⟩ := B.exists_has (z := x) (mul_ne_zero n hm) (by rwa [pow_mul])
  obtain ⟨χ, w', b, c⟩ := a.exists_conj σ
  have g {χ w} (a : Has χ w) : χ (shift N) = 1 ↔ ex w ∈ grid 1 := by rw [← a.eq_iff, ex_mem_grid, pow_one, one_smul, inv_smul_eq_iff, eq_comm]; rfl
  have k := Conj.pow ⟨_, _, a, b, c⟩ M
  rw [show χ ^ M = B.torus (χ ∘ B.loop) ^ M from funext fun γ => by
    simpa [torus, Has.hom] using congrArg Units.val (s ℂˣ b.hom.toHomUnits (Units.ext ((g b).2 (grid_of_support ((g a).1 B.torus_shift) (by simp [c])))) γ),
    torus_pow, torus_pow] at k
  exact ⟨_, funext fun i => by simpa using congrFun ((k.pow m).eq_one (B.torus_order h)) (B.loop i), k⟩

end Frame
end QuaternionForms.Modular
