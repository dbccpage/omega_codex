import Gln.GaussianModel.SteinbergForms.TrueCovers.RamifiedCharacter.FunctionalEquationRatio
import Gln.GaussianModel.Ramanujan.Automorphic.Main

noncomputable section
namespace SteinbergForms.Actual.Sign
open NumberField GaussianFoundations.Ideles Filter Topology Analysis.Standard
open GaussianFoundations.HeckeCharacters₂ (pull)
open SteinbergRankThree.Statement (charAt)
open scoped Classical
variable [Datum] {v : Place F} {f : Frame} {φ ψ : AlgebraAdelesˣ → ℂ} {b x y : AlgebraAdelesˣ} {α β : Place F → Fin n → ℂ}
local notation "K" => v.adicCompletion F

theorem HasRatio.cross {S c d c' d' Z Z' W W'} (h : HasRatio S α β b c d Z Z') (k : HasRatio S α β b c' d' W W') (ne : ∀ s : ℂ, far < s.re → product S α s ≠ 0) :
    ∃ κ ≠ 0, ∀ s, factor b d s * factor b c' s * (Z' s * W s) = κ * (factor b d' s * factor b c s * (W' s * Z s)) := by
  obtain ⟨⟨_, _, κ, p, h⟩, _, _, μ, q, k⟩ := And.intro h k
  refine ⟨κ / μ, div_ne_zero p q, eq_of_large (by fun_prop) (by fun_prop) fun s l => mul_left_cancel₀ (ne s l) ?_⟩
  rw [div_mul_eq_mul_div, ← mul_div_assoc, eq_div_iff q]
  linear_combination factor b d' s * W' s * h s l - factor b d s * Z' s * k s l

theorem IsPrime.ext {π} (p : IsPrime π) {ξ η : (Alg D K)ˣ →ₜ* Circle} (e : ξ π = η π) (h : ∀ a, ‖reducedNorm₂ a.1‖ = 1 → ξ a = η a) : ξ = η := DFunLike.ext _ _ fun a => by
  obtain ⟨j, k⟩ := p.pow a
  simp only [← size_atPrime] at h k
  simpa [e] using h (a / π ^ j) (by simp only [map_div, map_zpow, k]; exact div_self (zpow_pos (size_pos _) _).ne')

theorem IsEigen.narrow (h : IsEigen f α φ) (ne : φ x ≠ 0) : ∃ δ > 0, ∀ N : ℕ, (∀ v ∈ f.S, ‖(N : v.adicCompletion F)‖ ≤ δ) →
    ∀ᶠ c : Inf in 𝓝 0, ∀ g ∈ core f, comp arch (g - 1) = c → g.1 - 1 ∈ lattice f N → |(φ (x * g) / φ x).im| < (φ (x * g) / φ x).re := by
  have := h.continuous
  obtain ⟨δ, p, k⟩ := exists_narrow (f := f) ((isOpen_lt (f := fun g => |(φ (x * g) / φ x).im|) (g := fun g => (φ (x * g) / φ x).re) (by fun_prop) (by fun_prop)).eventually_mem
    (by simp [ne])) fun v o g k c => by
      have := (h.satake v o (x * g)).right 1 k c
      simp only [one_mul, map_one, mul_one] at this
      simp only [Set.mem_ofPred_eq, ← mul_assoc, this, imp_self]
  exact ⟨δ, p, fun N small => (tendsto_norm_zero.eventually_le_const p).mono fun c l g i e j =>
    k g i (e ▸ l) fun v s => (pi_norm_le_iff_of_nonneg p.le).2 fun i => (j.2 v s i).trans (small v s)⟩

theorem HasRatio.compare {S Z Z' W W'} {u x y : Circle} {ε : ℂ} (direct : HasRatio S α β b (1 * x) (1 * ↑(u * x)) Z Z')
    (dual : HasRatio S α⁻¹ β⁻¹ b (1 * (x : ℂ)⁻¹) (1 * (↑(u * x) : ℂ)⁻¹) (Z <| 1 - ·) (Z' <| 1 - ·)) (direct' : HasRatio S α β b (ε * y) (ε * ↑(u * y)) W W')
    (dual' : HasRatio S α⁻¹ β⁻¹ b (ε * (y : ℂ)⁻¹) (ε * (↑(u * y) : ℂ)⁻¹) (W <| 1 - ·) (W' <| 1 - ·)) (nZ : Z (far + 1) ≠ 0) (nW : W (far + 1) ≠ 0)
    (h : IsEigen f α φ) (e : f.S = S) (lt : size b < 1) (le : ‖ε‖ ≤ 1) (moves : u ≠ 1) : x = ε * y := by
  subst e
  obtain ⟨κ, n, first⟩ := direct.cross direct' fun s l => (hasProd_product (h.norm · · · |>.2.1) l).1
  obtain ⟨μ, n', second⟩ := dual.cross dual' fun s l => (hasProd_product (fun v k i => by simpa using (h.norm v k i).2.2) l).1
  have nonzero {c s : ℂ} (l : ‖c‖ ≤ 1) (re : 0 < s.re) : factor b c s ≠ 0 := IsUnit.ne_zero <| isUnit_one_sub_of_norm_lt_one <| by
    grw [norm_mul, l, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (size_pos _)]; exact Real.rpow_lt_one (size_pos _).le lt (by simp; positivity)
  have nW' : W' (far + 1) ≠ 0 := fun z => by
    obtain ⟨κ, n, e⟩ := direct'.eq
    exact mul_ne_zero n (mul_ne_zero (nonzero (by simpa) (by simp; positivity)) (mul_ne_zero (hasProd_product (h.norm · · · |>.2.1) (by simp)).1 nW))
      ((e (far + 1) (by simp)).symm.trans (by simp [z]))
  obtain ⟨t, angle⟩ := Circle.exp_surjective (x)⁻¹
  obtain ⟨s, re, val⟩ : ∃ s : ℂ, 0 < (1 - s).re ∧ ∀ c, factor b c s = 1 - c / x := ⟨(t / Real.log (size b) : ℝ) * Complex.I - m / 2, by simp; linarith [m.cast_nonneg (α := ℝ)], fun c => by
    rw [factor, sub_add_cancel, Complex.cpow_def_of_ne_zero (mod_cast (size_pos b).ne'), ← Complex.ofReal_log (size_pos b).le, ← mul_assoc, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ (Real.log_neg (size_pos b) lt).ne, ← Circle.coe_exp, angle]; rfl⟩
  have := cancel (direct'.right.fun_mul direct.left) (mul_ne_zero nW' nZ)
    (A := fun s => factor b (1 * ↑(u * x)) s * factor b (ε * y) s *
      (μ * (factor b (ε * (↑(u * y) : ℂ)⁻¹) (1 - s) * factor b (1 * (x : ℂ)⁻¹) (1 - s))))
    (B := fun s => factor b (1 * x) s * (κ * factor b (ε * ↑(u * y)) s *
      factor b (1 * (↑(u * x) : ℂ)⁻¹) (1 - s) * factor b (ε * (y : ℂ)⁻¹) (1 - s))) (by fun_prop) (by fun_prop) (fun s => by
      have := second (1 - s)
      simp only [sub_sub_cancel] at this
      linear_combination factor b (1 * (↑(u * x) : ℂ)⁻¹) (1 - s) * factor b (ε * (y : ℂ)⁻¹) (1 - s) * first s -
        factor b (1 * ↑(u * x)) s * factor b (ε * y) s * this) s
  replace := (mul_eq_zero.1 (this.trans (by simp [val]))).resolve_right (mul_ne_zero n' (mul_ne_zero (nonzero (by simpa) re) (nonzero (by simp) re)))
  simpa [val, sub_eq_zero, eq_div_iff, eq_comm (b := (u : ℂ)), mt Circle.coe_eq_one.1 moves] using this

set_option maxHeartbeats 600000 in
theorem IsEigen.unique (h : IsEigen f α φ) (k : IsEigen f α ψ) (ne : φ x ≠ 0) (ne' : ψ y ≠ 0) (ram : Ramified D v) {θ η : (Alg D K)ˣ →ₜ* Circle}
    (acts : Acts φ θ) (acts' : Acts ψ η) (near : ∀ᶠ a in 𝓝 1, θ a = η a) : θ = η := by
  classical
  obtain ⟨C, zC, shares⟩ := exists_shares
  obtain ⟨_, χ, u, moves, shallow⟩ := exists_shallow F (one_lt_pnorm v) (Nat.lt_succ_self _)
  have := RamanujanBound.Cusp.infinite_places F
  obtain ⟨w, other⟩ := exists_ne v
  have good := (insert v (insert w f.S)).eventually_cofinite_notMem.and <| (eventually_whole f).and <| (eventually_unit (Automorphic.Tate.different F)).and <|
    (eventually_norm_nat F zC).and (eventually_norm_nat F (pnorm v ^ 2).succ_ne_zero)
  obtain ⟨B, z, bad⟩ := exists_nat_small (eventually_cofinite.1 good).toFinset fun _ => one_pos
  obtain ⟨T, mem⟩ : ∃ T : Finset (Place F), ∀ {v}, v ∉ T ↔ ‖(B : v.adicCompletion F)‖ = 1 :=
    ⟨_, (eventually_cofinite.1 (eventually_norm_nat F z)).mem_toFinset.not_left⟩
  choose out whole different cC cM using fun v (s : v ∉ T) => not_not.1 fun k => (bad v ((eventually_cofinite.1 good).mem_toFinset.2 k)).ne (mem.1 s)
  obtain ⟨iv, iw, sub⟩ : v ∈ T ∧ w ∈ T ∧ f.S ⊆ T := by simp only [← Finset.insert_subset_iff]; exact fun v => not_imp_not.1 (out v)
  replace h := h.enlarge sub; replace k := k.enlarge sub
  obtain ⟨δ, pos, narrow⟩ := h.narrow ne
  obtain ⟨δ', pos', narrow'⟩ := k.narrow ne'
  obtain ⟨j, small⟩ := (T.eventually_all.2 fun v s => (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (B : v.adicCompletion F))
    ((norm_nat_le ..).lt_of_ne (mem.2 · s))).eventually_lt_const (lt_min one_pos (lt_min pos pos'))).exists
  replace small {N} (d : B ^ j ∣ N) (v) (s : v ∈ T) : ‖(N : v.adicCompletion F)‖ < min 1 (min δ δ') := (small v s).trans_le' <| by
    obtain ⟨c, rfl⟩ := d; grw [Nat.cast_mul, norm_mul, norm_nat_le v c]; simp
  simp only [lt_min_iff] at small
  simp only [norm_nat_eq_one] at mem cC cM
  have cop (v s) := (cC v s).mul_right (((mem.1 s).pow_right j).mul_right (cM v s))
  obtain ⟨_, χ₁, u₁, deep⟩ := exists_deep F (M := C * (B ^ j * (pnorm v ^ 2).succ)) (by positivity)
  obtain ⟨N, a, dvd, sh, val⟩ := shares (f := f.enlarge sub) (χ' := χ) ⟨fun v s => whole v s _, different⟩ (by positivity) (small (dvd_mul_right ..) · · |>.1) cop deep
    fun z a b => shallow z a (multiples_le (dvd_mul_left ..) b)
  replace small := small (dvd_of_mul_right_dvd dvd)
  obtain ⟨χ₂, only, un⟩ := exists_onlyAt ram (component v χ₁ * θ)⁻¹
  replace un (a e) : (component v χ₂ * (component v χ₁ * θ)) a = 1 := mul_eq_one_iff_eq_inv.2 (un a e)
  obtain ⟨π, p⟩ := exists_prime ram
  have cv : (pnorm v).Coprime (pnorm v ^ 2).succ := by simp [sq]
  obtain ⟨ϖ, e⟩ := GaussianFoundations.HeckeCharacters₂.exists_uniformizer v
  have spec := charAt_spec (u.ne_zero cv)
  have triv (b : (Alg D K)ˣ) (one : ‖reducedNorm₂ b.1‖ = 1) : component v χ b = 1 := by
    have : Valued.v (reducedNorm₂ b.1) = 1 := (Valued.toNormedField.norm_le_one_iff.1 one.le).antisymm (Valued.toNormedField.one_le_norm_iff.1 one.ge)
    have := Circle.ext ((spec (unitReducedNorm b * ϖ) (by simp [this, e])).trans (spec ϖ e).symm)
    rwa [map_mul, map_mul, mul_eq_right, ← det_atPrime] at this
  replace moves : component v χ π ≠ 1 := fun z => moves <| by
    obtain ⟨b, k⟩ := ram.reducedNorm_surjective ϖ
    lift b to (Alg D K)ˣ using isUnit_reducedNorm₂.1 (k ▸ ϖ.isUnit)
    rw [← u.eq cv, ← spec (unitReducedNorm b) (by rwa [val_unitNrd, k]), ← det_atPrime, ← component_apply, p.ext (η := 1) z triv]; rfl
  have twist {φ} (h : IsEigen (f.enlarge sub) α φ) := (h.twist fun v s => u₁.ne_zero (cop v s)).twist fun _ s => only.unramified (ne_of_mem_of_not_mem iv s).symm
  have equation {φ x θ ε t r} (h : IsEigen (f.enlarge sub) α φ) (ne : φ x ≠ 0) (acts : Acts φ θ) (fits : Fits (component v χ₂ * (component v χ₁ * θ)) π ε t r)
      (narrow : ∀ᶠ c : Inf in 𝓝 0, ∀ g ∈ core (f.enlarge sub), comp arch (g - 1) = c → g.1 - 1 ∈ lattice (f.enlarge sub) N → |(φ (x * g) / φ x).im| < (φ (x * g) / φ x).re) :=
    exists_equation (x := x) (twist h) (by simpa)
      ⟨fun v s => whole v s _, different⟩ ram iv ⟨w, iw, other⟩ ((acts.twist _).twist _) p fits sh (fun v s => u.ne_zero (cM v s)) triv <| by
        filter_upwards [narrow, only.near (P := fun z => |z.im| < z.re) ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp))] with c a b g i e one l
        replace a := abs_lt.1 (a g i e l); replace b := abs_lt.1 (b g e (val g i l).1 one)
        refine le_of_le_of_eq (b := (φ (x * g) / φ x * pull χ₂ (det g)).re) (by rw [Complex.mul_re]; clear * - a b; nlinarith) (congrArg _ ?_)
        simp only [map_mul, Circle.coe_mul, (val g i l).2, AddChar.map_neg_eq_inv, Circle.coe_inv]; field_simp [Circle.coe_ne_zero]
  obtain ⟨_, _, fits⟩ := exists_fits ram p (.of_forall un)
  obtain ⟨_, _, fits'⟩ := exists_fits ram p (ξ := component v χ₂ * (component v χ₁ * η)) (near.mono fun a e => by simpa only [ContinuousMonoidHom.mul_apply, e] using un a)
  rw [ite_eq_left un] at fits
  obtain ⟨Z, Z', nZ, direct, dual⟩ := equation h ne acts fits (narrow N (small · · |>.2.1.le))
  obtain ⟨W, W', nW, direct', dual'⟩ := equation k ne' acts' fits' (narrow' N (small · · |>.2.2.le))
  rw [← mul_right_inj (component v χ₁), ← mul_right_inj (component v χ₂)]
  have := direct.compare dual direct' dual' nZ nW (twist h) rfl ((size_atPrime π).trans_lt p.lt) (by split <;> simp) moves
  split_ifs at this with e
  exacts [p.ext (Circle.ext (this.trans (one_mul _))) fun a i => (un a i).trans (e a i).symm, (Circle.coe_ne_zero _ (this.trans (zero_mul _))).elim]

end SteinbergForms.Actual.Sign
