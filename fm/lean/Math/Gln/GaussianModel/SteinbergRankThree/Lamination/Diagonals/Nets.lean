import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Points
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.ThreeCircles

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Function Filter
open scoped NNReal

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {t : ℝ} {R : ℕ}

def NullJets (n : σ → ℕ) (f : σ → P → Cl) (y : P) : Prop := ∃ g : σ → P → Cl, (∀ᶠ i in σ.𝒰, ∃ 𝕜, IsFn 𝕜 (g i)) ∧ IsNull g ∧
  ∀ᶠ i in σ.𝒰, ∀ d, d.degree < n i → (Half.taylor y (f i)).coeff d = (Half.taylor y (g i)).coeff d

theorem NullJets.le {n : σ → ℕ} {f : σ → P → Cl} {y} (h : NullJets n f y) (c : IsCount n) {δ : ℝ≥0} (δ₀ : 0 < δ) :
    ∀ᶠ i in σ.𝒰, ∀ d, d.degree < n i → ‖(Half.taylor y (f i)).coeff d‖₊ ≤ δ ^ n i := by
  obtain ⟨⟨g, o, v, e⟩, R, m⟩ := And.intro h (exists_region y)
  obtain ⟨r, p, l⟩ := exists_pos_mul_lt one_pos (height y)
  rw [mul_comm] at l
  obtain ⟨c, q⟩ := c.size_le_pow (mul_pos δ₀ p)
  filter_upwards [o, q, v R c, e] with i ⟨_, o⟩ q v e d x
  refine le_of_mul_le_mul_right ?_ (pow_pos p (n i))
  rw [← mul_pow, e d x]
  grw [← q, pow_le_pow_right_of_le_one' ((le_mul_of_one_le_right' (one_le_height y)).trans l.le) x.le]
  exact (o.cauchy l).1 (fun w a => v w (by rwa [mem_region_iff_height, height_eq_of_mem_disc l a, ← mem_region_iff_height])) d

def Under (n : σ → ℕ) (f : σ → P → Cl) (R : ℕ) (c : ℤ) : Prop := ∀ᶠ i in σ.𝒰, ∀ y ∈ region P R, ‖f i y‖₊ ≤ ((ℓ : ℝ≥0) ^ c) ^ n i

theorem Under.mono {n : σ → ℕ} {f : σ → P → Cl} {c d} (h : Under n f R c) (l : c ≤ d) : Under n f R d :=
  Eventually.mono h fun _ h y m => (h y m).trans (pow_le_pow_left' (zpow_le_zpow_right₀ one_lt_ell.le l) _)

theorem exists_size_le_pow (p : 0 < t) (r) : ∃ k : ℕ, ∀ᶠ i : σ in σ.𝒰, size r i ≤ ((ℓ : ℝ≥0) ^ k) ^ expo t i := by
  obtain ⟨k, l⟩ := exists_lt_nsmul p r
  exact ⟨k, by filter_upwards [eventually_exponent_nat_mul k t, size_le_pow_exponent l] with i e l; rwa [← pow_mul, ← e, ← nsmul_eq_mul]⟩

theorem isNull_of_under {f : σ → P → Cl} (p : 0 < t) (h : ∀ R c, Under (expo t) f R c) : IsNull f := fun R r => by
  obtain ⟨k, l⟩ := exists_size_le_pow (σ := σ) p (-r)
  filter_upwards [l, h R (-k)] with i l h y m
  exact (h y m).trans (by simpa [size_neg] using inv_anti₀ (size_pos ..) l)

theorem exists_finset_gain {z : P} (h : z ∈ region P R) (m : ℕ) : ∃ S : Finset P, (∀ y ∈ S, ∀ 𝕜 : Coef, 𝕜.Has z → 𝕜.Has y) ∧
    ∀ (n : σ → ℕ) (f : σ → P → Cl) c, IsCount n → (∀ᶠ i in σ.𝒰, ∃ 𝕜, IsFn 𝕜 (f i)) → (∀ y ∈ S, NullJets n f y) →
      Under n f (R + 1) c → Under n f R (c - m) := by
  obtain ⟨δ, p, S, s, h⟩ := exists_small_of_jets h m
  refine ⟨S, fun y m => (s y m).2, fun n f c k o j u => ?_⟩
  have q : 0 < (ℓ : ℝ≥0) ^ c := zpow_pos ell_pos c
  filter_upwards [o, u, S.eventually_all.2 fun y m => (j y m).le k (mul_pos q p)] with i ⟨𝕜, o⟩ u j y r
  have C : IsFn 𝕜 fun _ : P => ((ℓ : Cl) ^ c) ^ n i := isFn_const (pow_mem (zpow_mem (natCast_mem 𝕜 ℓ) _) _)
  have e (x : Cl) (B : ℝ≥0) : ‖((ℓ : Cl) ^ c) ^ n i * x‖₊ ≤ B ↔ ‖x‖₊ ≤ ((ℓ : ℝ≥0) ^ c) ^ n i * B := by rw [← inv_mul_le_iff₀ (pow_pos q _)]; simp
  have h := h 𝕜 (n i) ((fun _ => ((ℓ : Cl) ^ c) ^ n i) * f i)
  simp only [mem_Integral, Pi.mul_apply, C.taylor_mul o, taylor_const, MvPowerSeries.coeff_C_mul, e, ← mul_pow, mul_one] at h
  refine (h ⟨C.mul o, u⟩ j y r).trans_eq ?_
  rw [pow_mul, ← mul_pow, zpow_sub₀ ell_pos.ne', zpow_natCast, inv_pow, div_eq_mul_inv]

theorem smul_mem_region_add {y z : Hs} {γ : GL (Fin 3) ℚ_[ℓ]} {R' R''} (a : y ∈ region Hs R) (b : z ∈ region Hs R') (c : γ • y ∈ region Hs R'') :
    γ • z ∈ region Hs ((R + R') * 2 + R'') := by
  rw [mem_region_iff_height] at *
  grw [height_le_spread (γ • y), spread_smul, spread_le_height, a, b, c, pow_add, pow_mul, pow_add]

theorem exists_region_units {U : Set Gt} (o : IsOpen U) (n : U.Nonempty) :
    ∃ R, ∀ (k : Gt) (z : Hs), ∃ δ, k * toGt δ ∈ U ∧ ∃ y ∈ region Hs R, unitMat δ • y = z := by
  have e (u : Gt) : ∃ δ g, (toGt δ * G.toGt g)⁻¹ = u := let ⟨δ, g, e⟩ := mem_Gt.1 u⁻¹.2; ⟨δ, g, inv_eq_iff_eq_inv.2 (Subtype.ext e)⟩
  obtain ⟨u, m⟩ := n
  obtain ⟨δ, g, rfl⟩ := e u
  have := G.isOpenEmbedding_toGt.continuous
  obtain ⟨R, h⟩ := IsLamination.cocompact (P := Hs) (Γ := Γ) (o.preimage (f := fun g => (toGt δ * G.toGt g)⁻¹) (by fun_prop)) ⟨g, m⟩
  obtain ⟨R', r⟩ := (Hs.isFn_smul (isFn_id (𝕜 := ⊥)) (unitMat δ)).exists_mapsTo R
  refine ⟨R', fun k z => ?_⟩
  obtain ⟨ε, g, rfl⟩ := e k
  obtain ⟨γ, a, b⟩ := h g (unitMat ε⁻¹ • z)
  have e : G.toGt (Γ.toG γ) = toGt γ := rfl
  have f (z : Hs) : γ • z = unitMat γ • z := congrArg (· • z) (Units.ext rfl : (Γ.toSL γ).toGL = unitMat γ)
  exact ⟨ε * γ.1⁻¹ * δ⁻¹, by simpa [Γ.smul_G, e, mul_assoc] using a, _, r b, by simp [f, mul_smul]⟩

theorem exists_net {U : Set Gt} (o : IsOpen U) (n : U.Nonempty) (b : IsCompact (closure U)) (W : ℕ) : ∃ S : Finset Hs,
    ∀ t > 0, ∀ (k : Gt) (f : σ → Hs → Cl) (c : ℤ), (∀ᶠ i in σ.𝒰, ∃ 𝕜, IsFn 𝕜 (f i)) → (∀ R, Under (expo t) f R (c + W * R)) →
      (∀ δ, k * toGt δ ∈ U → ∀ y ∈ S, IsNull fun i => taylorPoly (expo t i) (unitMat δ • y) (f i)) → IsNull f := by
  obtain ⟨⟨R, h⟩, z, m⟩ := And.intro (exists_region_units o n) exists_vertex
  obtain ⟨S, -, s⟩ := exists_finset_gain (σ := σ) (region_mono R.zero_le m) (W * ((R + (R + 1)) * 2) + 1)
  refine ⟨S, fun t p k f c a u j => ?_⟩
  have step {c : ℤ} (u : ∀ R, Under (expo t) f R (c + W * R)) (R') : Under (expo t) f R' (c - 1 + W * R') := by
    have F : {δ | k * toGt δ ∈ U ∧ ∃ y ∈ region Hs R, unitMat δ • y ∈ region Hs R'}.Finite :=
      (finite_units (b.image (continuous_const_mul k⁻¹)) (R ⊔ R')).subset fun δ ⟨a, y, b, c⟩ =>
        ⟨⟨_, subset_closure a, by simp⟩, y, region_mono le_sup_left b, region_mono le_sup_right c⟩
    have : ∀ δ ∈ {δ | k * toGt δ ∈ U ∧ ∃ y ∈ region Hs R, unitMat δ • y ∈ region Hs R'},
        Under (expo t) (fun i y => f i (unitMat δ • y)) R (c - 1 + W * R') := fun δ ⟨m, y, q, r⟩ => by
      have φ {𝕜} : IsFn 𝕜 fun y : Hs => unitMat δ • y := by is_fn
      refine (s _ _ _ (.expo t) (a.mono fun i => .imp fun _ a => a.comp φ) (fun y q => ?_)
        (Eventually.mono (u _) fun i l z m => l _ (smul_mem_region_add q m r))).mono (by push_cast; linarith)
      refine ⟨_, a.mono fun i ⟨𝕜, a⟩ => ?_, (j δ m y q).comp (φ (𝕜 := ⊥)), a.mono fun i ⟨_, a⟩ d l =>
        congrFun (taylorPoly_eq_iff.1 (taylorPoly_comp a φ _ y).symm) ⟨d, l⟩⟩
      exact ((eventually_ge_atTop 𝕜).and (Coef.eventually_has (unitMat δ • y))).exists.imp fun _ h => ((isLinear_taylorPoly h.2 _).isFn (a.mono h.1)).comp φ
    filter_upwards [F.eventually_all.2 this] with i l z m
    obtain ⟨δ, a, y, b, rfl⟩ := h k z
    exact l δ ⟨a, y, b, m⟩ y b
  have all (n : ℕ) : ∀ R, Under (expo t) f R (c - n + W * R) := n.rec (by simpa using u) fun n i => by simpa [sub_sub] using step i
  exact isNull_of_under p fun R d => (all (c + W * R - d).toNat R).mono (by omega)

end SteinbergRankThree.Lam
