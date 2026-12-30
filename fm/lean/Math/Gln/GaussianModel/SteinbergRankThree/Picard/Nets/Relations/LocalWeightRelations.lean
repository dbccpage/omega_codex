import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Relations.LocalWeightLines
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.Main

noncomputable section

namespace SteinbergRankThree.Picard.Relations

open Maass Half Lam Set Filter MeasureTheory
open Bundles (IsUnitFn Alone fine)
open scoped NNReal

variable [Datum] {σ : Scale} {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  {ν μ β : Line P Γ H} {Z : Set H} {Y : Set P} {R : ℕ} {f : P → Cl} {C : ℝ≥0}

theorem nnnorm_eq_of_sub_lt {a b : Cl} (h : ‖a - b‖₊ < ‖b‖₊) : ‖a‖₊ = ‖b‖₊ := by
  simpa [h.le] using IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm h.ne

variable {B : Type*} [CommRing B] {𝓛 : AddSubmonoid (Line P Γ H)} {A A' : Set (H × P)} {φ : Line P Γ H → B}

variable (σ 𝓛 A φ) in
structure Obeys : Prop where
  add {μ ν : Line P Γ H} : μ ∈ 𝓛 → ν ∈ 𝓛 → φ (μ + ν) = φ μ + φ ν
  cover {n} {ν μ : Fin n → Line P Γ H} {U : Fin n → Set (H × P)} : (∀ i, ν i ∈ 𝓛) → (∀ i, μ i ∈ 𝓛) → (∀ i, (ν i).Unit σ (μ i) (U i)) →
    A ⊆ ⋃ i, U i → ∏ i, (φ (μ i) - φ (ν i)) = 0

theorem Obeys.eq (h : Obeys σ 𝓛 A φ) (a : ν ∈ 𝓛) (b : μ ∈ 𝓛) (u : ν.Unit σ μ A) : φ μ = φ ν := by
  simpa [sub_eq_zero] using h.cover (n := 1) (fun _ => a) (fun _ => b) (fun _ => u) (subset_iUnion (fun _ => A) 0)

theorem Obeys.eq_zero (h : Obeys σ 𝓛 A φ) (b : μ ∈ 𝓛) (u : Line.Unit σ 0 μ A) : φ μ = 0 := by
  simpa [h.eq (zero_mem _) b u] using h.add (zero_mem _) (zero_mem _)

theorem exists_multiplier {ρ : P → ℝ≥0} (d : Domain ⊥ Y) (s : Y ⊆ region P R) (n : IsSemiample ρ) (k : IsFn ⊥ f) (l : ∀ z ∈ Y, ‖f z‖₊ ≤ C * ρ z) :
    ∃ q : P → Cl, IsFn ⊥ q ∧ (∀ z ∈ Y, ‖q z‖₊ = ‖f z‖₊) ∧ ∃ C, ∀ z ∈ region P R, ‖q z‖₊ ≤ C * ρ z := by
  obtain ⟨c, le⟩ := (eventually_le_ell_pow C).exists
  obtain ⟨m, m0, t, fn, e⟩ := (Nef.ell c).semiample.mul n R
  obtain ⟨A, M⟩ := d.exists_isModel
  obtain ⟨u, a, b⟩ := M.dense (f := f ^ m) (fun z => one_le_mul one_lt_ell.le (one_le_height z)) (fun _ m => (M.le m).1.tame) fn
    ⟨k.pow m, fun z y => by grw [e (s y), Pi.pow_apply, nnnorm_pow, l z y, le]; rfl⟩ one_half_pos
  obtain ⟨N, b⟩ := Eventually.exists b
  have v : IsFn ⊥ fun z => 1 - u z := (isFn_const (one_mem _)).sub a.1
  obtain ⟨D, up⟩ := (domain_region ⊥ R).exists_le v.nefOn
  refine ⟨_, v.mul k, fun z y => ?_, (1 ⊔ D ^ (m - 1) * (ℓ * ℓ ^ R) ^ N) * ℓ ^ c, fun z y => le_of_pow_le_pow_left₀ m0.ne' zero_le ?_⟩
  · rw [nnnorm_mul, nnnorm_eq_of_sub_lt (a := 1 - u z) (b := 1) (by simpa using (a.2 z y).trans_lt (by norm_num))]; simp
  have b := b.2 z trivial
  simp only [Pi.mul_apply, Pi.pow_apply, e y, Pi.sub_apply, Pi.one_apply, nnnorm_mul, nnnorm_pow, zpow_natCast] at b
  grw [nnnorm_mul, mul_pow, ← pow_sub_one_mul m0.ne', mul_assoc, b, up z y, mem_region_iff_height.1 y, ← mul_assoc, mul_assoc (1 ⊔ _), mul_pow (1 ⊔ _)]
  gcongr ?_ * _; exact le_sup_right.trans (le_self_pow₀ le_sup_left m0.ne')

variable [IsLamination P Γ H] [LeafAction P Γ] {p : Polarisation P Γ}

variable (σ H) in
theorem SemiampleCutoffUnit.exists_unit (S : SemiampleCutoffUnit p R) : ∀ᶠ R' in atTop, ∀ {Z : Set H} {ν : Line P Γ H} {f : P → Cl} {C}, Small P Γ R' Z → IsFn ⊥ f →
    (∀ g ∈ Z, ∀ z ∈ region P R', ‖f z‖₊ ≤ C * ν.ω g z) → ∀ᶠ m in atTop, ∃ μ,
      IsPatch (ν + (2 * m) • .polar H p) Z S.near (fun z => ‖f z‖₊ * ‖S.θ z‖₊ ^ m) μ ∧
        Line.Unit σ 0 μ {x ∈ Z ×ˢ region P R | ν.ω x.1 x.2 ≤ C * ‖f x.2‖₊} := by
  have l0 := ell_pos; have l1 := one_lt_ell.le
  obtain ⟨b, B⟩ : ∃ b : ℕ, ∀ z, ‖S.θ z‖₊ ≤ ℓ ^ b * p.ω z ^ 2 := by
    obtain ⟨C, h⟩ := (eventually_le_mul S.unit.1.nef.semiample ((p.ample.nef ⊥).pow 2).semiample (fun z => pow_pos (p.pos z) 2) S.near).exists
    refine (eventually_le_ell_pow C).exists.imp fun b l z => ?_
    by_cases m : z ∈ region P S.near
    exacts [by grw [h z m, l]; rfl, by grw [← S.small z m, ← l1]; simp]
  filter_upwards [Picard.exists_unit (σ := σ) (H := H) (p := p) S.near (b + 1), eventually_ge_atTop S.far] with R' h far Z ν f C s k l
  filter_upwards [S.exists_isPatch (s.mono (S.near_le.trans far)) k.nefOn.semiOn fun g a z b => l g a z (region_mono far b), eventually_gt_atTop 0,
    eventually_le_ell_pow C, eventually_le_ell_pow (ℓ * C)] with m ⟨μ, q, _⟩ m0 c c'
  have e g z : (ν + m • (.const P Γ H (b + 1 : ℕ) + .polar H p) + .const P Γ H (-1) + m • .polar H p).ω g z =
      (ℓ ^ (b + 1)) ^ m * (ν.ω g z * (p.ω z ^ 2) ^ m / ℓ) := by
    simp only [Line.add_ω, Line.nsmul_ω, Line.polar_ω, Line.const_ω, zpow_natCast, zpow_neg_one]; ring
  rw [← le_div_iff₀' l0] at c'
  rw [inv_pow] at h
  refine ⟨μ, q, (h m m0 (ν + m • (.const P Γ H (b + 1 : ℕ) + .polar H p) + .const P Γ H (-1)) _ μ rfl ?_ (fun g z => ?_) Z _ s.bounded subset_closure
    s.measurable (s.mono (S.near_le.trans far)).alone _ (k.mul (S.unit.1.pow m)) (fun g x z y => ?_) (fun g x z y n => ?_)
    fun g x z y => by simp [q.near g x z y]).mono fun x ⟨a, l⟩ => ⟨⟨a.1, region_mono S.le a.2⟩, ?_⟩⟩
  · ext; simp [q.factor, two_mul, pow_add, mul_assoc]
  · rw [e, inv_pow, inv_mul_cancel_left₀ (by positivity), mul_div_cancel₀ _ l0.ne']; simpa [pow_mul] using IsPatch.zero.le q le_rfl (by simp) g z
  · grw [e, nnnorm_mul, nnnorm_pow, l g x z (region_mono (S.near_le.trans far) y), B z, c']; exact le_of_eq (by ring)
  · grw [e, inv_pow, inv_mul_cancel_left₀ (by positivity), nnnorm_mul, nnnorm_pow, l g x z y, ← S.small z n, c']; exact le_of_eq (by ring)
  · simp [S.eq_of_le q a.1 a.2 c l]

variable (p 𝓛) in
structure Closed : Prop where
  polar : .polar H p ∈ 𝓛
  below {ν μ : Line P Γ H} : ν.Below μ → ν ∈ 𝓛 → μ ∈ 𝓛
  positive {μ : Line P Γ H} : μ ∈ 𝓛 → ∃ π ∈ 𝓛, π.factor = μ.factor ∧ ∀ g z, 0 < π.ω g z

theorem Closed.exists_unit (cl : Closed 𝓛 p) (y : Y ⊆ region P R) : ∀ᶠ R' in atTop, ∀ {Z : Set H} {B : Type} [CommRing B] {φ : Line P Γ H → B} {μ ν β f C},
    Small P Γ R' Z → Obeys σ 𝓛 (Z ×ˢ Y) φ → μ ∈ 𝓛 → ν ∈ 𝓛 → Line.factor β = μ.factor → IsFn ⊥ (f : P → Cl) → (∀ g ∈ Z, ∀ z ∈ region P R', ‖f z‖₊ ≤ C * β.ω g z) →
      (∀ g ∈ Z, ∀ z ∈ Y, ‖f z‖₊ * ν.ω g z ≤ μ.ω g z ∧ β.ω g z * ν.ω g z ≤ C * μ.ω g z ∧ (‖f z‖₊ * ν.ω g z = μ.ω g z → β.ω g z ≤ C * ‖f z‖₊)) →
        ∃ ξ ∈ 𝓛, φ ξ = φ μ ∧ ν.Unit σ ξ {x ∈ Z ×ˢ Y | ‖f x.2‖₊ * ν.ω x.1 x.2 = μ.ω x.1 x.2} := by
  obtain ⟨S⟩ : Nonempty (SemiampleCutoffUnit p R) := inferInstance
  filter_upwards [S.exists_unit σ H] with R' h Z B _ φ μ ν β f C s o a b e fn big k
  obtain ⟨π, pm, pe, pos⟩ := cl.positive b
  have one := steps_fn (H := H) (IsUnitFn.one (P := P)).1
  obtain ⟨D, lo, hi⟩ := ((one.le (steps π) pos s.bounded R').and ((steps π).le one (by simp) s.bounded R)).exists
  obtain ⟨m, c, d, ⟨κ, q, u⟩, κ', q', u'⟩ :=
    ((eventually_le_ell_pow C).and ((eventually_le_ell_pow D).and ((h s fn big).and (h s IsUnitFn.one.1 lo)))).exists
  have mem := cl.below q'.below (add_mem pm (nsmul_mem cl.polar _))
  have fac : (μ + κ').factor = (ν + κ).factor := by ext; simp [q.factor, q'.factor, pe, e, mul_left_comm]
  have flat g (a : g ∈ Z) z (b : z ∈ Y) : κ'.ω g z = ‖S.θ z‖₊ ^ m := by simpa using S.eq_of_le q' a (y b) d (hi g a z (y b))
  have le g (a : g ∈ Z) z (b : z ∈ Y) : (ν + κ).ω g z ≤ (μ + κ').ω g z := by
    simp only [Line.add_ω, flat g a z b, q.near g a z (region_mono S.le (y b)), mul_max, sup_le_iff, ← mul_assoc, Line.nsmul_ω, Line.polar_ω]
    simp only [mul_comm (ν.ω g z)]
    exact ⟨by grw [(k g a z b).2.1, ← S.le_pow (y b) c, mul_comm C, mul_assoc], by grw [(k g a z b).1]⟩
  have sup : (μ + κ').sup (ν + κ) fac ∈ 𝓛 := cl.below (ν := μ + κ') (.of_le rfl fun _ _ => le_sup_left) (add_mem a mem)
  refine ⟨_, sup, ?_, ?_⟩
  · rw [o.eq (add_mem a mem) sup (.mono (.of_le rfl fun _ _ => le_sup_left) fun x m => (sup_eq_left.2 (le _ m.1 _ m.2)).symm), o.add a mem,
      o.eq_zero mem (u'.mono fun x m => ⟨⟨m.1, y m.2⟩, hi _ m.1 _ (y m.2)⟩), add_zero]
  replace u := u.shift ν; rw [zero_add, add_comm] at u
  refine (u.trans (.of_le (μ := (μ + κ').sup (ν + κ) fac) fac.symm fun _ _ => le_sup_right)).mono fun (g, z) ⟨⟨a, b⟩, e⟩ => ?_
  have l := (k g a z b).2.2 e
  refine ⟨⟨⟨a, y b⟩, l⟩, (sup_eq_right.2 (le_of_eq ?_)).symm⟩
  simp only [Line.add_ω, flat g a z b, S.eq_of_le q a (y b) c l] at e ⊢; rw [← e]; ring

theorem Closed.fine_unit (cl : Closed 𝓛 p) (d : Domain ⊥ Y) (a : μ ∈ 𝓛) (b : ν ∈ 𝓛) (fn : IsFn ⊥ f) (kind : (∀ g z, 0 < ν.ω g z) ∨ IsUnitFn f) :
    ∀ᶠ Z in fine H, MeasurableSet Z → IsCompact (closure Z) → Z.Nonempty → (∀ g ∈ Z, ∀ z ∈ Y, ‖f z‖₊ * ν.ω g z ≤ μ.ω g z) →
      ∀ {B : Type} [CommRing B] (φ : Line P Γ H → B), Obeys σ 𝓛 (Z ×ˢ Y) φ →
        ∃ ξ ∈ 𝓛, φ ξ = φ μ ∧ ν.Unit σ ξ {x ∈ Z ×ˢ Y | ‖f x.2‖₊ * ν.ω x.1 x.2 = μ.ω x.1 x.2} := by
  obtain ⟨R, y⟩ : ∃ R, Y ⊆ region P R := d.imp fun _ ⟨_, _, e⟩ => e ▸ sep_subset ..
  obtain ⟨R', h, le⟩ := ((cl.exists_unit (σ := σ) y).and (eventually_ge_atTop R)).exists
  filter_upwards [Bundles.fine_alone P Γ H R', (μ.step R').fine] with Z alone same m c ⟨g₀, m₀⟩ l B _ φ o
  obtain pos | u := kind
  · obtain ⟨C, lo⟩ := ((steps (0 : Line P Γ H)).le (steps ν) pos c R).exists
    obtain ⟨q, fq, eq, D, big⟩ := exists_multiplier (C := C) d (y.trans (region_mono le)) (μ.nef g₀) fn fun z b => by
      grw [← l g₀ m₀ z b, mul_left_comm, ← lo g₀ m₀ z (y b)]; simp
    obtain ⟨C, hi, ge⟩ := (((steps ν).le (steps (0 : Line P Γ H)) (by simp) c R).and (eventually_ge_atTop D)).exists
    refine (h (β := μ) (C := C) ⟨m, c, alone⟩ o a b rfl fq (fun g x z r => ?_) fun g x z r => ?_).imp fun _ h =>
      ⟨h.1, h.2.1, h.2.2.mono fun x m => ⟨m.1, eq _ m.1.2 ▸ m.2⟩⟩
    · grw [big z r, ge, show μ.ω g₀ z = _ from congrFun (same g₀ m₀ g x) ⟨z, r⟩]
    have hi : ν.ω g z ≤ C := by simpa using hi g x z (y r)
    rw [eq z r]; exact ⟨l g x z r, by grw [hi, mul_comm], fun e => by grw [← e, hi, mul_comm]⟩
  obtain ⟨π, -, pe, pos⟩ := cl.positive a
  obtain ⟨C, lo, hi⟩ := (((steps_fn fn).le (steps π) pos c R').and ((steps π).le (steps_fn fn) (by simp [u.ne_zero]) c R)).exists
  exact h ⟨m, c, alone⟩ o a b pe fn lo fun g x z r => ⟨l g x z r, by grw [hi g x z (y r), mul_assoc, l g x z r], fun _ => hi g x z (y r)⟩

theorem Closed.relation (cl : Closed 𝓛 p) (d : Domain ⊥ Y) {n} {μ ν : Fin n → Line P Γ H} {f : Fin n → P → Cl} (a : ∀ i, μ i ∈ 𝓛) (b : ∀ i, ν i ∈ 𝓛)
    (fn : ∀ i, IsFn ⊥ (f i)) (kind : ∀ i, (∀ g z, 0 < (ν i).ω g z) ∨ IsUnitFn (f i)) : ∀ᶠ Z in fine H, MeasurableSet Z → IsCompact (closure Z) →
      (∀ g ∈ Z, ∀ z ∈ Y, (∀ i, ‖f i z‖₊ * (ν i).ω g z ≤ (μ i).ω g z) ∧ ∃ i, ‖f i z‖₊ * (ν i).ω g z = (μ i).ω g z) →
        ∀ {B : Type} [CommRing B] (φ : Line P Γ H → B), Obeys σ 𝓛 (Z ×ˢ Y) φ → ∏ i, (φ (μ i) - φ (ν i)) = 0 := by
  filter_upwards [eventually_all.2 fun i => cl.fine_unit (σ := σ) d (a i) (b i) (fn i) (kind i)] with Z h m c e B _ φ o
  obtain rfl | ne := Z.eq_empty_or_nonempty
  · exact eq_zero_of_zero_eq_one (o.cover (ν := ![]) (μ := ![]) (U := ![]) (by simp) (by simp) (by simp) (by simp)).symm _
  choose ξ mem eq u using fun i => h i m c ne (fun g a z b => (e g a z b).1 i) φ o
  simpa only [eq] using o.cover b mem u fun x m => mem_iUnion.2 ((e _ m.1 _ m.2).2.imp fun _ k => ⟨m, k⟩)

end SteinbergRankThree.Picard.Relations
