import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.CellDensity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.AllCovers.DensityMean
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.AllCovers.EvenModule

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)
open Transport (Dom IsAmple)
open Period (Profile IsDenseProfileMonoid Window)
variable {P P' A' F K : Type} [OpField F] [Divisors P] [Divisors P'] [Ring A'] [Ring K] [Algebra ℚ K] [BigLength K] {d d' : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} {J : Site ↪ Site} {a b h o Φ z z' : Deg H} {e ε l l' : ℝ} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {near} {Z ρ}
  {F' : Tests.Filtration (convex P') d' A'} {w w' : P' → ℝ} {O : Finer.Over (Y.all.deg H)} {V : GrMod O.deg (GenericFibreTheory.Rational.Spaces K)} {y y' : Deg H}
  {Q : Subquotient L J near} {α : Acts F' w w' O (Y.all.cox H) y y'} {φ : O.B' →+* ℕ → Y.flat.Fn} {A : Language.Rich (O.axes (Y.all.axes H))}
local notation "𝐭" => twists Φ z z'
local notation "𝐍" => rowCount d (Summit.Generic.reach d)
variable {k ι ι' : Type} [Field k] [NumberField k] {W : GaussianFoundations.Flow} {𝓑 : Period.Boxes k W ι'} {𝒯} {𝓡} {ψ : W → ℝ} {U : Set O.B'} {m : ι → ℕ} {u : ℝ × ℝ} {s : ℝ}
  (C : Finer.Cover K α A 𝓡 𝓑 𝒯) (D : Summit.Generic.Scale ι (Y.all.rich H))
variable {C D} {j : ι'} (f : Q.Feeds z z' l l' α φ) (mod : Q.IsModule O φ V) (t : Q.IsTrue a o T Z ρ) (slant : Slant X Φ.1 z.1 z'.1 e) (legs : AreLegs z z' T) (inside : IsInside (b - a))
  (nef : ∀ {g}, g ∈ A.nef ↔ IsConvex g.1) (levels : AreLevels h Φ z z' l' ψ m u s C D j)
include f levels
include slant nef
variable (corner : ∀ p, w p = 0 → 0 < w' p → zeros C.Ω p = 0)
include mod t legs inside corner
set_option quotPrecheck false in
local notation "𝕋" => Tests.Cox.sheaves (Y.all.cox H) (Y.all.rich H).regular K

omit mod t legs inside corner in
theorem AreLevels.rows_at {i} (l₁ : u.1 ≤ s * m i) (l₂ : 2 * u.2 ≤ s * m i) : ∀ᶠ p : ℕ in atTop, ∀ c ∈ allRows y y' (D.h i) (D.κ i) 𝐍 p (m i * ((∫ y, ψ y) + 1)),
    (∃ k ≤ twistCount d, ∃ u, Fits (twistCount d) (s * m i) (4 * p * l) u ∧ k • h + 𝐭 u = c) ∧ c ∈ A.nef ∧ twistCount d • (h + (s * m i) • 𝐭 1 + (4 * p * l) • z) - c ∈ A.nef := by
  obtain ⟨⟨l0, l1⟩, -, s0, slow⟩ := And.intro f.legs.1 (levels.bounds f)
  unfold twistCount; generalize 𝐍 = N
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const l0).eventually_ge_atTop (s * m i)]
  rintro p l₃ _ ⟨c, o, ⟨x, t⟩, ⟨⟨x0 : 0 ≤ x, t0 : 0 ≤ t⟩, x1, t1⟩, rfl⟩
  obtain ⟨k, le, v, ⟨⟨v₁ : 0 ≤ v.1, v₂ : 0 ≤ v.2⟩, v₃, v₄⟩, rfl⟩ := levels.row o
  dsimp only at x1 t1 ⊢
  replace t1 : t * l' ≤ s * m i := by grw [t1, ← slow]; linarith only
  have M0 : 0 ≤ s * m i := by positivity
  generalize s * m i = M at *
  replace x1 := mul_le_mul_of_nonneg_right x1 l0.le; have k1 : k * M ≤ 2 * N * M := by gcongr; exact mod_cast le
  have : 0 ≤ k * M ∧ 0 ≤ x * l ∧ 0 ≤ t * l' ∧ 0 ≤ N * (N + 1) * M ∧ 0 ≤ N * (N + 1) * (p * l) := by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  have := mul_le_mul_of_nonneg_left l₃ N.cast_nonneg
  have pos : 0 ≤ ((k + 1) * M, (k + 1) * M - v.1 + x * l, (k + 1) * M - v.2 + t * l') := by refine ⟨?_, ?_, ?_⟩ <;> dsimp <;> linarith
  refine ⟨⟨k + 1, by omega, _, ⟨pos, le_trans (by dsimp; linarith) (mul_le_mul_of_nonneg_right (b := 2) (by norm_cast; omega) pos.2.2), ?_, ?_⟩, ?_⟩,
    Set.mem_of_eq_of_mem ?_ (add_mem (nsmul_mem levels.ample.nef (k + 1)) (nef.2 (slant.isConvex pos))), Set.mem_of_eq_of_mem ?_
      (add_mem (A.nef.smul_mem (r := (4 * N * (N + 1) + 2 * N + 6 : ℝ) - (k + 1)) (sub_nonneg.2 (by norm_cast; omega)) levels.ample.nef) (nef.2 (slant.isConvex
        (u := (4 * N * (N + 1) + 2 * N + 6 : ℝ) • (M, M + 4 * p * l, M) - ((k + 1) * M, (k + 1) * M - v.1 + x * l, (k + 1) * M - v.2 + t * l')) (by
          refine ⟨?_, ?_, ?_⟩ <;> dsimp <;> linarith))))⟩
  iterate 2 push_cast; linarith
  all_goals rw [f.plane_eq (Φ := Φ)]; ext; simp [twists]; ring

omit corner in
set_option maxHeartbeats 800000 in
theorem AreLevels.areEven (N) (pos : 0 < ε) : ∀ᶠ i in D.𝒰,
    ∀ {k ι' : Type} [Field k] [NumberField k] {W} {𝓑 : Period.Boxes k W ι'} {𝒯} {C : Finer.Cover K α A 𝓡 𝓑 𝒯} {ψ j}, AreLevels h Φ z z' l' ψ m u s C D j →
    (∀ p, w p = 0 → 0 < w' p → zeros C.Ω p = 0) → ∀ ⦃δ E⦄, C.IsUnder ψ δ E → ∀ c ∈ baseRows (D.h i) (D.κ i) N,
    IsEven (α.form E ^ m i) (α.form (C.fibre j)) ((GrMod.twistF O.deg _ (b + o)).obj V) c y y' (ε * m i) (O.cox (Y.all.cox H)).form := by
  filter_upwards [(levels.tendsto f).eventually_ge_atTop (u.1 + 1), (levels.tendsto f).eventually_ge_atTop (3 * (u.2 + 1)), (Set.finite_Ioc 0 ⌊s / l'⌋₊).eventually_all.2 fun κ o =>
    (levels.top.const_mul_atTop' o.1).eventually ((Set.finite_Iic (2 * N)).eventually_all.2 fun k _ => f.eventually_areEven mod t slant legs (b := b + (k + 1) • h)
      (sub_add_eq_add_sub b a _ ▸ inside.add (nef.1 (nsmul_mem levels.ample.nef (k + 1)))) 3 (div_pos pos (Nat.cast_pos.2 o.1)))]
  intro i l₁ l₂ even _ _ _ _ W 𝓑 𝒯 C ψ j levels corner δ E under c mem
  obtain ⟨l1, ψ0, s0, -⟩ := And.intro f.legs.1.2 (levels.bounds f)
  have large := levels.large; have ceil := Nat.le_ceil ((4 * d' + 3) * ((∫ y, ψ y) + 1))
  generalize ⌈(4 * d' + 3) * ((∫ y, ψ y) + 1)⌉₊ = κ at large ceil
  have κ0 : 0 < κ := Nat.cast_pos.1 (ceil.trans_lt' (by positivity))
  replace even (k le) := even κ ⟨κ0, Nat.le_floor ((le_div_iff₀ l1).2 (by linarith))⟩ k le _ ⟨C.deg j, funext fun p => (eq_or_ne (w p) 0).elim
      (fun z => by simpa [z] using zeros_nonneg _ p) fun z => by simpa [C.sharp j p z] using (α.nef (g := (1, 0)) ⟨zero_le_one, le_rfl⟩).2 p⟩
  obtain ⟨k, le, v, ⟨-, v₁, v₂⟩, rfl⟩ := levels.row mem
  replace large := mul_le_mul_of_nonneg_right large (m i).cast_nonneg; have : 0 ≤ k * (s * m i) := by positivity
  apply IsEven.twist
  convert even k le ((k + 1) * (s * m i) - v.2 - κ * m i * l' - 1) (by push_cast; linarith) ((k + 1) * (s * m i)) ⟨by positivity, by push_cast; linarith⟩
    ((k + 1) * (s * m i) - v.1) (by linarith) (m i • E) (by grw [map_nsmul, Prod.smul_snd, nsmul_eq_mul, under.2.choose_spec.2.1, Nat.cast_mul, ← ceil]; linarith only)
      fun p x y => let ⟨_, l⟩ := nsmul_mem under.1 (m i); le_antisymm (by simpa only [corner p x y, mul_zero, smul_zero] using l p x) (zeros_nonneg _ p) using 1
  exacts [(AddChar.map_nsmul_eq_pow ..).symm, by ext; simp [twists]; ring, by push_cast; field_simp]

omit corner in
set_option maxHeartbeats 1600000 in
theorem AreLevels.exists_roundingsTo [Summit.Generic.HasStandard (Y.all.axes H)] (small : e ≤ 2) (ties : ∀ ρ ∈ 𝓡, φ ρ.x = 0 ∧ Dom A ((roundCount d (twistCount d) : ℝ)⁻¹ • h) ρ.g) {x I I'}
    (div : Lat.Divides Y x h (d • h.1)) (flaws : ∀ n ≤ roundingFlawIndex d (twistCount d), ρ x h (b + n • h) ≤ I) (I0 : 0 ≤ I) (lt : I < I') :
    letI M := (GrMod.twistF O.deg _ (b + o)).obj V; letI η := flawCostConstant d (twistCount d) * I' * (4 * l * s)
    ∃ μ > 0, ∃ (ν : _) (E : ι → ℕ → (O.axes (Y.all.axes H)).Mod K), Tendsto ν (𝓝[>] 0) (𝓝 0) ∧ (∀ δ, δ ≤ ν δ) ∧
    (∀ᶠ i in D.𝒰, ∀ᶠ p : ℕ in atTop, IsLight A 𝓡 (sections α) (D.h i + (4 * p) • y) (μ * (m i * p)) (E i p) ν ∧
      Rounds (roundingRows h Φ z z' A (s * m i) (4 * p * l)) M (E i p) (η * (m i * p))) ∧
    ∀ ⦃r ω ε⦄, 0 < r → 0 < ε → Robustness.Ranks.IsModulus D.𝒰 ω → (∀ i, ∀ θ ∈ Set.Icc 0 1, ν θ * (boxSumConstantCost d * r * μ) ≤ ω i θ) → ∀ᶠ i in D.𝒰,
    ∀ {R₀ : Type} [Ring R₀] [Algebra ℚ R₀] [BigLength R₀] {V₀} {Q₀ : (Y.all.axes H).Mod R₀}, IsRead (D.κ i) (D.h i) (ω i) V₀ Q₀ (boxSumErrorCostConstant d (Summit.Generic.reach d) * (r * η)) →
    ∃ 𝓕, ∃ γ > 0, ∀ {k ι' : Type} [Field k] [NumberField k] {W} {𝓑 : Period.Boxes k W ι'} {𝒯} {C : Finer.Cover K α A 𝓡 𝓑 𝒯} {ψ j}, AreLevels h Φ z z' l' ψ m u s C D j →
    (∀ p, w p = 0 → 0 < w' p → zeros C.Ω p = 0) → C.Suits ψ (m i) 𝐍 (D.κ i) (D.h i) (sections α) j →
    letI Z := (Y.all.cox H).ord (C.spot (𝓑.prime j)).leg ⊓ (Y.all.cox H).ord (C.spot (𝓑.prime j)).leg'
    ∀ {mean}, C.TilesTo M (Summit.Generic.window (D.κ i) (D.h i) (Summit.Generic.reach d)) r ψ (m i) V₀ mean 𝓕 γ → ∀ {a δ ξ σ}, Window ξ σ ψ → (𝕋).IsTest ((𝕋).LiesOn Z) a δ →
    (∀ Q : (Y.all.axes H).Mod K, (D.κ i).Has (D.h i) Q → (𝕋).LiesOn Z (Tests.Cox.ob Q) → D.t Q = δ (Tests.Cox.ob Q)) →
    ∃ c > 0, ∀ᶠ p in atTop, ∀ (tied : ∀ ρ ∈ 𝓡, Annihilates₂ ρ (Tests.Cox.ob (E i p))) ⦃g⦄, Continuous g →
      (∀ φ ∈ 𝒯, Window ξ σ φ → (C.system tied).Has (Y.all.rich H).regular j φ δ (∫ y, φ y * g y)) → (∀ y, |W.pos y - σ| < ξ → |g y| ≤ c) ∧
        |c * mean (c⁻¹ • g) - D.t Q₀| ≤ Summit.Generic.Scale.slack d * (boxSumErrorCostConstant d (Summit.Generic.reach d) * (r * η)) + 3 * ε := by
  obtain ⟨l0, -, s0, -⟩ := And.intro f.legs.1.1 (levels.bounds f)
  have two : 2 ≤ twistCount d := by unfold twistCount; omega
  have one : (1 : ℝ) ≤ twistCount d * 1 := by norm_cast; omega
  have := flawCostConstant_pos (d := d) (twistCount d); have := I0.trans_lt lt
  obtain ⟨μ, μ0, ν, lim, le, round⟩ := f.exists_rounds mod t slant legs nef levels.suits.exists.choose_spec.moves.some levels.ample inside (v := 1) ⟨zero_le_one, one, one, one⟩ one_pos
    ⟨two, small.trans (mod_cast two)⟩ div flaws I0 lt
  let good (i) (p : ℕ) (E : (O.axes (Y.all.axes H)).Mod K) := IsLight A 𝓡 (sections α) (D.h i + (4 * p) • y) (μ * (4 * l * s) * (m i * p)) E ν ∧
    Rounds (roundingRows h Φ z z' A (s * m i) (4 * p * l)) ((GrMod.twistF O.deg _ (b + o)).obj V) E (flawCostConstant d (twistCount d) * I' * (4 * l * s) * (m i * p))
  have := (CategoryTheory.Limits.HasZeroObject.zero (C := (O.axes (Y.all.axes H)).Mod K)).nonempty
  have all : ∀ᶠ i in D.𝒰, ∀ᶠ p in atTop, good i p (Classical.epsilon (good i p)) := by
    filter_upwards [(levels.tendsto f).eventually round] with i round
    filter_upwards [((tendsto_natCast_atTop_atTop.const_mul_atTop four_pos).atTop_mul_const l0).eventually round] with p round
    exact Classical.epsilon_spec <| (round (roundingRows h Φ z z' A (s * m i) (4 * p * l)) 𝓡 (fun _ => id) ties).imp fun _ k =>
      ⟨by convert k.1 using 1; exacts [by rw [levels.degree, f.legs.2.1]; ext; simp; ring, by ring], by convert k.2 using 1; ring⟩
  refine ⟨_, by positivity, ν, _, lim, le, all, fun r ω ε r0 pos modulus under => ?_⟩
  filter_upwards [all, (levels.tendsto f).eventually_ge_atTop u.1, (levels.tendsto f).eventually_ge_atTop (2 * u.2), levels.suits,
    levels.areEven (ε := r * (flawCostConstant d (twistCount d) * I' * (4 * l * s)) / r / (16 * 𝐍 * (𝐍 + 1) + 18)) f mod t slant legs inside nef 𝐍 (by positivity),
    eventually_meanTo (α := α) (A := A) (𝓡 := 𝓡) (M := (GrMod.twistF O.deg _ (b + o)).obj V) (η := r * (flawCostConstant d (twistCount d) * I' * (4 * l * s))) (Y.all.rich H).regular D modulus pos
      (by positivity) (by positivity) r0 under lim] with i all l₁ l₂ suits even main R₀ _ _ _ V₀ Q₀ read
  obtain ⟨𝓕, γ, γ0, main⟩ := main suits.ample read
  refine ⟨𝓕, γ, γ0, ?_⟩
  intro _ _ _ _ W 𝓑 𝒯 C ψ j levels corner suits mean tiles a δ ξ σ window test same
  have rows := levels.rows_at f slant nef l₁ l₂; replace even := even levels corner
  obtain ⟨B, bound⟩ := C.exists_bound (Y.all.rich H).regular j suits.ample
  obtain ⟨c, c0, big⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (a * B * (μ * (4 * l * s) * m i)))).exists
  refine ⟨c, c0, ?_⟩
  filter_upwards [all, rows, eventually_gt_atTop 0, main C suits (levels.unit i ▸ Set.finite_singleton _) (by simpa only [div_mul_eq_mul_div _ (_ + 18 : ℝ)] using even)
    (fun ρ k => mod.ends (ties ρ k).1 _) tiles test same c c0] with p ⟨light, rounds⟩ rows p0 main tied g cont has
  replace rounds : Rounds _ _ _ _ := ⟨rounds.1.mono rows le_rfl, fun c k => rounds.2 c (rows c k)⟩
  have abs (φ o) (w : Window ξ σ φ) := (bound (mul_assoc _ (m i : ℝ) p ▸ light) p0 test (has φ o w)).trans (mul_le_mul_of_nonneg_right big (MeasureTheory.integral_nonneg w.1.1))
  have key (y) (near) : |g y| ≤ c := abs_le'.2 ⟨le_of_integrals C.supply cont (fun φ m w => le_of_abs_le (abs φ m w)) near,
    le_of_integrals C.supply cont.neg (fun φ m w => by simpa [MeasureTheory.integral_neg] using (abs_le'.1 (abs φ m w)).2) near⟩
  exact ⟨key, main light (by rwa [mul_div_cancel_left₀ _ r0.ne']) cont (fun y m => key y (window.near m)) fun φ m l =>
    has φ m ⟨C.supply.profile m, fun n => window.near fun z => n (((l _).trans_eq z).antisymm ((C.supply.profile m).1 _))⟩⟩

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
