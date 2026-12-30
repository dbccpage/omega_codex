import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Descent.TwistedImages
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.OrdinaryComplexes.Pencil

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits Real Set Filter RamanujanBound RamanujanBound.Slicing ZeroObject FormsAsCovers.Rate.Fast
open RamanujanBound.Descent hiding Pencil

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {P : Pencil D} {E N M O T X : D} {φ ψ γ a c ω B η m κ : ℝ} {k n K J : ℕ} {τ : D → ℝ} {g : Cost D}

variable (σ) in
theorem cuts_cone (v : T ⟶ N) (φ) : σ.Cuts φ (cone (σ.loMap φ v)) (cone (σ.loι φ T ≫ v)) (σ.hi φ N) :=
  ⟨(ext_comp (σ.loMap_ι φ v)).iso₃ (σ.isTri φ N).coneIso, (ext_cone _).below₃ (σ.below_lo φ T) (σ.below_lo φ N), σ.above_hi φ N⟩

theorem ext_fst (u : O ⟶ X ⊞ X) : IsExt X (cone u) (cone (u ≫ biprod.fst)) :=
  .of_rot ((ext_comp rfl).iso₃ ((IsTri.biprod X X).of_iso (f' := biprod.inr) (g' := biprod.fst) (.refl _) (biprod.braiding X X) (.refl _)
    (by ext <;> simp)).coneIso')

theorem exists_ends (t : P.Gentle σ) (u : O ⟶ X ⊞ X) (l : ψ ≤ φ) {ι : Type} [Fintype ι] (β : ι → (T ⟶ O)) {ν : ι → _} (nat : ∀ i, Shear.Natural (P.T k) (ν i)) :
    ∃ F Q A, σ.below φ F ∧ IsExt F (X ⊞ X) Q ∧ IsExt (σ.hi ψ X) A (cone (σ.loMap φ (u ≫ biprod.fst))) ∧ IsExt A Q (σ.hi φ X) ∧
      low σ φ (σ.hi (φ - π / 2) (P.tw k Q)) ≤ 2 * σ.mass (cone (σ.loMap φ (∑ i, β i ≫ u ≫ ν i _))) := by
  obtain ⟨Q, t₁, t₂⟩ := (σ.isExt ψ X).assoc (ext_fst (σ.loι φ O ≫ u))
  obtain ⟨F, t₃, t₄⟩ := (ext_cone (σ.loι φ O ≫ u)).assoc' t₁
  rw [Category.assoc] at t₂
  obtain ⟨A, t₅, t₆⟩ := t₂.assoc' (cuts_cone σ (u ≫ biprod.fst) φ).isExt
  refine ⟨F, Q, A, t₃.below₂ (σ.below_lo ..) ((σ.below_lo ..).mono l), t₄, t₅, t₆, ?_⟩
  have e : (∑ i, σ.loMap φ (β i) ≫ ν i _) ≫ (P.T k).map (σ.loι φ O ≫ u) = σ.loι φ T ≫ ∑ i, β i ≫ u ≫ ν i _ := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, ← nat i]; simp
  have s := cuts_cone σ (∑ i, β i ≫ u ≫ ν i _) φ
  obtain ⟨K, a, b⟩ := ((ext_comp e).iso₃ (coneMap ..)).assoc' (t₁.map (P.T k))
  obtain ⟨K', a', b'⟩ := b.assoc' (σ.isExt (φ - π / 2) _)
  have lo : σ.below φ K' := a'.below₂ (a.below₂ ((ext_cone _).below₃ (σ.below_lo φ T) (t.below_tw k (σ.below_lo φ O)))
    (t.below_tw k ((σ.below_lo ..).mono l))) (σ.below_lo (φ - π / 2) _).mono
  have h := σ.mass_hi_ext (b'.lo_of_below lo).1.rot (w := π / 2) (a := φ - π) (b := φ - π / 2) ⟨by angles, by angles⟩
  rw [cos_pi_div_two, σ.mass_hi_eq_zero.2 (lo.shift 1), σ.mass_iso ((σ.above_hi (φ - π / 2) _).lo φ).hiIso] at h
  grw [σ.mass_hi_le (φ - π), σ.mass_iso s.loIso] at h
  unfold low; linarith

theorem descend_slice (t : P.Gentle σ) (next : OnCones σ X τ g a) (fib : Fibred σ P X (X ⊞ X) τ g n B (144 * (n * γ))) (B0 : 0 ≤ B) (ω0 : 0 < c ^ 12 * ω)
    (narrow : σ.Between (-(π / 12)) (π / 12) X) (iX : Light σ g c ω 0 X) (good : ∀ y ≤ n, IsPart σ X (P.tw y (X ⊞ X)) ∧ Light σ g c ω 1 (P.tw y (X ⊞ X)))
    (small : |φ| ≤ π / 12) {α} (α0 : 0 ≤ α) (α1 : α ≤ 1) (hφ : φ = ψ + α) (v : P.vert σ (X ⊞ X) < γ) (K2 : 2 ≤ K) (hn : n = K * (2 ^ (J + 1) * 1))
    (hk : 2 * k ≤ n) (slow : ∀ E, 3 * (K * (K + 1)) * P.vert σ E ≤ σ.mass E) (mass : σ.mass X ≤ m) (η1 : 146 * η ≤ m) (fine : 2 * m ≤ K * η)
    (slack : 10 ^ 8 * ((J + 1) * K * (n * γ)) ≤ η) (u : O ⟶ X ⊞ X) {ι : Type} [Fintype ι] (β : ι → (T ⟶ O)) {ν : ι → _} (nat : ∀ i, Shear.Natural (P.T k) (ν i))
    (graph : σ.mass (cone (σ.loMap φ (u ≫ biprod.fst))) ≤ η) (spans : σ.mass (cone (σ.loMap φ (∑ i, β i ≫ u ≫ ν i _))) ≤ η)
    {x : X ⊞ X ⟶ P.tw k (X ⊞ X)} {x' : X ⊞ X ⟶ P.tw n (X ⊞ X)} (hx : σ.mass (cone (σ.loMap φ x)) ≤ η) (hx' : σ.mass (cone (σ.loMap φ x')) ≤ η) :
    τ (σ.slice ψ φ X) ≤ B * (21 * σ.mass (σ.slice ψ φ X) + 3066 * η) + a * (2000 * (α * σ.mass (σ.slice ψ φ X)) + 10 ^ 6 * η) + 3 * ((J + 1) * K + 1) * (c ^ 12 * ω) := by
  obtain ⟨_, _⟩ := abs_le.1 small
  have := pi_gt_three
  have l : ψ ≤ φ := by linarith
  have η0 := (σ.mass_nonneg _).trans graph
  obtain ⟨F, Q, A, bF, tF, tA, tQ, last⟩ := exists_ends t u l β nat
  obtain ⟨Z, h⟩ := exists_images t bF tF
  have pX : IsPart σ X X := ⟨.base, narrow.mono⟩
  have kn : k ≤ n := by omega
  obtain ⟨E, mE, τE, first⟩ : ∃ E, σ.mass E ≤ 145 * η ∧ |τ E| ≤ a * (145 * η) + c ^ 12 * ω ∧
      ∀ {ζ : D → ℝ}, TriAdditive ζ → ζ (P.tw (0 : ℕ) (Z 0)) = 2 * ζ (σ.lo φ X) - ζ (σ.slice ψ φ X) - ζ E := by
    obtain ⟨H, s, hi, ⟨e⟩⟩ := h.quot 0
    replace s := s.map (P.T (0 : ℕ))
    have tH := (tQ.hi_of_above (θ := φ - π / 2) (σ.above_hi φ X).mono).1.of_iso (.refl _) ((σ.hiFunctor _).mapIso (P.zero Q).symm ≪≫ e) (.refl _)
    obtain ⟨E, t₁, t₂⟩ := tA.assoc (σ.isExt (φ - π / 2) A).rot
    have mE : σ.mass E ≤ 145 * η := by
      have lo := low_ext σ tA (φ - π / 2) ψ
      grw [low_eq_zero (σ.above_hi ψ X) ψ le_rfl, low_le σ ψ, low] at lo
      linarith [σ.isNorm.le_add t₂, σ.isNorm.shift (σ.lo (φ - π / 2) A) 1]
    obtain ⟨p, i⟩ := good 0 n.zero_le
    refine ⟨E, mE, next.two (pX.hi ψ) ((p.quot s (h.below 0).mono hi.mono).sub tH
      ((tA.below₂ (pX.hi ψ).2.below (cuts_cone σ _ φ).below.mono).hi _) (pX.hi φ).2.above) t₁
      ((iX.hi ψ).right t₁ ((i.quot s (h.below 0) hi).left tH (iX.hi φ))) mE, fun {ζ} z => ?_⟩
    have : ζ (P.tw (0 : ℕ) (X ⊞ X)) = _ := (z.iso (P.zero _)).trans (z.biprod X X)
    rw [z s, z tH, z t₁] at this
    linarith [z (σ.isExt φ X), z (σ.cuts_hi l X).isExt]
  have ends (y : ℕ) (x : X ⊞ X ⟶ P.tw y (X ⊞ X)) : ∃ C, σ.Between (φ - π / 2) φ C ∧ IsExt (P.tw y (Z y)) (σ.lo φ (P.tw y (X ⊞ X))) C ∧
      σ.mass C = low σ φ (σ.hi (φ - π / 2) (P.tw y Q)) ∧
      ∀ {ζ : D → ℝ}, TriAdditive ζ → ζ (P.tw y (Z y)) = 2 * ζ (σ.lo φ X) + ζ (cone (σ.loMap φ x)) - ζ C := by
    obtain ⟨H, s, hi, ⟨e⟩⟩ := h.quot y
    replace s := ((s.map (P.T y)).lo_of_below (h.below y)).1
    exact ⟨_, hi.between_lo φ, s, σ.mass_iso ((σ.loFunctor φ).mapIso e.symm), fun z => by
      linarith [z s, z (ext_cone (σ.loMap φ x)), z.iso (σ.nonempty_lo_biprod φ X X).some, z.biprod (σ.lo φ X) (σ.lo φ X)]⟩
  obtain ⟨C, bC, tC, mC, middle⟩ := ends k x
  obtain ⟨C', bC', -, -, final⟩ := ends n x'
  replace mC : σ.mass C ≤ 2 * η := by linarith
  obtain ⟨p, i⟩ := good k kn
  have τC := next.two (h.part small good kn).1 (p.lo φ) tC ((h.part small good kn).2.right tC (i.lo φ)) mC
  have τx := next.two ((pX.sum pX).lo φ) (p.lo φ) (ext_cone (σ.loMap φ x)) (((iX.middle (.biprod X X) iX).lo φ).right (ext_cone _) (i.lo φ)) hx
  have pr θ E := abs_le.1 (abs_proj σ θ E)
  have ρ := σ.proj_additive φ
  have j := σ.proj_additive (φ - π / 2)
  have mS := (σ.mass_slice_le ψ φ X).trans mass
  have w0 := mul_nonneg α0 (σ.mass_nonneg (σ.slice ψ φ X))
  have w1 := mul_le_of_le_one_left (σ.mass_nonneg (σ.slice ψ φ X)) α1
  have main := h.test_le small good next fib B0 ω0 (η := α * σ.mass (σ.slice ψ φ X) + 146 * η) (μ := σ.mass (σ.slice ψ φ X) + 146 * η) v K2 hn hk
    (by linarith [first j, final j, σ.proj_nonneg (θ := φ - π / 2) bC'.mono, pr (φ - π / 2) E, pr (φ - π / 2) (cone (σ.loMap φ x')),
      proj_le_width (α := α) (φ := φ) (σ.between_slice ψ φ X).mono α0 (by linarith)])
    (by linarith [first ρ, final ρ, σ.proj_nonneg (θ := φ) bC'.mono, pr φ E, pr φ (cone (σ.loMap φ x')), pr φ (σ.slice ψ φ X)])
    (le_trans (by linarith) (fine.trans (by gcongr; linarith))) ?_
    (by linarith [middle ρ, final ρ, σ.proj_nonneg (θ := φ) bC'.mono, pr φ C, pr φ (cone (σ.loMap φ x')), pr φ (cone (σ.loMap φ x))]) (by linarith)
  · have := mul_le_mul_of_nonneg_left w1 B0
    rw [first next.additive, middle next.additive] at main
    linarith only [main, this, abs_le.1 τE, abs_le.1 τC, abs_le.1 τx, mul_nonneg next.nonneg η0]
  · obtain ⟨H, s, hi, -⟩ := h.quot 0
    have b := mass_le_two_mul (σ := σ) (θ := φ) ⟨(s.map (P.T (0 : ℕ))).above₁ ((narrow.biprod narrow).of_iso (P.zero _).symm).above.mono hi, (h.below 0).mono⟩
    have e : |P.slope (σ.proj φ) (Z 0)| ≤ P.vert σ (P.tw (0 : ℕ) (Z 0)) := by
      simpa [P.vert_tw, Pencil.slope] using P.test_tw (Shear.isTest_proj σ φ) zero_le_one 1 (Z 0)
    have : (K + 1) * P.vert σ (P.tw (0 : ℕ) (Z 0)) ≤ η := le_of_mul_le_mul_left (a := (K : ℝ))
      (by linarith [slow (P.tw (0 : ℕ) (Z 0)), first ρ, pr φ E, pr φ (σ.lo φ X), pr φ (σ.lo ψ X), ρ (σ.cuts_lo l X).isExt, σ.mass_lo_le φ X, σ.mass_lo_le ψ X])
      (by positivity)
    grw [e]; linarith

variable (σ P) in
structure IsLong (g : Cost D) (c ω : ℝ) (C n : ℕ) (X : D) : Prop where
  turns : σ.Turns σ.toSlicing (P.T 1).obj (π / 12)
  slow (E : D) : C * P.vert σ E ≤ σ.mass E
  narrow : ∀ y ≤ n, σ.Between (-(1 / 10)) (1 / 10) (P.tw y X)
  light : ∀ y ≤ n, Light σ g c ω 0 (P.tw y X)

omit [IsTriangulated D] in
theorem gentle_of_turns (t : σ.Turns σ.toSlicing (P.T 1).obj (π / 12)) : P.Gentle σ := ⟨fun _ _ h => (t.below h).mono, fun _ _ h => (t.above h).mono⟩

omit [IsTriangulated D] in
theorem below_of_turns (t : σ.Turns σ.toSlicing (P.T 1).obj (π / 12)) {a b : ℤ} (e : a + 1 = b) (h : σ.below (π / 12) (P.tw b E)) : σ.below (π / 6) (P.tw a E) :=
  (below_imp_iff (σ := σ.toSlicing.comap (P.T 1)) (τ := σ.toSlicing) (a := π / 12)).2 (fun _ a => (t.above a).mono) _ (h.of_iso (P.add e E).symm)

theorem Made.tw (h : Made σ M E) (t : σ.Turns σ.toSlicing (P.T 1).obj (π / 12)) (b : σ.below (π / 12) E) : ∀ y : ℕ, Made σ M (P.tw y E)
  | 0 => h.iso (P.zero E).symm
  | y + 1 => (((h.tw t b y).sum (h.tw t b y)).quot (P.ext_koszul _)
    (below_of_turns t (neg_add_cancel 1) (((gentle_of_turns t).below_tw y b).of_iso (P.zero _).symm))).iso (P.add rfl E)

set_option maxHeartbeats 800000 in
theorem descend {ε : ℝ} (ε0 : 0 < ε) : ∃ η > (0 : ℝ), ∃ C : ℕ, 0 < C ∧ ∀ {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] {σ : Stability D} {P : Pencil D} {τ : D → ℝ} {g : Cost D} {a c ω B γ m : ℝ} {X O : D} {u : O ⟶ X ⊞ X} {J k : ℕ},
    OnCones σ X τ g a → IsLong σ P g c ω C (C * 2 ^ J) X → Fibred σ P X (X ⊞ X) τ g (C * 2 ^ J) B γ → Roof σ P k (η * m) u → k ≤ 2 ^ J → 0 ≤ B → 0 < ω →
    σ.mass X ≤ m → 288 * (C * 2 ^ J) * P.vert σ X < γ → (J + 1) * γ ≤ η * m → τ X ≤ (22 * B + ε * a) * m + C * (J + 1) * (c ^ 12 * ω) := by
  obtain ⟨S, S3, hS⟩ := ((eventually_ge_atTop 3).and ((tendsto_const_div_atTop_nhds_zero_nat (1200 : ℝ)).eventually_le_const ε0)).exists
  have S1 : (3 : ℝ) ≤ S := mod_cast S3
  obtain ⟨α, α0, hα⟩ : ∃ α > (0 : ℝ), S * α = 3 / 10 := ⟨3 / 10 / S, by positivity, by field_simp⟩
  have α1 : α ≤ 1 / 10 := by nlinarith
  replace hS : 4000 * α ≤ ε := by rw [div_le_iff₀ (by positivity)] at hS; nlinarith
  obtain ⟨e, e0, e1, e2⟩ : ∃ e > (0 : ℝ), 3066 * S * e ≤ 1 ∧ 2 * 10 ^ 6 * S * e ≤ ε :=
    ⟨min (1 / (3066 * S)) (ε / (2 * 10 ^ 6 * S)), by positivity, by grw [min_le_left]; field_simp; rfl, by grw [min_le_right]; field_simp; rfl⟩
  obtain ⟨K, K2, hK⟩ := ((eventually_ge_atTop 2).and ((tendsto_natCast_atTop_atTop.atTop_mul_const e0).eventually_ge_atTop 2)).exists
  have K1 : (2 : ℝ) ≤ K := mod_cast K2
  obtain ⟨η, η0, η1, η2⟩ : ∃ η > (0 : ℝ), (1 + 6 / α * 4) * η ≤ e ∧ 10 ^ 8 * K * η ≤ e :=
    ⟨min (e / (1 + 6 / α * 4)) (e / (10 ^ 8 * K)), by positivity, by grw [min_le_left]; field_simp; rfl, by grw [min_le_right]; field_simp; rfl⟩
  obtain ⟨C, C1, C2, C4⟩ : ∃ C : ℕ, 2 * K ≤ C ∧ 3 * (K * (K + 1)) ≤ C ∧ 6 * K * S ≤ C :=
    ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))).exists
  refine ⟨η, η0, C, by omega, fun {D _ _ _ _ _ _ _ σ P τ g a c ω B γ m X O u J k} next long fib roof hk B0 ω0 mass v slack => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = K * (2 ^ (J + 1) * 1) := ⟨_, rfl⟩
  have top : n ≤ C * 2 ^ J := by grw [hn, ← C1]; exact le_of_eq (by ring)
  replace hk : 2 * k ≤ n := by grw [hn, hk, ← K2]; omega
  have n0 : (0 : ℝ) < n := by rw [hn]; positivity
  have v0 := (P.isSemi σ).nonneg
  obtain ⟨γ, rfl⟩ : ∃ γ', γ = 144 * (n * γ') := ⟨γ / 144 / n, by field_simp⟩
  replace v : P.vert σ (X ⊞ X) < γ := by
    rify at top
    exact lt_of_mul_lt_mul_left (a := (n : ℝ)) (by nlinarith [(P.isSemi σ).le_add (.biprod X X), v0 X]) n0.le
  have γ0 := (v0 _).trans_lt v
  have s1 : n * γ ≤ η * m := by nlinarith [mul_pos n0 γ0, J.cast_nonneg (α := ℝ)]
  have ηm := (mul_pos n0 γ0).trans_le s1
  have m0 : 0 < m := (mul_pos_iff_of_pos_left η0).1 ηm
  have iX := (long.light 0 (by omega)).iso (P.zero X)
  have bX := (long.narrow 0 (by omega)).of_iso (P.zero X)
  have W0 : 0 < c ^ 12 * ω := by have := iX.cost.two_le; positivity
  have a0 := next.nonneg
  have := pi_gt_three
  have near {y : ℕ} (l : y ≤ n) : ∃ x : X ⊞ X ⟶ P.tw y (X ⊞ X), σ.mass (cone x) ≤ η * m := by
    obtain ⟨j, h⟩ := (P.eventually_le v).exists
    obtain ⟨x, -, p⟩ := P.pow j y
    exact ⟨x _, by grw [p _ σ.isNorm, h, l, s1]⟩
  obtain ⟨⟨x, hx⟩, x', hx'⟩ := And.intro (near (y := k) (by omega)) (near le_rfl)
  obtain ⟨T, _, β, ν, nat, spans⟩ := roof.spans
  let F : Fin 4 → Σ A B : D, A ⟶ B := ![⟨_, _, u ≫ biprod.fst⟩, ⟨_, _, ∑ i, β i ≫ u ≫ ν i _⟩, ⟨_, _, x⟩, ⟨_, _, x'⟩]
  obtain ⟨s, ⟨s₀, s₁⟩, typ⟩ := exists_cuts σ (fun j => (F j).2.2) (fun _ => ηm) (fun j => by fin_cases j; exacts [roof.graph, spans, hx, hx']) α0 (-(1 / 10) - α) S
  replace typ i l j := (typ i l j).trans (show _ ≤ e * m by rw [← mul_assoc]; gcongr; simpa using η1)
  have all (i) (l : i ≤ S) : τ (σ.lo (s + i * α) X) ≤ (21 * B + 2000 * α * a) * σ.mass (σ.lo (s + i * α) X) +
      i * (B * (3066 * (e * m)) + a * (10 ^ 6 * (e * m)) + 3 * ((J + 1) * K + 1) * (c ^ 12 * ω)) := by
    induction i with
    | zero =>
      have z := isZero_lo.2 (bX.above.mono (θ := s))
      simp [next.additive.zero z, σ.mass_zero z]
    | succ i ih =>
      have t := typ _ l
      have eq : s + (i + 1 : ℕ) * α = s + i * α + α := by push_cast; ring
      have cut := σ.cuts_lo (a := s + i * α) (b := s + (i + 1 : ℕ) * α) (by linarith) X
      have step := descend_slice (gentle_of_turns long.turns) next (fun _ _ _ _ _ p q l => fib p q (l.trans top)) B0 W0 bX.mono iX
        (fun y l => have h := (IsExt.biprod X X).map (P.T y); have b := long.narrow y (l.trans top); have i := long.light y (l.trans top)
          ⟨⟨((Made.base.sum .base).tw long.turns (bX.biprod bX).below.mono y), (h.between b b).mono⟩, i.middle h i⟩)
        (abs_le.2 ⟨by nlinarith [(i + 1).cast_nonneg (α := ℝ)], by nlinarith [(Nat.cast_le (α := ℝ)).2 l]⟩) α0.le (by linarith) eq v K2 hn hk
        (fun E => le_trans (mul_le_mul_of_nonneg_right (mod_cast C2) (v0 E)) (long.slow E)) mass (η := e * m) (by grw [← S1] at e1; nlinarith only [e1, m0])
        (by nlinarith only [hK, m0]) (by grw [← η2]; nlinarith only [slack, K1, ηm]) u β nat (t 0) (t 1) (t 2) (t 3)
      rw [next.additive cut.isExt, σ.mass_cuts cut]
      generalize s + (i + 1 : ℕ) * α = φ at step ⊢
      push_cast; linarith only [step, ih (by omega)]
  have h := all S le_rfl
  grw [next.additive.iso (bX.below.mono (θ := s + S * α)).loIso, σ.mass_lo_le, mass] at h
  rify at C4
  have k : S * (3 * ((J + 1) * K + 1)) ≤ (C * (J + 1) : ℝ) := by grw [← C4]; nlinarith only [K1, S1, show (0 : ℝ) ≤ J * K * S by positivity]
  linarith only [h, mul_le_mul_of_nonneg_right k W0.le, mul_le_mul_of_nonneg_right e1 (mul_nonneg B0 m0.le),
    mul_le_mul_of_nonneg_right (add_le_add hS e2) (mul_nonneg a0 m0.le)]

end FormsAsCovers.Summit.Transport
