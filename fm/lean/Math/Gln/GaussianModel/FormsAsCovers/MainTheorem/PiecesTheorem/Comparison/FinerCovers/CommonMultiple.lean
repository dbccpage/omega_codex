import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.ScaleLevels

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)
open Transport (Dom IsAmple)

variable {P P' A' F K : Type} [OpField F] [Divisors P] [Divisors P'] [Ring A'] [Ring K] [Algebra ℚ K] [BigLength K] {d d' : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} {J : Site ↪ Site} {a b h o Φ z z' : Deg H} {e ε l l' : ℝ} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {near} {Z ρ}
  {F' : Tests.Filtration (convex P') d' A'} {w w' : P' → ℝ} {O : Finer.Over (Y.all.deg H)} {V : GrMod O.deg (GenericFibreTheory.Rational.Spaces K)} {y y' : Deg H}
  {Q : Subquotient L J near} {α : Acts F' w w' O (Y.all.cox H) y y'} {φ : O.B' →+* ℕ → Y.flat.Fn} {A : Language.Rich (O.axes (Y.all.axes H))}

local notation "𝐭" => twists Φ z z'

variable {k ι : Type} [Field k] [NumberField k] {W : GaussianFoundations.Flow} {𝓑 : Period.Boxes k W ι} {𝒯} {𝓡} {ψ : W → ℝ} (C : Finer.Cover K α A 𝓡 𝓑 𝒯) (j : ι)

variable (d d') in
def levelCostConst (c l' M : ℝ) (u : ℝ × ℝ) : ℝ :=
  3 * (⌈(4 * d' + 3) * (M + 1)⌉₊ * l') ⊔ (power d + 1) * |c| ⊔ rowCount d (Summit.Generic.reach d) * (2 * (M + 1) * l') ⊔ u.1 ⊔ u.2

theorem Subquotient.Feeds.levels (f : Q.Feeds z z' l l' α φ) (slant : Slant X Φ.1 z.1 z'.1 e) (nef : ∀ {g}, g ∈ A.nef ↔ IsConvex g.1) (moves : Rate.Moves O.deg .univ)
    (am : IsAmple A h) (mem : ψ ∈ 𝒯) (ties : ∀ ρ ∈ 𝓡, Dom A ((rowCount d (Summit.Generic.reach d) : ℝ)⁻¹ • h) (2 • 2 • ρ.g)) {B : Deg H} {c : ℝ} {u : ℝ × ℝ} (u0 : 0 ≤ u)
    (pos : 0 ≤ (C.band ψ).1 ∧ 0 ≤ B.1) {c' : ℝ} (dom : Dom A (c' • 𝐭 1) (C.band ψ)) (supportCondition : AtMost (Y.all.cox H) (C.spot (𝓑.prime j)).wide (C.band ψ) (c • B)) :
    ∀ {b N : ℕ} {t M : ℝ}, 1 ≤ N * t → ∫ y, ψ y ≤ M → (power d + 1) * |c| ≤ b ∧ levelCostConst d d' c' l' M u ≤ N * t * b →
      ∀ {D : Summit.Generic.Scale ℕ (Y.all.rich H)}, D.IsOn (𝐭 (0, u)) B h (t • 𝐭 1) b N →
      AreLevels h Φ z z' l' ψ (· + 1) u (N * t * b) C D j ∧ ∀ i, C.Suits ψ (i + 1) (rowCount d (Summit.Generic.reach d)) (D.κ i) (D.h i) (sections α) j := by
  obtain ⟨⟨l0, l1⟩, -, ey⟩ := f.legs
  intro b N₀ t M one mass ⟨wide, cost⟩ D on
  have ψ0 : 0 ≤ ∫ y, ψ y := MeasureTheory.integral_nonneg (C.supply.profile mem).1
  have R0 : 0 < rowCount d (Summit.Generic.reach d) := by
    rw [rowCount_def]; exact Nat.zero_lt_of_lt ((eventually_larger d _).and (eventually_gt_atTop (Summit.Generic.reach d + (Robustness.Hodge.scale d).b₁.toNat))).exists.choose_spec.2
  simp only [levelCostConst, max_le_iff] at cost
  obtain ⟨⟨⟨⟨l₁, l₂⟩, l₃⟩, l₄⟩, l₅⟩ := cost
  replace l₁ : 3 * (⌈(4 * d' + 3) * ((∫ y, ψ y) + 1)⌉₊ * l') ≤ N₀ * t * b := le_trans (by gcongr) l₁
  replace l₃ : rowCount d (Summit.Generic.reach d) * (2 * ((∫ y, ψ y) + 1) * l') ≤ N₀ * t * b := le_trans (by gcongr) l₃
  have deg (i) : D.h i = h + (N₀ * t * b * (i + 1 : ℕ) : ℝ) • 𝐭 1 := by rw [on.degree, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; congr 2; push_cast; ring
  generalize N₀ * t = N at one deg l₁ l₂ l₃ l₄ l₅
  have cv {v} (p : 0 ≤ v) := nef.2 (slant.isConvex p)
  have up {s t : ℝ} {g} (p : 0 ≤ t) (k : Dom A ((t * s) • 𝐭 1) g) : Dom A (t • (h + s • 𝐭 1)) g :=
    ((dom_smul (.refl am.nef) (abs_zero.trans_le p)).add k).congr (by rw [smul_add, mul_smul]) (by simp)
  refine (and_iff_right_of_imp fun all => ⟨on.filter ▸ (tendsto_add_atTop_nat 1).mono_left Nat.hyperfilter_le_atTop, am, deg, fun i => by rw [on.kind]; rfl, u0, l₁, .of_forall all⟩).2 fun i => ?_
  rw [deg, on.kind]
  have m0 := i.add_one_pos; generalize i + 1 = m at m0
  have most : N * b ≤ N * b * m := le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.2 m0)
  refine ⟨mem, m0, am.add (A.nef.smul_mem (by positivity) (cv zero_le_one)), ⟨moves⟩, ?_, up (by positivity) ?_, fun ρ o => ?_, ?_, ?_, ?_, fun s o => .inl ⟨s, o, rfl⟩, fun e => .inr ⟨e, rfl⟩⟩
  · refine (up zero_le_one ((dom_smul dom (Nat.abs_cast (power d * m)).le).congr (smul_smul ..) rfl |>.of_le (cv zero_le_one) ?_)).congr (one_smul ..) (by rw [Nat.cast_smul_eq_nsmul, mul_smul])
    grw [le_abs_self c', ← l₂]; push_cast; linarith only [mul_nonneg (abs_nonneg c') m.cast_nonneg]
  · have k : Dom A (𝐭 1) z' := .of_nef (by simpa [twists] using cv (v := (0, 0, 1)) (by simp [Prod.le_def])) (by simpa [twists] using cv (v := (1, 1, 0)) (by simp [Prod.le_def]))
    refine (dom_smul k (c := 2 * m * ((∫ y, ψ y) + 1) * l') ?_).congr rfl (by rw [mul_smul _ l', ← ey])
    grw [abs_of_nonneg (by positivity), ← l₃]; exact le_of_eq (by field_simp)
  · exact ((ties ρ o).add (dom_smul (.refl (A.nef.smul_mem (by positivity) (cv zero_le_one))) (abs_zero.trans_le (by positivity)))).congr (smul_add ..).symm (by simp)
  · rintro _ rfl M lies dies
    obtain ⟨x, e, le⟩ := supportCondition.smul (c := (m * (power d + 1) : ℕ)) (Nat.cast_pos.2 (Nat.mul_pos m0 (power d).add_one_pos))
    rw [show O.form ((Y.all.cox H).form ((b * m) • B)) = (O.cox (Y.all.cox H)).form ((b * m) • B) from
      form_ext rfl ((congrArg O.hom (ite_eq_left (nsmul_nonneg pos.2 (b * m)))).trans (ite_eq_left (nsmul_nonneg pos.2 (b * m))).symm)]
    refine AtMost.kill (g := (b * m) • B) (K := O.cox (Y.all.cox H)) ⟨x, e, le.trans (add_le_add (fun p => ?_) le_rfl)⟩ (C.apart _).1 pos.1 (nsmul_nonneg pos.2 (b * m)) lies
      (dies.dvd (pow_dvd_pow _ (power d).le_succ))
    have : 0 ≤ B.1 p := pos.2 p
    change _ * (c * B.1 p) ≤ (b * m) • B.1 p
    grw [le_abs_self c, nsmul_eq_mul, Nat.cast_mul b, ← wide]; push_cast; linarith only
  · rintro _ rfl
    exact ⟨(u.1 / l, u.2 / l'), ⟨div_nonneg u0.1 l0.le, div_nonneg u0.2 l1.le⟩, by rw [f.plane_eq (Φ := Φ), div_mul_cancel₀ _ l0.ne', div_mul_cancel₀ _ l1.ne']⟩
  rintro _ rfl
  exact ⟨cv ⟨le_rfl, u0⟩, Set.mem_of_eq_of_mem (by ext; simp [twists]; ring) (add_mem am.nef (cv (v := (N * b * m, N * b * m - u.1, N * b * m - u.2))
    ⟨by dsimp; positivity, sub_nonneg.2 (l₄.trans most), sub_nonneg.2 (l₅.trans most)⟩))⟩


end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
