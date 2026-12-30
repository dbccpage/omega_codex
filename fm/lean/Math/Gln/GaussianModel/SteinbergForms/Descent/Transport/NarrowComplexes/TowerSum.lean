import Gln.GaussianModel.SteinbergForms.Descent.Transport.Towers.Main
import Gln.GaussianModel.SteinbergForms.Descent.Transport.ExactFunctors.QuotientFormula
import Gln.GaussianModel.SteinbergForms.Descent.Transport.NarrowComplexes.Tails

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations Lin.Sub Cx SteinbergRankThree.Picard.Slices Triangles Finset Real

section
variable {Ω : Lin} [Tensor Ω] {J : Type} [Preorder J] {P P₀ : J → Class Ω} {σ : Angles (QuasiIsoClass P)} {ρ : ℤ → ∀ {A E : Cx Ω J}, A.Hom E → ℝ} {D : ℝ}
  {A E A' E' : Cx Ω J} {B C : Ω.Sub Unit}

omit [Tensor Ω] in
theorem hom_congr (ρ : ∀ {A E : Cx Ω J}, A.Hom E → ℝ) {f : A.Hom E} {g : A'.Hom E} (e : A = A') (h : f.mat ≍ g.mat) : ρ f = ρ g := by
  subst e; cases f; cases g; cases h; rfl

omit [Tensor Ω] in
theorem coneMap_ofCut (ρ : ∀ {A E : Cx Ω J}, A.Hom E → ℝ) (f : A.Hom E) (e) : ρ ((f.cut B).coneMap f (ofCut A B) (ofCut E B) e) = ρ (ofCut f.cone B) :=
  hom_congr ρ (cone_cut f) (heq_of_eq (by ext _ (i | i) <;> simp))

variable (P₀ σ ρ D) in
structure IsTruncatedEulerChar : Prop where
  pos : 0 ≤ D
  exact : IsExact ρ
  le (n) {A E : Cx Ω J} (f : A.Hom E) : A.In P → E.In P₀ → ρ n f ≤ D * (σ.mass (cl P A) + σ.mass (cl P E))

namespace IsTruncatedEulerChar
variable (p : IsTruncatedEulerChar P₀ σ ρ D) (sp : Splitter P₀ B C σ)
include p sp

theorem near (n) (f : A.Hom E) (f' : A'.Hom E') (a : A.Hom A') {b : E.Hom E'} (q : b.IsQuasi)
    (e : ∀ {M : Type} [AddCommGroup M] (x : A.ι → M), b.mat.app (f.mat.app x) = f'.mat.app (a.mat.app x)) (x : a.cone.In P) (y : E.In P₀) (y' : E'.In P₀) :
    |ρ n f - ρ n f'| ≤ D * σ.mass (cl P a.cone) := by
  have l (n) := p.le n (a.coneMap b f f' e) x (y.cone y' b)
  rw [cl_cone_eq_zero q (y.mono sp.le) (y'.mono sp.le), σ.mass_zero, add_zero] at l
  obtain ⟨u, v, -⟩ := p.exact f f' a b e n
  exact abs_le.2 ⟨by linarith [l n], by linarith [l (n - 1)]⟩

theorem isGauge : IsGauge P₀ σ ρ D := ⟨p.pos, p.le, fun n _ _ _ _ f f' a b e => (p.exact f f' a b e n).1,
  fun n _ _ _ f g k a a' e h => p.near sp n k g f .id (fun x => by simp [h x]) (a.cone a' f) e e⟩

theorem congr {f : A.Hom E} (q : f.IsQuasi) (a : A.In P₀) (e : E.In P₀) (n) : ρ n (ofCut A B) = ρ n (ofCut E B) := by
  have := p.near sp n (ofCut A B) (ofCut E B) (f.cut B) q (by simp) (cone_cut (B := B) f ▸ isIn_cut ((a.cone e f).mono sp.le) sp.left_mem) a e
  rw [cone_cut, (sp.left (a.cone e f)).mass, cl_cone_eq_zero q (a.mono sp.le) (e.mono sp.le), σ.mass_zero] at this
  simpa [sub_eq_zero] using this

omit sp in
theorem add (n) : ρ n (ofCut (Cx.Hom.zero A E).cone B) = ρ n (ofCut E B) + ρ (n + 1) (ofCut A B) :=
  (coneMap_ofCut (ρ n) _ (by simp)).symm.trans ((p.exact _ _ _ _ _ n).2.2 ⟨rfl, rfl⟩)

theorem zero (n) : ρ n (ofCut (.zero Ω J) B) = 0 := by
  have z (n) := p.le n (ofCut (.zero Ω J) B) (isIn_cut .zero sp.left_mem) .zero
  have k := (p.exact (ofCut (.zero Ω J) B) (ofCut (.zero Ω J) B) (.zero _ _) (.zero _ _) (by simp) n).2
  rw [(sp.left .zero).mass, ← zero_eq_cl, σ.mass_zero] at z
  linarith [z n, z (n + 1), k.1, k.2 ⟨rfl, rfl⟩]

theorem shift (e : E.In P₀) (n) : ρ (n + 1) (ofCut (E.shift (-1)) B) = ρ n (ofCut E B) := by
  let i : (Cx.Hom.zero (E.shift (-1)) (.zero Ω J)).cone.Hom E := ⟨.fst, by simp, fun h => by simpa using (mem_prod.1 h).1⟩
  have q : i.IsQuasi := by
    have k {n j x} (h : x ∈ E.sub n j) : Sum.elim x 0 ∈ (Cx.Hom.zero (E.shift (-1)) (.zero Ω J)).cone.sub n j := by simpa [← Pi.zero_def] using h
    refine ⟨fun n j x h => Lin.Sub.mem_sup.2 ⟨x, ⟨_, mem_cycles.2 ⟨k h.1, ?_⟩, by simp [i]⟩, 0, zero_mem _, add_zero _⟩, fun n j x ⟨h, y, m, e⟩ => ⟨_, k m, ?_⟩⟩
    · simp [← Pi.zero_def, (mem_cycles.1 h).2]
    · ext (a | a); exacts [by simpa [i] using congrFun e a, by
        have z : (fun k => x (.inr k)) = 0 := by simpa [Cx.zero] using (mem_prod.1 h.1).2
        simpa using (congrFun z a).symm]
  rw [← p.congr sp q ((e.shift _).cone .zero _) e, p.add, p.zero sp, zero_add]

end IsTruncatedEulerChar

theorem exists_add (sp : Splitter P₀ B C σ) (a : A.In P₀) (e : E.In P₀) : ∃ V : Cx Ω J, V.In P₀ ∧ Tri (cl P A) (cl P V) (cl P E) ∧
    ∀ {ρ D}, IsTruncatedEulerChar P₀ σ ρ D → ∀ n, ρ n (ofCut V B) = ρ n (ofCut A B) + ρ n (ofCut E B) := by
  refine ⟨_, (e.shift (-1)).cone a (.zero _ _), ?_, fun p n => by rw [p.add, p.shift sp e]⟩
  have := (tri (.zero _ _) ((e.shift (-1)).mono sp.le) (a.mono sp.le)).next
  rw [← QuasiIsoClass.shiftBy_cl (e.mono sp.le)] at this
  exact Triangles.shift.apply_symm_apply (cl P E) ▸ this

theorem wide_le {C : Type*} [Triangles C] (σ : Angles C) {A E Q : C} (t : Tri A E Q) (ψ) : wide σ ψ E ≤ wide σ ψ A + wide σ ψ Q := by
  unfold wide; linarith [σ.above_le t ψ, σ.below_le t ψ]

theorem Scaled.wide {C C' : Type*} [Triangles C] [Triangles C'] {σ : Angles C} {τ : Angles C'} {E E' r} (s : Scaled τ E' r σ E) (ψ) :
    wide τ ψ E' = r * wide σ ψ E := by simp only [Transport.wide, s.above, s.below, mul_add]

theorem exists_sum (sp : Splitter P₀ B C σ) {U : Cx Ω (J × ℕ)} (u : U.In (steps P₀)) (ψ q) : ∃ V : Cx Ω J, V.In P₀ ∧
    wide σ ψ (cl P V) ≤ wide (total σ q) (ψ - π) (cl _ U) ∧ (∀ t, σ.lin t (cl P V) = -(total σ q).lin t (cl _ U)) ∧
      ∀ {ρ D}, IsTruncatedEulerChar P₀ σ ρ D → ∀ n, ρ n (ofCut V B) = ∑ j ∈ range q, ρ (n - 1) (ofCut (face U j) B) := by
  simp only [wide.eq_1 (total σ q), total_above, total_below, total_lin, ← sum_add_distrib]
  induction q with
  | zero =>
    refine ⟨_, .zero, by grw [← zero_eq_cl, wide, σ.above_le_mass, σ.below_le_mass, σ.mass_zero]; simp, by simp [← zero_eq_cl, Angles.lin, σ.Z_zero],
      fun p => p.zero sp⟩
  | succ q ih =>
    obtain ⟨A, a, w, l, h⟩ := ih
    have e : (face U q).In P₀ := fun n S => u n (S, q)
    obtain ⟨V, v, t, k⟩ := exists_add sp a (e.shift (-1))
    have s := scaled_atStep σ (sp.isIn u) q
    rw [← QuasiIsoClass.shiftBy_cl (e.mono sp.le)] at t
    replace t : Tri _ _ (Triangles.shift.symm (cl P (face U q))) := t
    simp only [sum_range_succ, s.above, s.below, s.lin]
    refine ⟨V, v, by grw [wide_le σ t, w, wide, σ.above_unshift, σ.below_unshift, one_mul, one_mul], fun x => ?_,
      fun p n => by rw [k p, h p, ← p.shift sp e, sub_add_cancel]⟩
    have := σ.lin_shift x (Triangles.shift.symm (cl P (face U q)))
    rw [Equiv.apply_symm_apply] at this; linarith [σ.lin_add t x, l x]

variable (P₀ σ B) in
structure Degenerates (ψ ε : ℝ) (f : A.Hom E) (V : Cx Ω J) : Prop where
  isIn : V.In P₀
  wide_le : wide σ ψ (cl P V) ≤ ε
  lin_le (t) : σ.lin t (cl P V) ≤ σ.lin t (cl P E) + ε
  probe : ∀ {ρ D}, IsTruncatedEulerChar P₀ σ ρ D → ∀ n, ρ n f ≤ ρ n (ofCut V B) + D * ε

end

theorem exists_degenerates {ε : ℝ} (pos : 0 < ε) : ∃ δ > 0, ∀ {Ω : Lin} [Tensor Ω] {J : Type} [Preorder J] {P P₀ : J → Class Ω} {σ : Angles (QuasiIsoClass P)}
    {q ψ u B C X X'} (f : Cx.Hom X' (layer X B)), Splitter P₀ B C σ → CutsIn P₀ σ → CutsIn P σ → 0 < u → (atStep σ 0).mass (cl _ X) ≤ u →
      Spanned P₀ σ q ψ (δ * u) X → X'.In (steps P) → (leading f).IsQuasi → wide (atStep σ 0) ψ (cl _ X') ≤ δ * u →
      (∀ t, (atStep σ 0).lin t (cl _ X') ≤ rk B * (atStep σ 0).lin t (cl _ X) + δ * u) → ∃ V, Degenerates P₀ σ B ψ (ε * u) (faceHom (full f) 0) V := by
  obtain ⟨K, K1, first⟩ := exists_tower
  obtain ⟨K', K0, second⟩ := exists_second
  have k0 : 0 < K := by positivity
  obtain ⟨r, r0, r1, small⟩ : ∃ r > 0, r ≤ 1 ∧ r ≤ ε / ((K' + 2) * K) := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  rw [le_div_iff₀ (by positivity)] at small
  refine ⟨r * r, by positivity, fun {Ω _ J _ P P₀ σ q ψ u B C X X'} f sp cuts₀ cuts u0 mass h z quasi narrow lin => ?_⟩
  obtain ⟨H, p, t⟩ := first sp.le cuts₀ ⟨r0, r1⟩ (mul_pos r0 u0) (by gcongr) (mul_assoc r r u ▸ h)
  have le : r * r * u ≤ K * (r * u) := by rw [mul_assoc]; gcongr; linarith
  obtain ⟨H', p', g, w, e, m⟩ := second f sp cuts (by positivity) ⟨h.isIn, h.above.trans le, h.below.trans le, h.pieces.trans le, h.last.trans le⟩ t z quasi
    ((above_le_wide ..).trans (narrow.trans le)) ((below_le_wide ..).trans (narrow.trans le)) fun t => by grw [lin, le]
  obtain ⟨V, v, a, b, c⟩ := exists_sum sp ((isIn_prev t.isIn).cone t.isIn (up H)) ψ (q + 1)
  have two : 2 * (K * (r * u)) ≤ ε * u := by linear_combination u * small + (by positivity : 0 ≤ r * K' * K * u)
  refine ⟨V, v, a.trans (by linarith only [wide.eq_1 (total σ (q + 1)) (ψ - π) (cl _ (gr H)), t.above, t.below, two]), fun x => ?_, fun {ρ D} probe n => ?_⟩
  · have x₁ := sp.isIn h.isIn; have y := sp.isIn t.isIn; have y₁ := isIn_prev y
    linarith only [b x, (total σ (q + 1)).lin_add (tri (up H)) x, lin_prev σ y q x, (atStep σ 0).lin_add (tri p) x, (scaled_atStep σ x₁ 0).lin x, two, t.first,
      t.last, neg_le_of_abs_le (abs_lin_le (atStep σ q) x (cl _ H)), le_of_abs_le (abs_lin_le (atStep σ 0) x (cl _ p.cone))]
  · have := probe.pos
    linear_combination (probe.isGauge sp).le_sum sp e h.isIn t.isIn z w q n - c probe n + D * (m + t.first + t.last + u * small)

end SteinbergForms.Descent.Transport
