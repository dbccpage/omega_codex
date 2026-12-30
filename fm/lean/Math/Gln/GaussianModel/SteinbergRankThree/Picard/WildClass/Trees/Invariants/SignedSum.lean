import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Invariants.RankDifferences
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Invariants.Tubes
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.Main

noncomputable section

namespace SteinbergRankThree.Bundles.Twist

open GaussianFoundations Maass RankTwoForms Half Lam Curves Function Finset MeasureTheory Topology Bundles.Leading

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {A κ : Type} [Fintype A] [DecidableEq A] [Fintype κ]
  [DecidableEq κ] {D : ThickGraphForest σ A κ} {w a : A → ℝ} {τ : Twist K} [τ.Sound] [τ.Leading] {Z : τ.Stage (Fin 2)} {f : RealForm} {l η : ℝ} {V : Set Gt}
  (s : IsSteinberg f.φ) (b : ∀ h s, |f.φ h s| ≤ 1)
include s b

theorem Stage.Row.signed_le (R : Z.Row A) (h : D.Wide w) (q : D.Quadratic (.pi _ R.apart) w l a) (o : 0 ≤ η) {u} {ρ : ZMod 3}
    (tube : D.tube (Fin 2 × Fin 2) univ ⊆ graphTube (.x _ (R.active 0)) (.x _ (R.active 1)) V)
    (turn : ∀ g g' δ, Lam.shift g g' δ ∈ V → (unitMat δ).1.det.valuation = ρ) (near : ∀ v ∈ V, ∀ y, |cochainMul f.φ f.φ v y - cochainMul f.φ f.φ u y| ≤ η) :
    |cornerDegree * ∑ s : ℤˣ, ∑ s' : ℤˣ, s * s' * R.euler f ![s, s'] h + 10368 * τ.unit * l * ∫ y, cochainMul f.φ f.φ u y ∂Γ.prob| ≤
      10368 * τ.unit * l * cornerBound * η := by
  have flat := (R.saturates h (univ.image ({·}))).modulo
  obtain ⟨B, t⟩ := flat.exists_top (n := 6) (R.hasDim h q)
  let π := (Pt.kinds (Fin 2) (Fin 2 × Fin 2)).proj
  have zero (δ : (weights (Fin 2)).Vert) (p : 0 ≤ δ) (z : ∀ g γ z, Lam.shift (Tr.x g 0) (g.x 1) γ ∈ V → unitMat γ • Pt.x z 0 = z.x 1 → δ.1 g z = 0) : B δ = 0 := by
    refine top_eq_zero (R := R) (h := h) (E := univ) t δ p ?_
    rintro _ ⟨x, m, rfl⟩
    obtain ⟨γ, k⟩ := tube m
    exact IsTrop.eq_zero_of_tube (δ.2.trop _) (i := 0) (j := 1) (S := V) zero_ne_one ⟨γ, by exact k⟩ (z ((Map.pull R.active id).base x.1))
  let ω : Fin 4 → (weights (Fin 2)).Λ := ![torusWt (0, 0), torusWt (0, 1), torusWt (1, 0), torusWt (1, 1)]
  have nef (i) : ω i ∈ (weights _).nef := by fin_cases i <;> exact torusWt_nef _
  let p := Polarisation.pi fun _ : Fin 2 => polarisation
  have tame : (π.line (p.line _)).Tame (polar _ _) := Line.Tame.congr ((Line.tame _ _).add_mem (Map.tame_x _ 0) (Map.tame_x _ 1))
    fun _ _ => Fin.prod_univ_two _
  let S := {x : (Fin 2 → G) × (Fin 2 → Hs) | ∃ δ, Lam.shift (x.1 0) (x.1 1) δ ∈ V ∧ unitMat δ • x.2 0 = x.2 1}
  have form := Fibred.isTopForm (A := π.pt ⁻¹' S) t nef fun δ o z => zero δ o fun g γ x m e => z (g, x) ⟨γ, m, e⟩
  replace form : IsTopForm p S _ :=
    { form.map π tame with support d o z m n := form.support (π.isVertical d) (fun _ _ => o _ _) (fun _ => z _) (π.tame tame m) (π.tame tame n) }
  have k := Number.signedSize_le (f := f) (i := 0) (j := 1) (ρ := ρ) (x := hsMap) (c := -36) (u := u) t flat (zero_sub_negConstWeight 3) one_ne_zero
    (fun δ o z => zero δ o fun g γ x m => z _ g x (turn _ _ _ m)) form (tameCanon_hsMap 0) o (fun _ ⟨δ, m, e⟩ => ⟨δ, turn _ _ _ m, e, near _ m⟩) π (fun _ _ => rfl)
    (fun _ _ => rfl) (fun x y z => by
      rw [R.linkedForm_eq h t, π.line_vert y.2, π.line_vert z.2, Fibred.surfaceForm_eq (π.isVertical x.2) (tame_vert ..) (tame_vert ..)]; rfl) s b
  have ⟨c, r⟩ := q
  replace r (n : ℕ) := r (w + Pi.single (R.active 0) n) (by simp)
  have up (x) : update w (R.active 0) (w (R.active 0) + x) = w + Pi.single (R.active 0) x := update_eq_iff.2 (by simp +contextual)
  have m := R.top_unit h t 0
  simp only [ThickGraphForest.corank, Pi.add_apply, mul_add (a _), sum_add_distrib, Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at r
  simp only [up, r] at m
  extract_lets x at k
  replace m : x = 8 * τ.unit * l :=
    (Fibred.surfaceForm_eq .one (Map.tame_x _ 0) (Map.tame_x _ 0)).trans (.trans (by congr; ext; exact Int.cast_one.symm) (m.trans (by push_cast; ring)))
  rw [f.signedSize_eq flat (R.hasDim h q), m, abs_le] at k
  simp only [euler_eq, abs_le, abs_neg, Nat.abs_ofNat] at k ⊢
  constructor <;> linarith [k.1, k.2]

theorem exists_signed (τ : Twist K) [τ.Sound] [τ.Leading] : ∃ c ≠ (0 : ℝ), ∀ u, ∀ ε > 0, ∃ V ∈ 𝓝 u, ∀ {A κ : Type} [Fintype A] [DecidableEq A] [Fintype κ]
    [DecidableEq κ] {D : ThickGraphForest σ A κ} {w l a} {Z : τ.Stage (Fin 2)} (R : Z.Row A) (h : D.Wide w), D.Quadratic (.pi _ R.apart) w l a → 0 ≤ l →
      D.tube (Fin 2 × Fin 2) univ ⊆ graphTube (.x _ (R.active 0)) (.x _ (R.active 1)) V →
        |∑ s : ℤˣ, ∑ s' : ℤˣ, s * s' * R.euler f ![s, s'] h + c * l * ∫ y, cochainMul f.φ f.φ u y ∂Γ.prob| ≤ ε * l := by
  have := τ.unit_pos; have n := cornerDegree_ne_zero
  refine ⟨10368 * τ.unit / cornerDegree, by positivity, fun u ε e => ?_⟩
  obtain ⟨η, o, small⟩ := exists_pos_mul_lt (mul_pos (abs_pos.2 n) e) (10368 * τ.unit * cornerBound)
  obtain ⟨ρ, turn⟩ := exists_rotation u
  refine ⟨_, turn.and (s.eventually_near u o), fun R h q p tube => le_of_mul_le_mul_left ?_ (abs_pos.2 n)⟩
  have k := R.signed_le s b h q o.le tube (fun g g' δ m => m.1 g g' δ rfl) fun _ m => m.2
  rw [← abs_mul]
  exact (congrArg _ (by field_simp)).trans_le (k.trans (by linarith [mul_le_mul_of_nonneg_right small.le p]))

end SteinbergRankThree.Bundles.Twist
