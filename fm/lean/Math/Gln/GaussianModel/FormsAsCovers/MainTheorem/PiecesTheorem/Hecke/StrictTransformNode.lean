import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.ClassesOnModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.StrictTransformFibre
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.TameSheaves

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open CategoryTheory RamanujanBound Transport Fibres FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves
open Grand.Limit (Divisors)
open FormsAsCovers.Tests.Cox (ob)
open scoped Grand.GradedComplexes
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {Y : X.Over} {h : Deg H} {N k : ℕ} {Z z z' v : P → ℝ}
  {σ : Stability (Y.Cx H)} {E : Y.Cx H} {t : (theory H Y).Ob → ℝ}

variable (X) in
def IsLeg (f : P → ℝ) : Prop := ∃ n φ, ∀ p, f p = max 0 (X.val n p φ)

omit [NeZero d] in
theorem IsLeg.nonneg : IsLeg X z → 0 ≤ z := fun ⟨_, _, e⟩ p => (le_max_left ..).trans (e p).ge

variable (X h N z v) in
def HasWall : Prop := IsLeg X z ∧ ∃ x y w : Deg H, x.1 = z ∧ y.1 = z ⊓ v ∧ w.1 = z - z ⊓ v ∧ Small X h (N • x) ∧ Small X h (N • y) ∧ Small X h (N • w)

variable (d k) in
def wallCostConstant : ℝ := 2 * ((290 * supportFrameCostConst d ^ 2) ^ (2 * (k + 1)) * (290 * supportFrameCostConst d ^ 2) ^ (2 * (k + 1)))

variable (Z) in
abbrev ObjectLiesOn (E : Y.Cx H) : Prop := (theory H Y).LiesOn Z (ob E)

variable (F : IsFrame (Y.all.rich H) h (supportFrameCostConst d) σ) (N0 : 0 < N)
include F N0

theorem HasWall.support (w : HasWall X h N z v) (on : ObjectLiesOn z E) : (∀ θ, ObjectLiesOn z (σ.hi θ E)) ∧ ∀ x : Deg H, x.1 = z → ∀ n : ℕ, Nonempty ((Mods.tw (n • N • x)).obj E ≅ E) := by
  have p := w.1.nonneg
  obtain ⟨⟨n, φ, e⟩, z, -, -, rfl, -, -, s, -⟩ := w
  obtain ⟨L, rfl, x, -⟩ := exists_line (Y := Y) φ e
  have iff {E : Y.Cx H} : ObjectLiesOn L.deg.1 E ↔ OnPoint L E := ((Y.all.cox H).liesOn_ord p).trans <| iff_of_eq <|
    congrArg (Axes.Large.Nil · _) (Grand.GradedComplexes.form_ext rfl ((ite_eq_left p).trans (congrArg Subtype.val x).symm))
  obtain ⟨k, z⟩ := Grand.GradedComplexes.nil_iff.1 (iff.1 on)
  have unit : Small X h ((1 : ℤ) • L.deg) :=
    ((Dom.smul (x := (N : ℝ)⁻¹) s (by positivity)).of_le (Dom.nef s) (Nat.cast_inv_le_one N)).congr (one_smul ..) (by match_scalars; field)
  exact ⟨fun θ => iff.2 (Grand.GradedComplexes.nil_iff.2 ⟨k, (kills_cuts ((F.gentle unit).mono (by linarith [Real.two_le_pi])) z θ).2⟩),
    fun x e n => by rw [← mul_smul, Subtype.ext e]; exact (iff.1 on).same _⟩

theorem HasWall.strict (w : HasWall X h N z v) (l : Z ≤ z) (pv : 0 ≤ v) (supp : IsSupport σ (ObjectLiesOn Z)) (add : (theory H Y).Additive ((theory H Y).LiesOn Z) t)
    (null : ∀ M, (theory H Y).LiesOn Z M → (theory H Y).LiesOn v M → t M = 0) (θ : ℝ) {ψ φ : ℝ} (b : σ.Between ψ φ E) (on : ObjectLiesOn Z E)
    (kill : (theory H Y).Kills (k • N • z) (ob E)) (angle : -(3 / 2) ≤ θ ∧ θ + 1 / 20 ≤ ψ ∧ ψ ≤ φ ∧ φ ≤ 2 / 5) :
    ∃ Q, ObjectLiesOn Z Q ∧ σ.Between θ (φ + 1 / 20) Q ∧ (∃ w : Deg H, w.1 = z - z ⊓ v ∧ Small X h (N • w) ∧ Killed (N • w) Q) ∧ Inherits (ObjectLiesOn Z) E Q ∧
      IsShare σ E Q h (supportFrameCostConst d) ((290 * supportFrameCostConst d ^ 2) ^ (2 * (k + 1))) (Y.all.rich H) ∧ |t (ob E)| ≤ (k + 1) * |t (ob Q)| := by
  obtain ⟨leg, x, y, u, rfl, ey, eu, -, s, s'⟩ := id w
  have px := nsmul_nonneg leg.nonneg N
  have py : 0 ≤ (N • y).1 := nsmul_nonneg ((le_inf leg.nonneg pv).trans ey.ge) N
  have e (n : ℕ) : ((Y.all.cox H).form (N • y) * (Y.all.cox H).form (N • u)) ^ n = (Y.all.cox H).form (n • N • x) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ n, (Y.all.cox H).form_smul (g := N • x) px, ← (Y.all.cox H).form_add (g' := N • u) py
      (nsmul_nonneg ((sub_nonneg.2 inf_le_left).trans eu.ge) N), ← nsmul_add, show y + u = x from Subtype.ext (by simp [ey, eu])]
  obtain ⟨Q, a, b, c, k⟩ := exists_strict (τ := (t <| ob ·)) (y := (Y.all.cox H).form (N • y)) (z := (Y.all.cox H).form (N • u)) F supp s s'
    (fun n E o => by rw [e]; exact (w.support F N0 (o.mono fun p _ => l p)).2 x rfl n) (fun _ _ _ e => add (Cox.ext_ob_iff_isExt.2 e))
    (fun Q o z => null _ o ((killed_liesOn py z).of_le N fun p _ => (nsmul_le_nsmul_right (ey.le.trans inf_le_right p) N).trans_eq (nsmul_eq_mul ..))) angle k on b <| by
      rw [e]; exact Killed.mono (G := k • N • x) (((Y.all.cox H).killed_ord (nsmul_nonneg px k)).1 kill) (nsmul_nonneg px k) (nsmul_le_nsmul_left px k.le_succ)
  exact ⟨Q, a, b, ⟨u, eu, s', c⟩, k⟩

theorem exists_transform (w : HasWall X h N z v) (w' : HasWall X h N z' v) (eZ : z ⊓ z' = Z) (pv : 0 ≤ v) (dZ : Z ∈ (theory H Y).Div) (dG : (Z - v) ⊔ 0 ∈ (theory H Y).Div)
    (add : (theory H Y).Additive ((theory H Y).LiesOn Z) t) (null : ∀ M, (theory H Y).LiesOn Z M → (theory H Y).LiesOn v M → t M = 0)
    (b : σ.Between (-(Real.pi / 4)) (1 / 4) E) (kill : (theory H Y).Kills (k • N • Z) (ob E)) : ∃ Q, ObjectLiesOn Z Q ∧ IsShare σ E Q h (supportFrameCostConst d) (wallCostConstant d k) (Y.all.rich H) ∧
      (theory H Y).Kills (N • ((Z - v) ⊔ 0 + (Z - v) ⊔ 0)) (ob Q) ∧ |t (ob E)| ≤ (k + 1) ^ 2 * |t (ob Q)| := by
  subst eZ
  have := Real.pi_le_four
  have eff {x : Deg H} (p : 0 ≤ x.1) : (theory H Y).Eff x.1 := ⟨(div_theory H Y).ge x.2, p⟩
  obtain ⟨⟨-, x, -, -, rfl, -⟩, -, x', -, -, rfl, -⟩ := And.intro w w'
  have supp : IsSupport σ (ObjectLiesOn (x.1 ⊓ x'.1)) := ⟨Cox.on (K := Y.all.cox H) (reg := Y.all.regular H) (R := Y.Cᵐᵒᵖ) _,
    fun g o => Eq.subst (motive := (theory H Y).LiesOn _) (Cox.twist_eq (K := Y.all.cox H) (reg := Y.all.regular H) (g := g)) ((thick_liesOn _).twist _ o), fun θ o =>
      ((w.support F N0 (on_left _ o)).1 θ).inf ((w'.support F N0 (on_right _ o)).1 θ) (eff w.1.nonneg) (eff w'.1.nonneg) dZ⟩
  have killed {u} (l : x.1 ⊓ x'.1 ≤ u) := (theory H Y).kills_mono kill fun p _ => nsmul_le_nsmul_right (nsmul_le_nsmul_right l N) k p
  have p' : 0 ≤ (k • N • x').1 := nsmul_nonneg (nsmul_nonneg w'.1.nonneg N) k
  obtain ⟨A, oA, bA, ⟨u, eu, s, kA⟩, iA, sA, lA⟩ := w.strict F N0 inf_le_left pv supp add null (-(5 / 4)) (ψ := -1) (φ := 1 / 4) b.mono
    (kill.liesOn.of_le (k * N) (by simp [mul_assoc])) (killed inf_le_left) (by norm_num)
  obtain ⟨Q, oQ, -, ⟨u', eu', -, kQ⟩, -, sQ, lQ⟩ := w'.strict (k := k) F N0 inf_le_right pv supp add null (-(3 / 2)) bA oA (((Y.all.cox H).killed_ord p').2
    (iA _ (fun _ o => (w'.support F N0 (on_right _ o)).2 x' rfl k) (((Y.all.cox H).killed_ord p').1 (killed inf_le_right)))) (by norm_num)
  have a : 0 ≤ (N • u).1 := nsmul_nonneg ((sub_nonneg.2 inf_le_left).trans eu.ge) N
  have a' : 0 ≤ (N • u').1 := nsmul_nonneg ((sub_nonneg.2 inf_le_left).trans eu'.ge) N
  have e : (N • u).1 ⊓ (N • u').1 = N • ((x.1 ⊓ x'.1 - v) ⊔ 0) := funext fun p => by
    change min (N • u.1 p) (N • u'.1 p) = N • max (min (x.1 p) (x'.1 p) - v p) 0
    simp only [nsmul_eq_mul, ← mul_min_of_nonneg _ _ (N.cast_nonneg (α := ℝ)), eu, eu', Pi.inf_apply, Pi.sub_apply]
    congr 1; clear * -; grind
  have dead := (theory H Y).kills_inf (eff a) (eff a') (e ▸ nsmul_mem dG N) (((Y.all.cox H).killed_ord a).2 (sQ.kills s kA)) (((Y.all.cox H).killed_ord a').2 kQ)
  rw [e, two_smul, ← nsmul_add] at dead
  exact ⟨Q, oQ, sA.trans sQ (by positivity) (by positivity), dead, by grw [lA, lQ, sq, mul_assoc]⟩

end FormsAsCovers.Summit.Hecke
