import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.TopForm
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.HaarMeasure.TranslateSum
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.HaarMeasure.TripleProducts

noncomputable section
namespace SteinbergRankThree.Bundles.Corner
open Half Lam Set Filter MeasureTheory Function Vertex
open scoped MatrixGroups

variable [Datum] {s : SL(3, ℚ_[ℓ])} {z : Hs}

theorem type_sl_corner (s : SL(3, ℚ_[ℓ])) (k) : (corner s.toGL k).type = k.1 := by simp [type_corner]

theorem typeHat_smul (s : SL(3, ℚ_[ℓ])) (k z) : typeHat k (s • z) = typeHat k z := by simp [typeHat, Hs.sl_smul, affine_smul, type_smul]

theorem typeHat_eq (h : s⁻¹ • z ∈ chamber) (k : Fin 3) : typeHat k.1 z = hat (corner s.toGL k) z := by
  have : ∀ j k : Fin 3, (j.1 : ZMod 3) = k.1 ↔ j = k := by decide
  rw [Hs.sl_smul, map_inv] at h
  simp [typeHat, affine_eq h, type_sl_corner, this]

theorem _root_.SteinbergRankThree.Bundles.isVertical_typeHat (k) : IsVertical Γ fun _ : G => typeHat k := by
  refine ⟨fun γ _ => typeHat_smul (Γ.toSL γ) k, fun _ => .const _, fun _ => .of_locally fun R =>
    ⟨_, .sum (s := (finite_hat R).toFinset) (φ := fun v z => (if v.type = k then 1 else 0) * hat v z) fun v _ => ?_,
      fun z m => finsum_eq_sum_of_support_subset _ fun v n => (Finite.mem_toFinset _).2 ⟨z, m, right_ne_zero_of_mul n⟩⟩⟩
  split_ifs <;> simp [IsTrop.zero, (isBump_hat v).1]

theorem hat_corner_one (h : s⁻¹ • z ∈ chamber) (k) : hat (corner 1 k) z = if corner s.toGL k = corner 1 k then typeHat k.1 z else 0 := by
  split_ifs with e
  · rw [typeHat_eq h, e]
  rw [Hs.sl_smul, map_inv] at h
  refine e.imp_symm fun n => ?_
  obtain ⟨j, e⟩ := smul_mem_chamber_iff.1 h n
  rwa [(by decide : ∀ j k : Fin 3, (j.1 : ZMod 3) = k.1 → j = k) j k (by simpa [type_corner] using congrArg type e)] at e

def bump (c : Fin 3 → Vertex) : Hs → ℝ := hat (c 0) ⊓ hat (c 1) ⊓ hat (c 2)

theorem isBump_bump (c) : IsBump (bump c) := ((isBump_hat _).inf (isBump_hat _)).inf (isBump_hat _)

structure Cornered where
  B : (G → Hs → ℝ) → Line Hs Γ G → Line Hs Γ G → ℝ
  L : (G → Hs → ℝ) →ₗ[ℝ] ℝ
  C : ℝ
  top : IsTopForm polarisation univ B
  norm : NormLe univ L C
  eq (δ) : IsVertical Γ δ → L δ = cornerForm B (fun _ => typeHat 0) (fun _ => typeHat 1) (fun _ => typeHat 2) δ

structure Trial extends Cornered where
  Z : Set G
  measurable : MeasurableSet Z
  bounded : IsCompact (closure Z)

def trials : Filter Trial := comap Trial.Z (fine G)

def Trial.cell (T : Trial) (v : Vertex) : G → Hs → ℝ := box (T.Z.indicator 1) (hat v)

theorem Trial.isVertical (T : Trial) (v) : IsVertical Γ (T.cell v) := (isBump_hat v).isVertical T.measurable T.bounded

def Trial.line (v : Vertex) (T : Trial) : Line Hs Γ G := vert Γ (T.cell v)

theorem Trial.tame (v) (T : Trial) : (T.line v).Tame polarisation := tame_vert ..

def germ (u : Vertex) (μ ν : Trial → Line Hs Γ G) : Germ trials ℝ := ↑fun T : Trial => T.B (T.cell u) (μ T) (ν T)

variable {μ ν : Trial → Line Hs Γ G}

theorem germ_comm (u) (a : ∀ T, (μ T).Tame polarisation) (b : ∀ T, (ν T).Tame polarisation) : germ u μ ν = germ u ν μ :=
  Germ.coe_eq.2 (.of_forall fun T => T.top.comm (T.isVertical u) (a T) (b T))

theorem germ_eq_sum (u) (a : ∀ T, (μ T).Tame polarisation) (b : ∀ T, (ν T).Tame polarisation) (n : Vertex → ℤ) {l} (i : l ∈ unitLogs Hs)
    (e : ∀ T g z, (μ T).log g z = affine (n ·) z + l z) : germ u μ ν = ∑ w ∈ star u, n w • germ u ν (Trial.line w) := by
  simp only [germ_comm u b (Trial.tame _)]
  refine Eq.trans (Germ.coe_eq.2 ?_) (map_sum (Germ.coeAddHom trials) (fun w => n w • fun T : Trial => T.B (T.cell u) (T.line w) (ν T)) _)
  obtain ⟨R, r⟩ := (isBump_hat u).3
  filter_upwards [(fine_trivialOn G polarisation R).comap Trial.Z,
    ((star u).eventually_all.2 fun w _ => (isBump_hat u).fine_box (isBump_hat w)).comap Trial.Z] with T t k
  let x : Line.tame G polarisation := ⟨μ T, a T⟩ - ∑ w ∈ star u, n w • ⟨T.line w, T.tame w⟩
  let β : Line.tame G polarisation →+ ℝ := .mk' (T.B (T.cell u) · (ν T)) fun x y => T.top.add_line (T.isVertical u) x.2 y.2 (b T)
  suffices β x = 0 by simp only [x, map_sub, map_sum, map_zsmul, sub_eq_zero] at this; rw [Finset.sum_apply]; exact this
  refine T.top.trivial (T.isVertical u) (isBump_hat u).box_nonneg ((t x x.2 l i).of_orbit fun y p => ?_) (b T)
  obtain ⟨γ, m, p⟩ := (isBump_hat u).exists_smul (ne_of_gt p)
  refine ⟨γ, m, r _ p, ?_⟩
  have : affine (n ·) (γ • y.2) = ∑ w ∈ star u, n w * T.cell w (γ • y.1) (γ • y.2) :=
    (finsum_eq_sum_of_support_subset _ fun w o => mem_star (S := {v | 0 < hat v (γ • y.2)}) (isSimplex_iff_hat.2 ⟨_, fun _ => id⟩) p
      ((isBump_hat w).pos o)).trans (Finset.sum_congr rfl fun w o => congrArg _ (k w o _ m _ p).symm)
  simp [x, e, this, Trial.line, T.isVertical]

theorem eventually_corner (c : Fin 3 → Vertex) (h : ∀ z, (∀ k, 0 < hat (c k) z) → ∀ k, hat (c k) z = typeHat k.1 z) :
    ∀ᶠ T in trials, T.B (T.cell (c 0)) (T.line (c 1)) (T.line (c 2)) = T.L (box (T.Z.indicator 1) (bump c)) := by
  have b (k) := isBump_hat (c k)
  filter_upwards [((b 0).fine_inf (b 1)).comap Trial.Z, (((b 0).inf (b 1)).fine_inf (b 2)).comap Trial.Z,
    (eventually_all.2 fun k => (b 0).fine_box (b k)).comap Trial.Z] with T u v w
  rw [T.eq _ ((isBump_bump c).isVertical T.measurable T.bounded), bump, v, u]
  refine T.top.eq_cornerForm (a := fun k => T.cell (c k)) (X := fun k _ => typeHat k.1) (fun _ => T.isVertical _)
    (fun _ => isVertical_typeHat _) (fun k => (b k).box_nonneg) fun y _ p k => ?_
  obtain ⟨γ, m, q⟩ := (b 0).exists_smul (p 0).ne'
  have e (k) : T.cell (c k) y.1 y.2 = hat (c k) (γ • y.2) := (box_smul γ ..).symm.trans (w k _ m _ q)
  simp only [e] at p ⊢
  exact (h _ p k).trans (typeHat_smul (Γ.toSL γ) ..)

def triple (u v w : Vertex) : Germ trials ℝ := germ u (Trial.line v) (Trial.line w)

theorem isTriple : IsTriple triple where
  swap u v w := Germ.coe_eq.2 (.of_forall fun T => T.top.swap (T.isVertical u) (T.isVertical v) (T.tame w))
  comm u v w := germ_comm u (Trial.tame v) (Trial.tame w)
  zero {u v w} n := by
    have e (z) : ¬(0 < hat u z ∧ 0 < hat v z ∧ 0 < hat w z) := fun p => n (isSimplex_iff_hat.2 ⟨z, by simpa⟩)
    have b (z) : bump ![u, v, w] z = 0 := le_antisymm (not_lt.1 fun p => e z (by simpa [bump, and_assoc] using p)) ((isBump_bump _).2 z)
    exact Germ.coe_eq.2 ((eventually_corner ![u, v, w] fun z p => (e z ⟨p 0, p 1, p 2⟩).elim).mono fun T k =>
      k.trans ((congrArg T.L (funext₂ fun _ _ => by simp [box, b])).trans T.L.map_zero))
  sum u v d m := (germ_eq_sum (μ := fun _ => 0) u (fun _ => .zero) (Trial.tame v) d (neg_affine_mem m) (by simp)).symm.trans
    (Germ.coe_eq.2 (.of_forall fun T => T.top.trivial (T.isVertical u) (isBump_hat u).box_nonneg .zero (T.tame v)))

theorem isChamber_corner (s) : IsChamber (corner s 0) (corner s 1) (corner s 2) :=
  ⟨⟨s, by simp [insert_subset_iff]⟩, by simp [(corner_injective s).eq_iff]⟩

theorem hat_corner_smul (s : SL(3, ℚ_[ℓ])) (k z) : hat (corner s.toGL k) (s • z) = hat (corner 1 k) z := by
  rw [← hat_smul s.toGL (corner 1 k), smul_corner, mul_one]; rfl

theorem triple_eq (s : SL(3, ℚ_[ℓ])) :
    triple (corner 1 0) (corner 1 1) (corner 1 2) = ↑fun T : Trial => T.L (box (T.Z.indicator 1) (bump (corner s.toGL))) := by
  rw [← isTriple.chamber (isChamber_corner 1) _ _ _ (isChamber_corner s.toGL)]
  refine Germ.coe_eq.2 (eventually_corner _ ((MulAction.surjective s).forall.2 fun z p k => ?_))
  obtain ⟨t, m⟩ := exists_smul_mem_chamber z
  replace p := p k
  rw [hat_corner_smul, hat_corner_one (s := t⁻¹) (by rwa [inv_inv])] at p ⊢
  rw [typeHat_smul]; split_ifs at p ⊢ <;> simp at p ⊢

namespace Cornered
variable (X : Cornered) {f : G → ℝ}

def charge (f : G → ℝ) : ℝ := X.L (box f (bump (corner 1)))

theorem isCharge : IsCharge X.charge := (isBump_bump _).isCharge X.norm

theorem eq_mul {Λ} (h : IsCharge Λ) {x : Trial → ℝ} {A : ℤ} (e : A • triple (corner 1 0) (corner 1 1) (corner 1 2) = ↑x)
    (k : ∀ Z m b, Λ (Z.indicator 1) = x ⟨X, Z, m, b⟩) (c : Continuous f) (s : HasCompactSupport f) : Λ f = A * X.charge f := by
  rw [triple_eq 1, map_one] at e
  refine sub_eq_zero.1 ((h.sub_mul X.isCharge A).eq_zero ((eventually_comap.1 (Germ.coe_eq.1 e)).mono fun Z e m b => sub_eq_zero.2 ?_) c s)
  exact (k Z m b).trans ((e _ rfl).symm.trans (zsmul_eq_mul ..))

theorem charge_smul (γ : Γ) (c : Continuous f) (s : HasCompactSupport f) : X.charge (fun g => f (γ • g)) = X.charge f := by
  have e := X.eq_mul ((isBump_bump (corner (Γ.toSL γ).toGL)).isCharge X.norm) ((one_zsmul _).trans (triple_eq (Γ.toSL γ))) (fun _ _ _ => rfl) c s
  rw [Int.cast_one, one_mul, ← box_comp γ] at e
  simpa only [bump, Pi.inf_apply, Γ.smul_Hs, hat_corner_smul] using! e

end Cornered

theorem exists_degree (v) : ∃ A : ℝ, ∀ (X : Cornered) (L C), NormLe univ L C →
    (∀ δ, IsVertical Γ δ → L δ = X.B δ (polarisation.line G) (polarisation.line G)) →
    ∀ f, Continuous f → HasCompactSupport f → L (box f (hat v)) = A * X.charge f := by
  obtain ⟨m, e⟩ := exists_canon_eq
  have t (_ : Trial) : (polarisation.line G).Tame polarisation := tame_of_mem_powers (line_mem_powers _)
  have k {ν} (b) := germ_eq_sum (ν := ν) v t b (-2 * m ·) (zero_mem _) fun _ _ z => by
    show Real.logb ℓ ((canon z : ℝ) ^ 2) = _
    simp only [Real.logb_pow, e, logb_rpow, Int.cast_mul, affine_mul]; simp
  obtain ⟨A, a⟩ : germ v (fun _ => polarisation.line G) (fun _ => polarisation.line G) ∈
      AddSubgroup.zmultiples (triple (corner 1 0) (corner 1 1) (corner 1 2)) := by
    rw [k t]; refine sum_mem fun w _ => zsmul_mem ?_ _
    rw [k (Trial.tame w)]; exact sum_mem fun _ _ => zsmul_mem (isTriple.mem (isChamber_corner 1) ..) _
  exact ⟨A, fun X L C n l f => X.eq_mul ((isBump_hat v).isCharge n) a fun Z m b => l _ ((isBump_hat v).isVertical m b)⟩

end SteinbergRankThree.Bundles.Corner
