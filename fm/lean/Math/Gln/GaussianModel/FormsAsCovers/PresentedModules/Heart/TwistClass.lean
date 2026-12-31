import Gln.GaussianModel.FormsAsCovers.PresentedModules.Heart.StabilityCondition
import Gln.GaussianModel.FormsAsCovers.PresentedModules.Heart.ConvolutionInverse
import Gln.GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.HeartCrossingNumbers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Language
open CategoryTheory Limits Real Filter Topology Finset RamanujanBound RamanujanBound.Axes RamanujanBound.Descent GenericFibreTheory.Rational GenericFibreTheory.Test
open FormsAsCovers.Hall.Angles.Ordinary (Coeffs idealBound)
open FormsAsCovers.Hall.Angles.Regular (Divisible speed)
open FormsAsCovers.Shear (tw twAdd twZero)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R] (d : Divisible 𝔸) {t : 𝔸.Mod R → ℝ}

theorem hl_apply_twist_eq (V : Ordinary 𝒜) (X : 𝔸.Mod R) (a j) : (V.apply ((tw 𝔸 R a).obj X)).obj.hl 0 j = (V.apply X).obj.hl a j := by
  obtain ⟨e⟩ := V.apply_twist (X := (tw 𝔸 R a).obj X) a ((Model.twist a).on X.obj.complexIso)
  obtain ⟨f⟩ := V.apply_twist (X := X) 0 (((𝔸.twistZero R).app _).symm ≪≫ (Model.twist 0).on X.obj.complexIso)
  rw [Large.cohomologyLength_congr₂ (e ≪≫ ((𝔸.twistQ R a).app _).symm), Large.cohomologyLength_congr₂ (f ≪≫ ((𝔸.twistQ R 0).app _).symm)]
  exact (cohomologyLength_twist₂ ..).trans (Eq.trans (by rw [zero_add, add_zero]) (cohomologyLength_twist₂ ..).symm)

theorem exists_norm_eq (X : 𝔸.Mod R) : ∃ J : Finset ℤ, ‖X‖ = ∑ n ∈ range (r + 1), ∑ j ∈ J, (X.obj.hl (n • 𝔸.h) j).toReal := by
  choose N z using fun n : ℕ => Large.exists_degrees X.2 (n • 𝔸.h)
  obtain ⟨N, z⟩ : ∃ N : ℕ, ∀ j : ℤ, N < |j| → ∀ n ≤ r, X.obj.hl (n • 𝔸.h) j = 0 :=
    ⟨(Iic r).sup N, fun j l n k => z n j (lt_of_le_of_lt (Nat.cast_le.2 (le_sup (mem_Iic.2 k))) l)⟩
  refine ⟨Icc (-N) N, (congrArg ENNReal.toReal ((X.obj.esize_eq N z).trans <| sum_congr rfl fun n m =>
    tsum_eq_sum (s := Icc (-N : ℤ) N) fun j k => z j (by grind) n (by grind))).trans ?_⟩
  rw [ENNReal.toReal_sum fun n _ => ENNReal.sum_ne_top.2 fun j _ => Large.cohomologyLength_ne_top₂ X.2 (n • 𝔸.h) j]
  exact sum_congr rfl fun _ _ => ENNReal.toReal_sum fun j _ => Large.cohomologyLength_ne_top₂ X.2 _ j

def along (t : 𝔸.Mod R → ℝ) (X : 𝔸.Mod R) (a : ℚ≥0) : ℝ := t ((tw 𝔸 R (d.deg a)).obj X)

theorem along_tw (add : TriAdditive t) (X) (b : ℚ≥0) : along d t ((tw 𝔸 R (d.deg b)).obj X) = fun a => along d t X (a + b) :=
  funext fun _ => add.iso (twAdd (by simp [add_comm]) X)

theorem along_mem (add : TriAdditive t) (X) : along d t X ∈ polys r := fun a => by
  have z : (fun t X => t ((tw 𝔸 R (d.deg (1 * a))).obj X) - t X)^[r + 1] t = 0 := (d.setting R one_pos).dies a add
  rw [one_mul] at z
  generalize r + 1 = k at z ⊢
  induction k generalizing t with
  | zero => exact congrArg (along d · X) z
  | succ k ih =>
    refine Eq.trans (congrArg (fwdDiff a)^[k] (funext fun b => ?_)) (ih ((add.comp (tw 𝔸 R (d.deg a))).sub add) z)
    exact congrArg (· - _) (add.iso (twAdd (by simp) X)).symm

theorem exists_measure (V : Ordinary 𝒜) (h : V.IsIn (d.deg '' Set.Ici 0)) : ∃ μ : (ℚ≥0 → ℝ) →ₗ[ℝ] ℝ,
    ∀ {R : Type} [Ring R] [BigLength R] {t : 𝔸.Mod R → ℝ}, TriAdditive t → ∀ X, t (V.apply X) = μ (along d t X) := by
  induction V with
  | nil => exact ⟨.proj 0, fun add X => (add.iso (twZero (by simp) X)).symm⟩
  | cons x V ih =>
    obtain ⟨⟨a, b⟩, h⟩ := List.forall_mem_cons.1 h
    obtain ⟨μ, ih⟩ := ih h
    have sum {A : Mat_ (Deg 𝒜)} (m : ∀ i, (A.X i).g ∈ d.deg '' Set.Ici 0) : ∃ μ : (ℚ≥0 → ℝ) →ₗ[ℝ] ℝ,
        ∀ {R : Type} [Ring R] [BigLength R] {t : 𝔸.Mod R → ℝ}, TriAdditive t → ∀ X, t (Ordinary.apply V (((onMod 𝔸 R).obj A).obj X)) = μ (along d t X) := by
      choose q p e using m
      refine ⟨∑ i, μ ∘ₗ .funLeft ℝ ℝ fun a => a + ⟨q i, p i⟩, fun {R _ _ t} add X => ?_⟩
      have add' : TriAdditive fun X : 𝔸.Mod R => t (Ordinary.apply V X) := fun _ _ _ h => add (apply_ext V h)
      have sum {t : 𝔸.Mod R → ℝ} (add : TriAdditive t) (n) (f : Fin n → 𝔸.Mod R) : t (⨁ f) = ∑ i, t (f i) := by
        induction n with
        | zero => exact add.zero ((IsZero.iff_id_eq_zero (⨁ f)).2 (biproduct.hom_ext _ _ nofun))
        | succ n ih => rw [add.iso (finIso f), add.biprod, ih, Fin.sum_univ_succ, add_comm]
      rw [add'.iso (matSum (onMod 𝔸 R ⋙ (evaluation _ _).obj X) A ≪≫ (biproduct.reindex (Fintype.equivFin A.ι).symm _).symm : ((onMod 𝔸 R).obj A).obj X ≅ _),
        sum add', LinearMap.sum_apply, ← (Fintype.equivFin A.ι).symm.sum_comp]
      refine sum_congr rfl fun i _ => (add'.iso ((onModIso 𝔸 R _).app X)).trans ((ih add _).trans (congrArg μ ?_))
      rw [← e]; exact along_tw d add X ⟨_, p _⟩
    obtain ⟨⟨α, a⟩, β, b⟩ := And.intro (sum a) (sum b)
    refine ⟨β - α, fun {R _ _ t} add X => ?_⟩
    rw [LinearMap.sub_apply, ← a add, ← b add, add (apply_ext V (ext_cone (((onMod 𝔸 R).map x.hom).app X))), add_sub_cancel_left]; rfl

namespace Angles
variable {d} (Λ : Angles d) {θ : ℝ} (m : |θ| < π / 2)

theorem exists_norm_le (c : Coeffs) (X : 𝔸.Mod c.R) : ∃ C, ∀ i, Λ.w m i * ‖(Λ.V m i).apply X‖ ≤ C := by
  refine ⟨∑ n ∈ range (r + 1), 2 * (Λ.τ c).mass ((tw 𝔸 c.R (n • 𝔸.h)).obj X), fun i => ?_⟩
  obtain ⟨J, e⟩ := exists_norm_eq ((Λ.V m i).apply X)
  rw [e, mul_sum]
  refine sum_le_sum fun n _ => ?_
  simp only [← hl_apply_twist_eq _ X (n • 𝔸.h)]
  generalize (tw 𝔸 c.R _).obj X = Y
  have a := (sum_le_sum fun _ _ => le_abs_self _).trans (Λ.total c m i Y J)
  have b := Hall.Angles.Ordinary.sum_rk_le (Λ.τ c) θ Y (J.map (Equiv.subRight (middle r)).toEmbedding)
  have l : 1 / (i + 1 : ℝ) * (Λ.τ c).mass Y ≤ _ := mul_le_of_le_one_left (Stability.mass_nonneg ..) (div_le_one_of_le₀ (by simp) (by positivity))
  simp only [sum_sub_distrib, Stability.rk_shift, ← mul_sum, sum_map, Equiv.coe_toEmbedding, Equiv.subRight_apply] at a b
  linarith

def ofK (t : 𝔸.Mod R → ℝ) (X : 𝔸.Mod R) : ℝ := limUnder (hyperfilter ℕ) fun i => Λ.w m i * t ((Λ.V m i).apply X)

theorem tendsto_ofK {c t L} (h : Shear.IsTest (Λ.τ c) t L) (X) : Tendsto (fun i => Λ.w m i * t ((Λ.V m i).apply X)) (hyperfilter ℕ) (𝓝 (Λ.ofK m t X)) := by
  obtain ⟨⟨C, l⟩, K, p, size⟩ := And.intro (Λ.exists_norm_le m c X) Λ.size
  refine tendsto_nhds_limUnder (((isCompact_Icc (a := -(|L| * K * C)) (b := |L| * K * C)).ultrafilter_le_nhds' ((hyperfilter ℕ).map _)
    (univ_mem' (f := (hyperfilter ℕ : Filter ℕ)) fun i => abs_le.1 ?_)).imp fun _ => And.right)
  beta_reduce
  grw [abs_mul, (h.mono (le_abs_self L)).bound, (size c _).1, ← l i, NNReal.abs_eq]; linarith

variable [Module ℝ G]

theorem exists_class (A : Tests.Ample 𝔸) {c : Coeffs} {F : 𝔸.Mod c.R} {q} (ne : F.obj.chi (d.deg q) ≠ 0) : ∃ x : ℕ →₀ ℝ, ∀ c t L,
    Shear.IsTest (Λ.τ c) t L → ∀ X, t X = x.sum fun n x => x * Λ.ofK centre t ((tw 𝔸 c.R (n • 𝔸.h)).obj X) := by
  have mem (i) : (Λ.V centre i).IsIn _ := ((Λ.exists_terms centre).choose_spec.choose_spec i).1
  choose μ h using fun i => exists_measure d _ (mem i)
  have one : Tendsto (fun i => ((Λ.w centre i : ℝ) • μ i) 1) (hyperfilter ℕ) (𝓝 1) := by
    obtain ⟨⟨H, -, j, V, w⟩, X, x, n, p⟩ := And.intro (Λ.exists_heart c A) (exists_point ne)
    refine ((tendsto_euler H ne).mono_left Nat.hyperfilter_le_atTop).congr fun i => ?_
    have e := IsPoint.apply (n := Pi.single 0 1) (c := x) (X := X) (d := d) (by rwa [altSum_eq_sum (s := {0}) (by simp +contextual), sum_singleton, zpow_zero,
      Pi.single_eq_same, Nat.cast_one, mul_one, mul_one]) ((Set.finite_singleton 0).subset Pi.support_single_subset) (mem i) 0
    rw [h i (additive_chi (d.deg 0)) X, show along d (·.obj.chi (d.deg 0)) X = x • 1 from funext fun a => ((chi_tw ..).trans (p _)).trans (mul_one x).symm, map_smul] at e
    rw [j, V, w, euler, ← mul_left_cancel₀ n e, Even.neg_one_zpow (by simp [middle]), one_mul]; rfl
  refine (exists_inverse r one).imp fun x e c t L test X => (test.1.iso (twZero (by simp) X)).symm.trans (e _ (along_mem d test.1 X) _ fun n => ?_)
  refine (Λ.tendsto_ofK centre test _).congr fun i => ?_
  rw [h i test.1, ← along_tw d test.1, show d.deg (n : ℚ≥0) = n • 𝔸.h by rw [← d.one, ← map_nsmul]; simp]; rfl

theorem regular {A : Rich 𝔸} (Λ : Angles A.divisible) (b : ℕ) : ∀ᶠ q : ℚ in 𝓝 0, ∀ (p : (0 : ℝ) < q) c X, (Λ.τ c).Between (θ - 1) (θ + 1) X →
    ∀ a : ℤ, |a| ≤ b → koszulHomologyLength (A.axes p) 0 ((Λ.explicit c m).limit.obj X) a = 0 := by
  have small (n : ℤ) : ∀ᶠ q : ℚ in 𝓝 0, speed r (idealBound r) * |((n * q : ℚ) : ℝ)| < 1 / 2 :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const one_half_pos
  filter_upwards [(Icc (-(b + r + 5) : ℤ) (b + r + 5)).eventually_all.2 fun n _ => small n] with q small p c X h a l
  refine limit_regular_of_inHeart (A.noZero p) _ fun n k => ?_
  have small := small n (by grind); have h := (Λ.turns c (n * q)).between h; have := pi_gt_three
  rw [show deg (A.axes p) 0 n = A.divisible.deg (n * q) by simp only [deg, Rich.axes_h, Rich.deg_eq]; push_cast; module]
  exact ⟨h.1.mono (by linarith), h.2.mono (by linarith)⟩

end Angles
end FormsAsCovers.Language
