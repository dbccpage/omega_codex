import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.HaarMeasure.SignedFunctionals

noncomputable section
namespace SteinbergRankThree.Bundles.Corner
open Half Lam Set Filter MeasureTheory Function Vertex

variable [Datum] {f : G → ℝ} {b b' : Hs → ℝ} {Z : Set G} {g : G} {z : Hs}

structure IsBump (b : Hs → ℝ) : Prop where
  trop : IsTrop b
  nonneg (z : Hs) : 0 ≤ b z
  bounded : ∃ R, ∀ z, 0 < b z → z ∈ region Hs R

theorem IsBump.inf (h : IsBump b) (k : IsBump b') : IsBump (b ⊓ b') :=
  ⟨h.1.inf k.1, fun z => le_inf (h.2 z) (k.2 z), h.3.imp fun _ r z p => r z (p.trans_le inf_le_left)⟩

theorem isUnitFn_of_orders {θ m} (h : HasOrders θ m) : IsUnitFn θ :=
  ⟨h.1, h.2, fun z => nnnorm_pos.1 (h.3 z ▸ NNReal.rpow_pos (one_pos.trans one_lt_ell))⟩

theorem logb_rpow (t : ℝ) : Real.logb ℓ ((ℓ : NNReal) ^ t : NNReal) = t := by
  simpa using Real.logb_rpow (one_pos.trans one_lt_ell_real) one_lt_ell_real.ne'

theorem neg_affine_mem {d} : d ∈ divisors → (fun z => -affine (d ·) z) ∈ unitLogs Hs := fun ⟨θ, h⟩ =>
  ⟨θ, isUnitFn_of_orders h, funext fun z => by rw [lg, ← coe_nnnorm, h.3, logb_rpow]⟩

theorem isBump_hat (v) : IsBump (hat v) := by
  refine ⟨IsTrop.zero.sup (IsTrop.one.sub (.of_greatest (f := fun (θ : Hs → Cl) z => lg (θ z)) fun R => ?_)), hat_nonneg v, ?_⟩
  · obtain ⟨F, o, e⟩ := exists_spread_eq v R
    have u (θ m) := isUnitFn_of_orders (o θ m).choose_spec
    refine ⟨F, F.finite_toSet, fun θ m => .lg (u θ m), fun z r => ⟨fun θ m => ?_, ?_⟩⟩
    · exact (logb_le_iff (nnnorm_pos.2 ((u θ m).3 z)) (spread_pos ..)).2 ((Finset.le_sup (f := (‖· z‖₊)) m).trans (e r).le)
    · obtain ⟨θ, m, l⟩ := (Finset.le_sup_iff (spread_pos ..)).1 (e r).ge
      exact ⟨θ, m, (logb_le_iff (spread_pos ..) (nnnorm_pos.2 ((u θ m).3 z))).2 l⟩
  · refine (pow_unbounded_of_one_lt (ℓ * height v.pt) one_lt_ell).imp fun R l z p => mem_region_iff_height.2 ?_
    have : spread v.pt z ≤ ℓ := (logb_le_iff (spread_pos ..) (one_pos.trans one_lt_ell)).1
      (le_of_lt (by simpa [hat, Real.logb_self_eq_one one_lt_ell_real] using p))
    grw [height_le_spread v.pt, this, l.le]

def box (f : G → ℝ) (b : Hs → ℝ) (g : G) (z : Hs) : ℝ := ∑ᶠ γ : Γ, f (γ • g) * b (γ • z)

theorem box_smul (γ : Γ) (f b g z) : box f b (γ • g) (γ • z) = box f b g z := by
  simpa [box, mul_smul] using finsum_comp_equiv (.mulRight γ) (f := fun γ : Γ => f (γ • g) * b (γ • z))

theorem box_comp (γ : Γ) (f b) : box (fun g => f (γ • g)) (fun z => b (γ • z)) = box f b := by
  ext g z; simpa [box, mul_smul] using finsum_comp_equiv (.mulLeft γ) (f := fun γ : Γ => f (γ • g) * b (γ • z))

namespace IsBump
variable (h : IsBump b)
include h

theorem pos {x : ℝ} (n : x * b z ≠ 0) : 0 < b z := (h.2 z).lt_of_ne' (right_ne_zero_of_mul n)

theorem finite (s : HasCompactSupport f) (g z) : (support fun γ : Γ => f (γ • g) * b (γ • z)).Finite :=
  let ⟨R, r⟩ := h.3; let ⟨R', m⟩ := exists_region z
  (finite_moves (P := Hs) (isCompact_singleton (x := g)) s R' R).subset fun _ n =>
    ⟨⟨g, rfl, subset_tsupport f (left_ne_zero_of_mul n)⟩, z, m, r _ (h.pos n)⟩

theorem isVertical (m : MeasurableSet Z) (c : IsCompact (closure Z)) : IsVertical Γ (box (Z.indicator 1) b) :=
  let ⟨_, r⟩ := h.3
  isVertical_finsum (φ := fun g z => Z.indicator 1 g * b z) (fun R => ((IsStep.const (1 : ℝ)).indicator m).map fun a (z : region Hs R) => a * b z)
    (fun g => by by_cases g ∈ Z <;> simp [*, h.1, IsTrop.zero]) c
    fun _ _ n => ⟨subset_closure (mem_of_indicator_ne_zero (left_ne_zero_of_mul n)), r _ (h.pos n)⟩

theorem box_nonneg : 0 ≤ box (Z.indicator 1) b := fun _ _ => finsum_nonneg fun _ => mul_nonneg (indicator_nonneg (by simp) _) (h.2 _)

theorem exists_smul (n : box (Z.indicator 1) b g z ≠ 0) : ∃ γ : Γ, γ • g ∈ Z ∧ 0 < b (γ • z) :=
  (not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero n)).imp fun _ n => ⟨mem_of_indicator_ne_zero (left_ne_zero_of_mul n), h.pos n⟩

theorem fine_box (k : IsBump b') : ∀ᶠ Z in fine G, ∀ g ∈ Z, ∀ z, 0 < b z → box (Z.indicator 1) b' g z = b' z := by
  obtain ⟨R, r⟩ := h.3
  obtain ⟨S, s⟩ := k.3
  refine (fine_alone Hs Γ G (R ⊔ S)).mono fun Z a g m z p => (finsum_eq_single _ 1 fun γ => Not.imp_symm fun n => ?_).trans (by simp [m])
  exact a γ g m (mem_of_indicator_ne_zero (left_ne_zero_of_mul n)) z (region_mono le_sup_left (r z p)) (region_mono le_sup_right (s _ (k.pos n)))

theorem fine_inf (k : IsBump b') : ∀ᶠ Z in fine G, box (Z.indicator 1) (b ⊓ b') = box (Z.indicator 1) b ⊓ box (Z.indicator 1) b' := by
  filter_upwards [h.fine_box h, h.fine_box k, h.fine_box (h.inf k)] with Z u v w
  ext g z
  by_cases e : ∃ γ : Γ, γ • g ∈ Z ∧ 0 < b (γ • z)
  · obtain ⟨γ, m, p⟩ := e
    simp only [Pi.inf_apply, ← box_smul γ _ _ g z, u _ m _ p, v _ m _ p, w _ m _ p]
  · rw [Pi.inf_apply, Pi.inf_apply, Not.imp_symm h.exists_smul e, inf_of_le_left (show (0 : ℝ) ≤ _ from k.box_nonneg g z)]
    exact Not.imp_symm (fun n => ((h.inf k).exists_smul n).imp fun _ a => ⟨a.1, a.2.trans_le inf_le_left⟩) e

theorem isCharge {L C} (n : NormLe univ L C) : IsCharge fun f => L (box f b) where
  add s t := by
    rw [← map_add]; refine congrArg L (funext₂ fun g z => ?_)
    simpa only [box, Pi.add_apply, add_mul] using finsum_add_distrib (h.finite s g z) (h.finite t g z)
  smul c f := (congrArg L (funext₂ fun g z => by simp [box, mul_finsum, mul_assoc])).trans (L.map_smul c _)
  le {K} c := by
    obtain ⟨N, l⟩ := (h.isVertical c.measurableSet c.closure).exists_le
    refine ⟨C * N, fun f M p s k => (n _ (N * M) (by positivity) fun ⟨g, z⟩ _ => ?_).trans_eq (mul_assoc ..).symm⟩
    have a (f) (s : ∀ g ∉ K, f g = 0) (k : ∀ g, |f g| ≤ M) : box f b g z ≤ N * M := by
      grw [← le_of_abs_le (l g z), box, box, finsum_mul]
      refine finsum_le_finsum (h.finite (.intro c s) g z) ((h.finite (f := K.indicator 1) (.intro c (by simp +contextual)) g z).subset
        fun _ => left_ne_zero_of_mul) fun γ => ?_
      by_cases m : γ • g ∈ K
      · simpa [m, mul_comm] using mul_le_mul_of_nonneg_right (le_of_abs_le (k (γ • g))) (h.2 (γ • z))
      · simp [m, s]
    exact abs_le'.2 ⟨a f s k, by simpa [box, finsum_neg_distrib] using a (-f) (by simpa using s) (by simpa using k)⟩

end IsBump
end SteinbergRankThree.Bundles.Corner
