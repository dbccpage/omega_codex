import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Forest
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Flatness
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.FlatGraphs.Basic

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory MulOpposite
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {I A B κ : Type} {t : ℝ}

section

variable {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] {L : Label K P Γ H}
  {μ ν : Line P Γ H}

theorem _root_.SteinbergRankThree.Lam.Label.lat_bulk [IsLamination P Γ H] (j ρ t) : L.lat j (bulk t * ρ) = deep (-t) (L.lat j ρ) := by
  have h {s t ρ} (e : t + s = 0) : deep s (L.lat j ρ) ≤ L.lat j (bulk t * ρ) := fun _ m => by
    obtain ⟨c, l, y, k, rfl⟩ := mem_deep.1 m; exact L.smul_mem_lat k (eq_neg_of_add_eq_zero_left e ▸ l)
  exact (deep_le_iff.1 ((h (neg_add_cancel t)).trans_eq (by rw [← mul_assoc, ← bulk_add, neg_add_cancel, bulk_zero, one_mul]))).antisymm (h (add_neg_cancel t))

theorem Line.cocycle_congr (e : ∀ γ z, μ.factor γ z = ν.factor γ z) : μ.cocycle (σ := σ) = ν.cocycle := by ext; simp [e]

theorem Line.weight_mono (l : μ.log ≤ ν.log) (t) : μ.weight (σ := σ) t ≤ ν.weight t := fun _ g z => pow_le_pow_left' (Torus.rpow_le_iff.2 (l g z)) _

theorem Line.exists_weight_le [IsLamination P Γ H] (e : ∀ γ z, μ.factor γ z = ν.factor γ z) (w) :
    ∃ t, ∀ᶠ i : σ in σ.𝒰, ∀ g z, μ.weight w i g z ≤ size t i * ν.weight w i g z := by
  obtain ⟨n, l⟩ := (Line.isVertical (μ := μ - ν) (by simp [e])).exists_le
  refine ((IsCount.expo (σ := σ) w).pow_le_size ((ℓ : ℝ≥0) ^ (n : ℝ))).imp fun t u => u.mono fun i u g z => ?_
  rw [← sub_add_cancel μ ν, add_weight]
  exact mul_le_mul_left ((pow_le_pow_left' (Torus.rpow_le_iff.2 (le_of_abs_le (l g z))) _).trans u) _

theorem Line.cocycle_natCast (k : ℕ) : (μ.cocycle (σ := σ) k).Same ((k • μ).cocycle 1) := fun _ => (eventually_exponent_nat_mul k 1).mono fun _ h => by
  rw [mul_one] at h; ext; simp [h, pow_mul]

theorem Line.weight_natCast (k : ℕ) : Akin (μ.weight (σ := σ) k) ((k • μ).weight 1) := .of_eq <| (eventually_exponent_nat_mul k 1).mono fun _ h _ _ => by
  rw [mul_one] at h; rw [weight, weight, h, pow_mul, ω, ω, log_nsmul, mul_comm, NNReal.rpow_mul_natCast]

variable [TatePeriod]

@[simps] def Line.Nef.twist (n : μ.Nef) (t : ℝ) : twists σ P Γ H := ⟨(μ.cocycle t, μ.weight t), Submonoid.subset_closure ⟨t, .inl ⟨μ, n, rfl⟩⟩⟩

@[simps] def Twist.Setup.smoothTwist [Fintype I] {τ : Twist K} (X : τ.Setup L I) (n : I × Fin 2 → ℕ) : twists σ P Γ H :=
  ⟨(∏ b, (X.y b.1 b.2).cocycle (n b), ∏ b, (X.y b.1 b.2).weight (n b)), by
    rw [prod_mk_prod]; exact prod_mem fun _ _ => Submonoid.subset_closure ⟨_, .inr (.inl ⟨_, rfl⟩)⟩⟩

theorem twists.isFair_of_mem_twists [IsLamination P Γ H] (x : twists σ P Γ H) : IsNefApproximable x.1.1 x.1.2 := by
  obtain ⟨x, m⟩ := x
  induction m using Submonoid.closure_induction with dsimp only
  | mem _ h => obtain ⟨t, ⟨μ, n, rfl⟩ | ⟨u, rfl⟩ | rfl⟩ := h; exacts [n.isFair_of_nef t, u.isFair_character t, IsNefApproximable.bulk t]
  | one => rw [Prod.fst_one, Prod.snd_one]; exact IsNefApproximable.one
  | mul _ _ _ _ a b => rw [Prod.fst_mul, Prod.snd_mul]; exact a.mul b

variable (L) in
structure _root_.SteinbergRankThree.Lam.Label.IsFamily (N : twists σ P Γ H → Submodule (UnitBallSubring₆ K) L.Fun) : Prop where
  le_deep {x y : twists σ P Γ H} {t} : x.1.1.Same y.1.1 → (∀ᶠ i in σ.𝒰, ∀ g z, x.1.2 i g z ≤ size t i * y.1.2 i g z) → N x ≤ deep (-t) (N y)
  raises {x y : twists σ P Γ H} {Φ s} : L.Raises Φ y.1.1 y.1.2 → s ∈ N x → Φ s ∈ N (x * y)

end

abbrev pencilDegrees [TatePeriod] [Fintype I] (a : (weights I).nef) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (a.1.2 i).toNat

namespace ThickGraphForest

variable [Fintype A] (D : ThickGraphForest σ A κ)

theorem mono_le (F) : D.mono F ≤ D.mono ∅ := mul_le_mul_right (Finset.prod_le_one fun _ _ => logWeight_le_one _ _ _) _

variable [TatePeriod] [Fintype B] {L : Label K (Pt A B) (ProductGroup A B) (Tr A B)} {w : A → ℝ} {𝔉 𝔊 : Finset (Finset κ)} {x y : twists σ (Pt A B) (ProductGroup A B) (Tr A B)}

@[simp] theorem testLattices_empty : D.forestLattices L w ∅ = ⊥ := rfl
theorem testLattices_singleton (F x) : D.forestLattices L w {F} x = L.lat (Sheaf.cocycle B w * x.1.1) (Sheaf.weight B w (D.mono F) * x.1.2) := congrFun Finset.sup_singleton x
theorem testLattices_union [DecidableEq κ] : D.forestLattices L w (𝔉 ∪ 𝔊) = D.forestLattices L w 𝔉 ⊔ D.forestLattices L w 𝔊 := Finset.sup_union

theorem testLattices_apply (𝔉 x) : D.forestLattices L w 𝔉 x = ⨆ F ∈ 𝔉, L.lat (Sheaf.cocycle B w * x.1.1) (Sheaf.weight B w (D.mono F) * x.1.2) := by
  rw [forestLattices, Finset.sup_apply, Finset.sup_eq_iSup]; rfl

theorem testLattices_le_singleton_empty : D.forestLattices L w 𝔉 ≤ D.forestLattices L w {∅} := fun x => by
  rw [testLattices_apply, testLattices_singleton]
  exact iSup₂_le fun F _ => L.lat_mono (.of_forall fun i g z => mul_le_mul_left (mul_le_mul_left (mul_le_mul_right (D.mono_le F ..) _) _) _)

theorem testLattices_le_deep (e : x.1.1.Same y.1.1) (l : ∀ᶠ i in σ.𝒰, ∀ g z, x.1.2 i g z ≤ size t i * y.1.2 i g z) :
    D.forestLattices L w 𝔉 x ≤ deep (-t) (D.forestLattices L w 𝔉 y) := by
  rw [testLattices_apply, testLattices_apply]
  refine iSup₂_le fun F m => .trans ?_ (deep_mono le_rfl (le_biSup _ m))
  rw [← L.lat_bulk, L.lat_congr (.mul (.refl _) e) (.refl _)]
  exact L.lat_mono (l.mono fun i l g z => (mul_le_mul_right (l g z) _).trans_eq (mul_left_comm ..))

theorem mem_testLattices_mul_of_raises {Φ s} (g : ∀ F, IsNearWeight (Sheaf.weight B w (D.mono F))) (r : L.Raises Φ y.1.1 y.1.2) (m : s ∈ D.forestLattices L w 𝔉 x) :
    Φ s ∈ D.forestLattices L w 𝔉 (x * y) := by
  suffices D.forestLattices L w 𝔉 x ≤ (D.forestLattices L w 𝔉 (x * y)).comap (Φ.restrictScalars _) from this m
  rw [testLattices_apply, testLattices_apply]
  exact iSup₂_le fun F k s m => Submodule.mem_comap.2 <| Submodule.mem_iSup_of_mem F (Submodule.mem_iSup_of_mem k (by simpa [mul_assoc] using r.lat ((g F).mul (twists.isFair_of_mem_twists x).near) m))

theorem exists_testLattices_twist_le_deep {μ ν : ProductLine A B} (m : μ.Nef) (n : ν.Nef) (e : ∀ γ z, μ.factor γ z = ν.factor γ z) (v) :
    ∃ t, ∀ 𝔉 x, D.forestLattices L w 𝔉 (m.twist v * x) ≤ deep t (D.forestLattices L w 𝔉 (n.twist v * x)) :=
  let ⟨t, l⟩ := Line.exists_weight_le (σ := σ) e v
  ⟨-t, fun _ _ => D.testLattices_le_deep (by simp [Line.cocycle_congr e, Cocycle.Same.refl])
    (l.mono fun _ l g z => (mul_le_mul_left (l g z) _).trans_eq (mul_assoc ..))⟩

theorem isFamily (g : ∀ F, IsNearWeight (Sheaf.weight B w (D.mono F))) : L.IsFamily (D.forestLattices L w 𝔉) := ⟨D.testLattices_le_deep, D.mem_testLattices_mul_of_raises g⟩

end ThickGraphForest
end SteinbergRankThree.Bundles
