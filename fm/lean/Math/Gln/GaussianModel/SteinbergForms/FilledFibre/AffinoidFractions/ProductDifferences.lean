import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.JetFrames
import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.IncreasingWeights

noncomputable section
namespace SteinbergForms.Filling.Stokes.Make
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small IsProj)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Filling.Stage (Back SectionFractionData Blocks mix)
open Cells (apart above)
open SteinbergForms.Leaf.Potential (lg)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {Y : Set (Pt (m + 1))}
  {V V₀ : Finset Rim} {A₀ A₁ : Leaf.Annulus} {β : Rim →₀ ℝ} {b : Back L} {R : Room L} {D : Divisor (m + 1)} {μ ν s e η : ℝ} {z : Pt (m + 1)}

theorem suits_const (h : Suits A₀ V₀ μ A V β) (p : 0 < μ) (a : ℝ) : ∃ β', Suits A₀ V₀ μ A V β' ∧
    (∀ d : Fin 2 → ℝ, ∀ k ∈ sides V, Sum.elim d β' k = Sum.elim d β k) ∧ ∀ y ∈ A.set 0, baseWeightValuation y β' = baseWeightValuation y β + a := by
  let c : Rim := ⟨A.centre, A.depth, A.pos⟩
  have s (y) (i : y ∈ A.set 0) : ‖y - c.centre‖₊ ≤ Leaf.pw c.depth := by simpa using i.1
  have e (x) (n : x ≠ c) : (β + Finsupp.single c (a / A.depth)) x = β x := by simp [n]
  have v (x) (i : x ∈ V) := e x fun e => by simpa [e, Rim.size, c, p.not_ge] using (h.holds x i).1.1
  refine ⟨β + .single c (a / A.depth), ⟨h.1, h.2, fun x i => v x i ▸ h.holds x i, fun x i => ?_⟩, fun _ => Sum.rec (fun _ _ => rfl) fun k i => v k (by simpa [sides] using i),
    fun y i => by simp [show c.size y = _ from max_eq_right (s y i), c, A.pos.ne']⟩
  obtain rfl | n := eq_or_ne x c
  exacts [.inr (.inr s), h.flat x (by rwa [Finsupp.mem_support_iff, ← e x n, ← Finsupp.mem_support_iff])]

theorem region_coords [f : Fence W] {Q} : region A W Q ⊆ region A (coords m) Q := fun _ i => ⟨⟨i.1.1, fun l k => i.1.2 l (f.subset k)⟩, i.2⟩

theorem eventually_zone [f : Fence W] (h : ∀ c ∈ V, A.Holds μ c) (p : 0 ≤ μ := by positivity) :
    ∀ᶠ X in lists L V, ∀ j, ∀ z ∈ X.piece j, z ∈ A.zone μ W 1 ∧ ∀ D ∈ poles W, low z D = 0 := by
  refine lists_le (eventually_generic (p := fun _ z => z ∈ A.zone μ W 1 ∧ ∀ D ∈ poles W, low z D = 0) fun c i => ?_)
  filter_upwards [generic_zone (h c i), W.eventually_all.2 fun l _ => Leaf.Vertex.generic_wall ((gauss m).over c) l.1 l.2] with z a w
  have o := log_ne_of_mem a.1 p
  have e (l) (i : l ∈ W) : z.wall l.1 l.2 = 1 := by
    have n := f.norm_eq l i; have s := (Roots.size_pos (Shtuka.side_ne o l.1)).le
    obtain ⟨j, -, e⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (‖l.2 ·‖₊)
    replace e : ‖l.2 j‖₊ = 1 := e.symm.trans (NNReal.eq n)
    have := w l i
    rw [show ((gauss m).over c).metric l.1 z = 1 from metric_gauss o _] at this
    simp [gauss] at this
    exact this.trans (le_antisymm (Finset.sup_le fun j _ => NNReal.rpow_le_one ((norm_le_pi_norm l.2 j).trans n.le) s)
      (Finset.le_sup_of_le (Finset.mem_univ j) (by simp [e])))
  exact ⟨⟨a.1, fun l i => (e l i).ge⟩, fun D d => Finset.sum_eq_zero fun l i => by simp [e _ (d i)]⟩

structure AffinoidFractionData.Cores (t : AffinoidFractionData b R A Y) (e : ℝ) (u : G × Y → Bop K) : Prop where
  «on» (x) : (u x).On R.all
  deep (x) : Deep 0 (u x)
  rank (x) : (R.cut * (t.fractionData.cell x).jets - u x * (R.cut * (t.fractionData.cell x).jets)).rank ≤ e * (R.cut.rank * t.fractionData.rank)

theorem AffinoidFractionData.cores (t : AffinoidFractionData b R A Y) {u : G × Y → Bop K} (o : ∀ x, (u x).On t.fractionData.sites) (d : ∀ x, Deep 0 (u x))
    (r : ∀ x, ((t.fractionData.cell x).jets - u x).rank ≤ e * t.fractionData.rank) : t.Cores e u := by
  refine ⟨fun x => (o x).mono t.fractionData.subset.2, d, fun x => ?_⟩
  rw [((o x).commute t.fractionData.cut.2 disjoint_sdiff_right).left_comm, ← mul_sub]
  refine t.fractionData.rank_cut ((t.fractionData.cell x).on_jets.sub ((o x).mul (t.fractionData.cell x).on_jets)) ?_
  nth_rw 1 [← (t.fractionData.cell x).proj_jets.idem]
  grw [← sub_mul, Bop.rank_mul_le_left, r]

theorem AffinoidFractionData.window (t : AffinoidFractionData b R A Y) {g} (h : g ∈ b.home) : g • t.plan.leaves.supp ⊆ L.window :=
  (smul_set_subset_mul h).trans ((mul_subset_mul_left t.fractionData.supp).trans b.window)

variable (A W A₁) in
structure Term (B : Set (Pt (m + 1))) (T : Set Site) (Q : ℕ) (c : Bop K) (μ s η : ℝ) (χ Ψ ψ ψ' : Pt (m + 1) → ℝ) (φ φ' : L.Fun) : Prop where
  mild : Mild A W ψ
  «on» : φ.On T
  on' : φ'.On T
  cut : L.left c φ = φ
  isSection : φ.IsSection (B ∩ above A₁ (region A W Q)) Q
  le : φ.IsBoundedByPow univ (B ∩ above A₁ (region A W Q)) fun z => Leaf.pw (ψ z)
  isBoundedSection : Ripe A (coords m) Q ψ' φ'
  bound : ∀ z ∈ above A₁ (region A W Q), -χ z ≤ ψ z ∧ Ψ z ≤ χ z ∧ Ψ z + η ≤ ψ z + ψ' z ∧ (z.base ∉ A₁.set μ → Ψ z + η + s ≤ ψ z + ψ' z)

theorem eventually_twin [Fence W] {B} (hB : Cells.Clear W B) (pν : 0 < ν) (hD : D ∈ poles W) (pη : 0 < η) {χ} (hχ : Mild A W χ) {ψ' : Bool → _}
    (hψ : ∀ k, Mild A W (ψ' k)) : ∀ᶠ t in affinoidFractionFilter b R A Y, ∀ {A₁ β T c μ s Ψ} {ψ : Bool → _} {φ φ' : Bool → L.Fun} {u w : Bop K}, A₁.set 0 ⊆ A.set ν → L.sites ⊆ T →
      (∀ k, Term A W A₁ B T t.quality c μ s η χ Ψ (ψ k) (ψ' k) (φ k) (φ' k)) → (∀ z, z.base ∈ A₁.set 0 → low z D + baseWeightValuation z.base β = Ψ z) → Deep 0 u → Deep 0 w →
      ∃ Φ : Cells.Twin L L t.plan t.discs T B A₁ (·.base) ((gauss m).bound D β) μ s, (∀ k, L.left c (Φ.fst k) = Φ.fst k) ∧
        ∀ {M : Type} [AddCommMonoid M] (f : L.Fun → L.Fun → Bop K → M),
          ∑ k, f (Φ.fst k) (Φ.snd k) (Φ.coef k) = f (φ true) (φ' true) u + f (φ false) (φ' false) (-w) := by
  obtain ⟨ν', pν', lν⟩ := exists_margin pν
  have I : Interior A W (above (shrink A ν') B) := interior_above hB pν' (by simp)
  obtain ⟨C, hC⟩ := exists_abs_le I.bounded ((hχ.map₂ ((hψ true).map₂ (hψ false) (f := fun p => |p.1| + |p.2|) (by fun_prop)) (f := fun p => |p.1| + p.2)
    (by fun_prop)).slow I)
  replace hC (z) (i : z ∈ above (shrink A ν') B) : χ z ≤ |C| ∧ ∀ k, -|C| ≤ ψ' k z := by have := hC z i; clear * - this; simp only [Bool.forall_bool]; grind
  choose _ _ near using fun k => exists_balls I (isCompact_singleton (x := 1)) (hψ k) pη
  obtain ⟨r, disc, pr⟩ := ((eventually_disc A ν').and self_mem_nhdsWithin).exists
  filter_upwards [of_radius (eventually_all.2 near), eventually_region I (2 * |C| + 2), eventually_wide pr]
    with t near ⟨reg, big⟩ wide A₁ β T c μ s Ψ ψ φ φ' u w sub sites H eq du dw
  replace sub := sub.trans (set_anti A (by linarith : ν' ≤ ν))
  have up : above A₁ B ⊆ above (shrink A ν') B := fun z i => ⟨i.1, by simpa using sub i.2⟩
  have up' : above A₁ B ⊆ above A₁ (region A W t.quality) := fun z i => ⟨reg (up i), i.2⟩
  have bd {z} (i : z ∈ above A₁ B) : (gauss m).bound D β z = Leaf.pw (Ψ z) := by rw [bound_eq_pw I (up i) hD, eq _ i.2]
  exact ⟨⟨Bool, φ, φ', (cond · u (-w)), fun k z => Leaf.pw (ψ k z), fun k z => Leaf.pw (ψ' k z), |C|, t.quality, shrink A ν', rfl, rfl,
    ⟨.inl rfl, by simp [t.fractionData.fits.wide_pos.le], fun i l => by simpa using disc _ (sub i) _ (l.trans wide.1.le)⟩,
    ⟨sites, (H · |>.on), fun k => (H k).isSection.mono (subset_inter (sep_subset ..) up') le_rfl, fun k => (H k).le.onto (subset_inter (sep_subset ..) up'),
      fun k => ((H k).mild.slow (I.subset up)).map continuous_leafPower,
      fun k z i => Leaf.negPower_le_negPower.2 (by linarith [((H k).bound z (up' i)).1, (hC z (up i)).1])⟩,
    ⟨sites, (H · |>.on'), fun k => (H k).isBoundedSection.isSection.mono (reg.trans region_coords) le_rfl, fun k => (H k).isBoundedSection.le.onto (reg.trans region_coords),
      fun k => ((hψ k).slow I).map continuous_leafPower, fun k z i => Leaf.negPower_le_negPower.2 ((hC z i).2 k)⟩, Bool.rec dw.neg du, by positivity,
    fun z i => by rw [bd i, ← Leaf.pw_add, Leaf.negPower_le_negPower]; linarith [((H true).bound z (up' i)).2.1, (hC z (up i)).1], fun k γ z i z' j l => by
      have := (abs_le.1 (near k z' j 1 rfl _ (by rwa [one_smul, Cells.apart_comm])).2).2
      obtain ⟨-, -, x, y⟩ := (H k).bound z (up' i)
      simp only [bd i, ← Leaf.pw_add, Leaf.negPower_le_negPower, t.rise_eq, (hψ k).inv γ (I.log_ne (up i))] at this ⊢
      exact ⟨fun _ => by linarith, fun _ => ⟨by linarith, fun n => by linarith [y n]⟩⟩⟩, (H · |>.cut), fun _ => Fintype.sum_bool _⟩

end SteinbergForms.Filling.Stokes.Make
