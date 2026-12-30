import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.PoincareSeries
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.DiagonalIdealPower
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.CellPoints
import Gln.GaussianModel.SteinbergForms.Lamination.NormalCrossings

namespace SteinbergForms.Lam.Tube

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Factor Factor.Koszul Filter Topology MeasureTheory Set
open SteinbergRankThree (AdicField Bop)
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V S : Set Gd} {B W : Set TubeGroup} {δ ε : D'ˣ} {Δ : Finset D'ˣ} {R : ℕ}
  {L : Label K ProductSquare (Fin 2 → Γ) TubeGroup} {j : Cocycle σ ProductSquare (Fin 2 → Γ)} {Φ : D'ˣ → L.Fun}

theorem _root_.SteinbergForms.Factor.Meets.mono (h : Meets R δ) {R'} (l : R ≤ R') : Meets R' δ := h.imp fun _ h => ⟨region_mono l h.1, region_mono l h.2⟩

instance : MeasurableConstSMul (Fin 2 → Γ) TubeGroup := ⟨fun γ => measurable_pi_iff.2 fun k => (measurable_const_smul (γ k)).comp (measurable_pi_apply k)⟩

theorem eventually_meets (δ) : ∀ᶠ R in atTop, Meets R δ := by
  obtain ⟨z⟩ : Nonempty Hs₂ := inferInstance
  obtain ⟨R, h⟩ := exists_region (z, unitMat δ • z)
  simp only [mem_region_prod] at h
  filter_upwards [eventually_ge_atTop R] with _ l using Meets.mono (δ := δ) ⟨z, h⟩ l

structure IsTube (R : ℕ) (V : Set Gd) (B : Set TubeGroup) (Δ : Finset D'ˣ) : Prop where
  measurable : MeasurableSet B
  meets : ∀ ε ∈ Δ, Meets R ε
  cover : ∀ g ∈ B, ∃ ε ∈ Δ, g ∈ sheet V ε
  stable : ∀ γ : Fin 2 → Γ, (∃ z ∈ region ProductSquare R, γ⁻¹ • z ∈ region ProductSquare R) → ∀ g ∈ B, γ • g ∈ B → ∀ ε, g ∈ sheet V ε → ε ∈ Δ → turn γ ε ∈ Δ
  same : ∀ g, ∀ δ ∈ Δ, ∀ ε ∈ Δ, g ∈ sheet V δ → g ∈ sheet V ε → ∀ z : Hs₂, unitMat δ • z = unitMat ε • z

theorem exists_isTube {V₀} (c : IsCompact V₀) (e : Embeds V₀) (n : S ∈ 𝓝ˢ V₀) (w : IsCompact W) (R) :
    ∃ V ∈ 𝓝ˢ V₀, V ⊆ S ∧ IsCompact V ∧ ∃ B Δ, IsTube R V B Δ ∧ B ⊆ W ∧ ∀ g ∈ W, ∀ ε, Meets R ε → g ∈ sheet V ε → g ∈ B := by
  obtain ⟨R', r, le⟩ := (((IsLamination.proper (P := ProductSquare) (Γ := Fin 2 → Γ) R w).eventually_all.2 fun γ _ =>
    let ⟨R', h⟩ := exists_region_smul ProductSquare γ R
    (eventually_ge_atTop R').mono fun R' l z (m : z ∈ region ProductSquare R) => region_mono l (h z m)).and (eventually_ge_atTop R)).exists
  obtain ⟨U, u, e⟩ := e R'
  obtain ⟨V, ⟨v, c⟩, l⟩ := c.nhdsSet_basis_isCompact.mem_iff.1 (inter_mem n u)
  obtain ⟨Δ, f⟩ := (finite_units ((w.prod c).image (f := fun p => LeafGroup.toTranslationGroup (p.1 1) * p.2 * (LeafGroup.toTranslationGroup (p.1 0))⁻¹) (by fun_prop)) R).exists_finset
  have mem (g) (x : g ∈ W) (ε) (a : Meets R ε) (b : g ∈ sheet V ε) : ε ∈ Δ :=
    (f ε).2 ⟨⟨(g, shift (g 0) (g 1) ε), ⟨x, b⟩, by simp [shift, mul_assoc]⟩, a⟩
  have M {ε} (h : ε ∈ Δ) : Meets R ε := ((f ε).1 h).2
  replace e {g δ ε} (x : g ∈ sheet V δ) (y : g ∈ sheet V ε) := e (g 0) (g 1) δ ε (l x).2 (l y).2
  refine ⟨V, v, fun _ h => (l h).1, c, W ∩ ⋃ ε ∈ Δ, sheet V ε, Δ,
    ⟨w.measurableSet.inter (Finset.measurableSet_biUnion _ fun _ _ => measurable_sheet c.measurableSet _), @M, by simp, ?_,
      fun g δ a ε b x y => e x y ((M a).mono le) ((M b).mono le)⟩, inter_subset_left, fun g x ε a b => ⟨x, mem_iUnion₂.2 ⟨ε, mem g x ε a b, b⟩⟩⟩
  rintro γ ⟨z, a, b⟩ g x y ε s h
  obtain ⟨δ, d, t⟩ := mem_iUnion₂.1 y.2
  obtain ⟨p, p₀, p₁⟩ := M h
  have k := mem_region_pi.1 (r γ ⟨⟨g, x.1, y.1⟩, _, b, by rwa [smul_inv_smul]⟩ ![p, unitMat ε • p] (mem_region_pi.2 (Fin.forall_fin_two.2 ⟨p₀, p₁⟩)))
  have := e (smul_mem_sheet.2 s) t ⟨_, k 0, by convert k 1 using 1; simp [turn, smul_eq_unitMat, mul_smul]⟩ ((M d).mono le)
  exact mem _ y.1 _ (by simpa only [Meets, this] using M d) (smul_mem_sheet.2 s)

namespace IsTube

variable (h : IsTube R V B Δ)
include h

theorem turn_mem {γ : Fin 2 → Γ} (n : ∃ z ∈ region ProductSquare R, γ⁻¹ • z ∈ region ProductSquare R) {g} (b : g ∈ B ∩ γ • B) (s : g ∈ sheet V (turn γ ε)) :
    turn γ ε ∈ Δ ↔ ε ∈ Δ := by
  obtain ⟨b, g, a, rfl⟩ := b
  refine ⟨fun k => ?_, h.stable γ n g a b ε (smul_mem_sheet.1 s)⟩
  obtain ⟨z, x, y⟩ := n
  simpa [← turn_mul] using h.stable γ⁻¹ ⟨_, y, by rwa [inv_smul_smul]⟩ _ b (by simpa) _ s k

theorem sum_mem (m : MeasurableSet S) (l : S ⊆ V) (t : Φ ∈ tubes L j S) : ∑ ε ∈ Δ, Φ ε ∈ locals L (B ∩ L.window) R j := mem_locals.2 fun γ n => by
  have M := h.1.inter L.measurable_window
  replace M := M.inter (M.const_smul γ)
  have k (ε) (e : L.only (B ∩ L.window ∩ γ • (B ∩ L.window)) (Φ (turn γ ε)) ≠ 0) : turn γ ε ∈ Δ ↔ ε ∈ Δ := by
    contrapose e
    rw [← (t _).1, only_only M (measurable_sheet m _), eq_empty_of_forall_notMem (s := _ ∩ sheet S _)
      fun g x => e (h.turn_mem n ⟨x.1.1.1, smul_set_mono inter_subset_left x.1.2⟩ (l x.2))]; simp
  simp only [map_sub, map_sum, (t _).2, only_only M (L.measurable_smul_window γ), sub_eq_zero]
  rw [inter_eq_left.2 (inter_subset_right.trans (smul_set_mono inter_subset_right))]
  refine Finset.sum_bij_ne_zero (fun ε _ _ => turn γ ε) (fun ε a b => (k ε b).2 a) (by simp) (fun δ a b => ?_) fun _ _ _ => rfl
  obtain ⟨ε, rfl⟩ : ∃ ε, turn γ ε = δ := ⟨turn γ⁻¹ δ, by simp [← turn_mul]⟩
  exact ⟨ε, (k ε b).1 a, b, rfl⟩

theorem exists_partition (w : B ⊆ L.window) {κ : Type} [Fintype κ] {S : κ → Set Gd} (m : ∀ k, MeasurableSet (S k)) (s : ∀ k, Sparse 2 (S k))
    (u : ⋃ k, S k = V) : ∃ Y : κ → Set TubeGroup, (∀ k, MeasurableSet (Y k)) ∧ (∀ k j, ∀ Φ ∈ tubes L j (S k), L.only (Y k) (∑ ε ∈ Δ, Φ ε) ∈ locals L B R j) ∧
      ∀ φ, L.only B (∑ k, L.only (Y k) (∑ ε ∈ Δ, L.only (sheet (S k) ε) φ)) = L.only B φ := by
  classical
  let f (g : TubeGroup) : Set κ := {k | ∃ ε ∈ Δ, g ∈ sheet (S k) ε}
  let Y (k) := f ⁻¹' {A | ∃ h : A.Nonempty, h.some = k}
  have l (k) : S k ⊆ V := u ▸ subset_iUnion S k
  have M (k) : MeasurableSet (Y k) := (measurable_set_iff (g := f)).2 (fun k => .exists fun ε => measurable_const.and
    (measurableSet_setOfPred.1 (measurable_sheet (m k) ε))) (toFinite _).measurableSet
  refine ⟨Y, M, fun k j Φ t => mem_locals.2 fun γ n => ?_, fun φ => ?_⟩
  · have N := h.1.inter (h.1.const_smul γ)
    have e : B ∩ γ • B ∩ γ • Y k = B ∩ γ • B ∩ Y k := ext fun g => and_congr_right fun b => by
      suffices f (γ⁻¹ • g) = f g by rw [mem_smul_set_iff_inv_smul_mem]; simp only [Y, mem_preimage, this]
      refine ext fun k => Iff.trans (exists_congr fun ε => ?_) (Function.Surjective.exists (f := turn γ) fun δ => ⟨turn γ⁻¹ δ, by simp [← turn_mul]⟩).symm
      rw [← smul_mem_sheet (γ := γ), smul_inv_smul]; exact and_congr_left fun x => (h.turn_mem n b (l k x)).symm
    rw [Label.act_only _ (M k), map_sub, only_only N ((M k).const_smul γ), only_only N (M k), e, ← map_sub, inter_comm _ (Y k), ← only_only (M k) N,
      mem_locals.1 (inter_eq_left.2 w ▸ h.sum_mem (m k) (l k) t) γ n, map_zero]
  have N (p : κ × D'ˣ) := (h.1.inter (M p.1)).inter (measurable_sheet (m p.1) p.2)
  simp only [map_sum, only_only h.1 (M _), only_only (h.1.inter (M _)) (measurable_sheet (m _) _)]
  rw [← Finset.sum_product', ← LinearMap.sum_apply, ← only_biUnion fun p _ => N p]
  · refine congrArg (L.only · φ) (subset_antisymm (iUnion₂_subset fun _ _ _ x => x.1.1) fun g b => ?_)
    obtain ⟨ε, d, x⟩ := h.cover g b
    have n : (f g).Nonempty := (mem_iUnion.1 (u.ge x)).imp fun k x => ⟨ε, d, x⟩
    obtain ⟨ε, d, x⟩ := n.some_mem
    exact mem_iUnion₂.2 ⟨(n.some, ε), by simpa, ⟨b, n, rfl⟩, x⟩
  rintro ⟨k, δ⟩ a ⟨k', ε⟩ b n
  refine disjoint_left.2 fun g ⟨⟨_, _, e⟩, x⟩ ⟨⟨_, _, e'⟩, y⟩ => ?_
  obtain rfl : k = k' := e.symm.trans e'
  obtain ⟨z⟩ : Nonempty Hs₂ := inferInstance
  obtain ⟨i, far⟩ := s k _ _ x y (by simpa using n) z
  have := congrFun (h.same g δ (by simpa using a) ε (by simpa using b) (l k x) (l k y) z) i
  simp_all

end IsTube

theorem mem_edgeKer {B : Set LeafGroup} {c η} (v : MeasurableSet V) (b : MeasurableSet B) (o : ∀ u ∈ V, ∃ g, shift 1 g δ = u) (t : Φ ∈ tubes L j V)
    (w : strip B V δ ⊆ L.window) (h : L.only (strip B V δ) (Φ δ) ∈ box L.toCuts (· 0) c η) (ε) :
    Φ ε ∈ Edge.ker ⟨.inr (1, c), 0⟩ L.toCuts (((fun g => (LeafGroup.toTranslationGroup g)⁻¹) '' B) ×ˢ Iic η) := Edge.mem_ker.2 fun α τ Z z k => by
  have M := z.inter (measurable_sheet v ε)
  rw [← (t ε).1, only_only z (measurable_sheet v ε)]
  obtain e | ⟨g, x, y⟩ := (Z ∩ sheet V ε).eq_empty_or_nonempty; · simp [e]
  obtain ⟨⟨a, -, e⟩, le⟩ := k g x
  obtain ⟨γ₀, rfl, -⟩ := exists_gamma (δ := α) (g := g 0 * a⁻¹) (by simp only at e; simp [e, Edge.addr, shift])
  obtain ⟨a', e'⟩ := o _ y
  obtain ⟨γ₁, q, -⟩ := exists_gamma (δ := ε * γ₀ * δ⁻¹) (g := g 1 * a'⁻¹ * LeafGroup.conj (toGt δ) ((g 0)⁻¹ * Γ.toGc γ₀)) (by
    rw [map_mul LeafGroup.toTranslationGroup, ← Gd.conj_groupInclusion, Gd.conj_eq]
    rw [shift, shift, map_one, mul_one, ← eq_mul_inv_iff_mul_eq] at e'
    simp [e', mul_assoc])
  obtain rfl : turn ![γ₀, γ₁] δ = ε := by simp [turn, q]
  have sub : Z ∩ sheet V (turn ![γ₀, γ₁] δ) ⊆ ![γ₀, γ₁] • strip B V δ := fun g ⟨x, y⟩ => mem_smul_set_iff_inv_smul_mem.2 ⟨by
    obtain ⟨⟨a, m, e⟩, -⟩ := k g x
    rwa [mem_ofPred_eq, ← LeafGroup.isOpenEmbedding_groupInclusion.injective (a₁ := a) (a₂ := (![γ₀, γ₁]⁻¹ • g) 0)
      (by simp [inv_eq_iff_eq_inv.1 e, Edge.addr, shift, smul_G])], by rwa [← smul_mem_sheet (γ := ![γ₀, γ₁]), smul_inv_smul]⟩
  have N := measurable_strip b v δ
  have : box L.toCuts (· 0) c η ≤ (L.boxIdeal (Edge.dist ⟨.inr (1, c), 0⟩ γ₀) η).comap (L.act j ![γ₀, γ₁]) := iSup_le fun n s ⟨ρ, w, l⟩ =>
    Submodule.mem_iSup_of_mem n ⟨_, (j.isMetric ![γ₀, γ₁]).1.mul (w.smul ![γ₀, γ₁]⁻¹), Label.le_act l
      (w.mul (isWeight_of_le_one fun _ _ => pow_le_one' (gap_le_one ..) _)) fun _ => .of_forall fun i g _ _ z _ => by
        dsimp only; rw [Cocycle.translate, Edge.dist, ← gap_smul (unitMat γ₀.1 n)⁻¹ _ (z 0 n)]; simp [Edge.base, smul_eq_unitMat, mul_assoc]⟩
  have := only_mem_boxIdeal M (boxIdeal_anti (by simp) le (this h))
  rwa [Label.act_only _ N, (t δ).2, only_only M (N.const_smul _), inter_eq_left.2 sub, only_only M (L.measurable_smul_window _),
    inter_eq_left.2 (sub.trans (smul_set_mono w))] at this

end SteinbergForms.Lam.Tube
