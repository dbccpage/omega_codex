import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.GraphClass
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.InvariantChoice.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Currents.Main

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Lam Function Filter MeasureTheory MvPolynomial Topology
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] {U : Set G}

def Diagonal.Within (D : Diagonal) (B : ℝ≥0) : Prop := ∀ v, B ≤ spread (v 0).pt (v 1).pt → D.Θ v = 0

theorem Diagonal.exists_within (D : Diagonal) : ∃ B ≥ ℓ * (ℓ ^ 8 * ℓ : ℝ≥0), D.Within B := by
  obtain ⟨R, h⟩ := IsLamination.cocompact (P := Hs) (Γ := Γ) (H := G) isOpen_univ Set.univ_nonempty
  obtain ⟨B, l, b⟩ := ((eventually_ge_atTop (ℓ * (ℓ ^ 8 * ℓ : ℝ≥0))).and ((Vertex.finite_pt_mem R).eventually_all.2 fun u _ =>
    (D.finite u).eventually_all.2 fun t _ => eventually_gt_atTop (spread t.pt u.pt))).exists
  refine ⟨B, l, fun v s => ?_⟩
  obtain ⟨γ, -, m⟩ := h 1 (v 1).pt
  rw [show γ • (v 1).pt = unitMat γ • (v 1).pt from congrArg (· • (v 1).pt) (Units.ext rfl : (Γ.toSL γ).toGL = unitMat γ)] at m
  have : D.Θ (γ • v) = 0 := by_contra fun n => (b _ ((mem_region_congr (Vertex.spread_pt_smul ..)).2 m) (unitMat γ • v 0)
    (.inl (by convert n; ext i; fin_cases i <;> rfl))).not_ge
      (by rwa [spread_congr_left (Vertex.spread_pt_smul ..), spread_congr_right (Vertex.spread_pt_smul ..), spread_smul])
  ext x y; rw [← D.Θ_smul γ, this]; rfl

theorem shift_coe (g g' : G) (γ : Γ) : shift g g' γ = G.toGt (g'⁻¹ * γ • g) := Subtype.ext (by simp [shift, Γ.smul_G, mul_assoc])

theorem mem_of_shift {g g' δ} (h : shift g g' δ ∈ G.toGt '' U) : δ ∈ Γ := by
  obtain ⟨u, -, e⟩ := h
  rw [← unitAddr_mem_G]; convert (g' * u * g⁻¹).2
  simp [show u.1 = (shift g g' δ).1 from congrArg (fun x : Gt => x.1) e, shift, mul_assoc]

namespace Germ

variable (o : Germ ι) {M : Mesh ι}

theorem kernel_prod {r} (F : Fin r → (Fin 2 → Pt ι) → ℝ) :
    o.kernel M (fun x : Fin r × Fin 2 → _ => ∏ i, F i fun k => x (i, k)) = ∏ i, o.kernel M (F i) := by
  simp only [kernel, Finset.prod_univ_sum]
  exact Finset.sum_equiv (.curry ..) (by simp only [Fintype.mem_piFinset, Prod.forall]; exact fun _ => .rfl) fun x _ => by
    rw [Finset.prod_smul, Fintype.prod_prod_type]; rfl

theorem theta {D : Diagonal} {B} {e : Edge ι} {μ ν} (h : IsLog e μ ν) (u : e.U = G.toGt '' U) (w : D.Within B) (big : ℓ * (ℓ ^ 8 * ℓ) ≤ B)
    (s : Sparse (B * B) e.U) (n : ∀ v, (fun z => D.Θ v (pos ∘ z) (pos ∘ z)) - euler ∈ v.nulls)
    (l : ∀ v y, M.Linear (fun x => D.Θ v (x ∘ ![e.a, e.b]) y) ∧ M.Linear fun x => D.Θ v y (x ∘ ![e.a, e.b])) :
    ∃ F : (Fin 2 → Pt ι) → ℝ, (∀ᶠ g in o.𝒰, ∀ x, D.theta (U.indicator 1) ![e.a, e.b] g o.v (x 0) (x 1) = F x) ∧
      o.kernel M F = o.res (-((X ν - X μ) * (X ⟨_, canon_mem e.b⟩ + (X ν - X μ)))) := by
  classical
  obtain ⟨δ, far⟩ := o.exists_near s
  have mem (g g') (γ : Γ) : g'⁻¹ * γ • g ∈ U ↔ shift g g' γ ∈ e.U := by rw [u, shift_coe, G.isOpenEmbedding_toGt.injective.mem_set_image]
  have near : ∀ᶠ g in o.𝒰, ∀ z ∈ o.v.star, Bundles.Flat.Nearest (proj e.a) (proj e.b) e.U g z δ := far.mono fun g far z m ε a b => by
    have := big.trans (far ε a b)
    grw [spread_triangle _ (unitMat ε • z e.a), spread_smul, spread_triangle (_ • _) (z e.b), spread_comm (z e.b), (Vertex.hat_pos_iff.1 (m e.a)).le,
      (Vertex.hat_pos_iff.1 (m e.b)).le] at this
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_left this ell_pos) ell_pos
  have zero : ∀ᶠ g : ι → G in o.𝒰, ∀ γ : Γ, shift (g e.a) (g e.b) γ ∈ e.U → γ ≠ δ → D.Θ (![γ, 1] • (o.v ∘ ![e.a, e.b])) = 0 :=
    far.mono fun g far γ m n => w _ (by simpa [smul_vertex, spread_congr_left (Vertex.spread_pt_smul ..)] using far γ n m)
  have has {ρ : (ι → Hs) → ℝ≥0} (k : ∀ᶠ g : ι → G in o.𝒰, ∀ z : ι → Hs, (if shift (g e.a) (g e.b) δ ∈ e.U then Bundles.logGap (unitMat δ • z e.a) (z e.b) else 1) = ρ z) :
      o.Has ⟨_, graph_mem e⟩ ρ (o.line μ - o.line ν) := by
    have t : Positive ⟨_, twist_mem e⟩ := fun _ _ => by simp [Line.twist]
    have u : Under ⟨_, graph_mem e⟩ μ := ⟨_, _, h.positive, t, h.like.2⟩
    refine ⟨μ, ν, h.positive, fun e => u.positive (e ▸ .zero), ⟨_, _, t, h.positive, h.like.1⟩, u, rfl, ?_⟩
    filter_upwards [k, near] with g k n z m
    rw [h.ω, (n z m).graphsOf le_rfl Bundles.Flat.logGap_of_far, ← k]; rfl
  obtain m | m := o.𝒰.em fun g => shift (g e.a) (g e.b) δ ∈ e.U
  · lift δ to Γ using mem_of_shift (u.le m.exists.choose_spec)
    have lin {f : Pt (Fin 2) → ℝ} (h : M.Linear fun x => f (x ∘ ![e.a, e.b])) : M.Linear fun x => f (![δ, 1] • (x ∘ ![e.a, e.b])) := by
      convert h.smul (Pi.mulSingle e.a δ) using 3; funext i; fin_cases i <;> simp [e.ne.symm]
    refine ⟨_, ?_, (o.kernel_eq_mul M (K := fun x y => D.Θ (![δ, 1] • (o.v ∘ ![e.a, e.b])) (![δ, 1] • (x ∘ ![e.a, e.b])) (![δ, 1] • (y ∘ ![e.a, e.b])))
      (fun _ => lin (f := (D.Θ _ · _)) (l ..).1) (fun _ => lin (l ..).2) (trop_firstRoot.comp ![unitMat δ, 1] ![e.a, e.b])
      (trop_secondRoot.comp ![unitMat δ, 1] ![e.a, e.b]) ?_).trans ?_⟩
    · filter_upwards [m, zero] with g m zero x
      refine (finsum_eq_single _ δ fun γ n => ?_).trans (by simp [mem, m])
      simp +contextual [Set.indicator_apply, mem, zero γ, n]
    · have a : ![unitMat δ, 1] • (o.v ∘ ![e.a, e.b]) = ![δ, 1] • (o.v ∘ ![e.a, e.b]) := by funext i; fin_cases i <;> simp [smul_vertex]
      have b (z : ι → Hs) : pos ∘ (![unitMat δ, 1] • (z ∘ ![e.a, e.b])) = ![δ, 1] • ((pos ∘ z) ∘ ![e.a, e.b]) := by
        ext i t; fin_cases i <;> simp; rw [← Vertex.hat_smul (unitMat δ) (δ⁻¹ • t), ← smul_vertex, smul_inv_smul]
      simpa only [Pi.sub_apply, a, b, euler] using comp_mem_nulls (v := o.v) (γ := ![unitMat δ, 1]) (e := ![e.a, e.b]) (n _)
    · rw [Meets.roots (m.and near) (has (m.mono fun _ m _ => by simp [m]))]; simp; ring
  · refine ⟨0, ?_, ?_⟩
    · filter_upwards [m, zero] with g m zero x
      refine finsum_eq_zero_of_forall_eq_zero fun γ => ?_
      obtain rfl | n := eq_or_ne γ.1 δ
      exacts [by simp [mem, m], by simp +contextual [Set.indicator_apply, mem, zero γ, n]]
    have := prod_eq_zero (n := 1) (f := fun _ _ => 1) (fun _ => has (ρ := fun _ => 1) (m.mono fun _ m _ => by simp [m])) (fun _ => .one)
      (fun _ => by is_fn) (by simp) (by simp)
    simp [kernel, show o.line μ = o.line ν by simpa [sub_eq_zero] using this]

end Germ

theorem HasSmall.sparse {𝒮} (h : HasSmall 𝒮) (B) : HasSmall {U ∈ 𝒮 | IsOpen U ∧ IsCompact (closure (G.toGt '' U)) ∧ Sparse B (G.toGt '' U)} := fun u => by
  obtain ⟨N, n, h⟩ := h u
  obtain ⟨S, s, p⟩ := (eventually_sparse B).exists_mem_of_smallSets
  obtain ⟨C, c, k⟩ := exists_compact_mem_nhds u
  have t := G.isOpenEmbedding_toGt.continuous
  refine ⟨_, inter_mem n (inter_mem k (Continuous.tendsto' (f := fun x => G.toGt (u⁻¹ * x)) (by fun_prop) u 1 (by simp) s)), fun U l o z => ?_⟩
  exact ⟨h U (fun _ m => (l m).1) o z, o, (c.image t).closure_of_subset (Set.image_mono fun _ m => (l m).2.1),
    (p.translate (G.toGt u⁻¹) 1).mono le_rfl (Set.image_subset_iff.2 fun _ m => by simpa using (l m).2.2)⟩

theorem exists_diagonal : ∃ D : Diagonal, ∀ r > 0, ∃ M : Mesh (Fin r ⊕ Fin r), (∀ i j, D.Fits M ![.inl i, .inr j]) ∧
    ∀ χ (k : Fin r → Fin r → G → ℝ), IsCycle χ → HasNumbers χ k → ∃ (B : Current (Fin r × Fin 2) M) (𝒮 : _), HasSmall 𝒮 ∧
      ∀ (π : Equiv.Perm (Fin r)) (U : Fin r → Set G), (∀ i, U i ∈ 𝒮) →
        B.map (fun g v x => ∏ i, D.theta ((U i).indicator 1) ![.inl i, .inr (π i)] g v (x (i, 0)) (x (i, 1))) = ∏ i, ∫ u in U i, k i (π i) u := by
  obtain ⟨D, n, h⟩ := exists_choice
  obtain ⟨R, big, w⟩ := D.exists_within
  refine ⟨D, fun r p => (h (Fin r ⊕ Fin r)).imp fun M h => ⟨fun _ _ => (h _).1, fun χ k c ⟨𝒮, small, num⟩ => ?_⟩⟩
  have := NeZero.of_pos p
  obtain ⟨B, b⟩ := c.exists_current (κ := Fin r × Fin 2) M
  refine ⟨⟨(-1 : ℝ) ^ r • B.map, fun h => by simp [B.null h], fun h => by simp [B.vertical h], by simpa using B.bound⟩, _,
    small.sparse (R * R ⊔ Bundles.logSpread), fun π U u => ?_⟩
  let e (i) : Edge (Fin r ⊕ Fin r) := ⟨.inl i, .inr (π i), by simp, _, (G.isOpenEmbedding_toGt.isOpenMap _ (u i).2.1).measurableSet, (u i).2.2.1,
    (u i).2.2.2.mono (le_sup_of_le_right le_sup_left) le_rfl⟩
  choose μ ν l using fun i => exists_isLog (e := e i) ((u i).2.2.2.mono le_sup_right le_rfl)
  rw [LinearMap.smul_apply, b (∏ i, -((X (ν i) - X (μ i)) * (X ⟨_, canon_mem (e i).b⟩ + (X (ν i) - X (μ i))))) _ fun o => by
    choose F f q using fun i => o.theta (U := U i) (l i) rfl w big ((u i).2.2.2.mono le_sup_left le_rfl) n (h _).2
    exact ⟨fun x => ∏ i, F i fun k => x (i, k), fun x => (eventually_all.2 f).mono fun g f => Finset.prod_congr rfl fun i _ => f i fun k => x (i, k),
      by simp only [o.kernel_prod, q, map_prod]⟩]
  have add (μ ν x) : χ (X (μ + ν) * x) = χ (X μ * x) + χ (X ν * x) := by
    rw [← χ.map_add, ← sub_eq_zero, ← χ.map_sub, ← b _ 0 fun o => ⟨0, by simp, by simp [Germ.kernel, add_mul]⟩, map_zero]
  let I : Ideal (Poly (Fin r ⊕ Fin r)) :=
    { carrier := {p | ∀ x, χ (p * x) = 0}
      zero_mem' := by simp
      add_mem' := by simp +contextual [add_mul]
      smul_mem' a p h x := by rw [smul_eq_mul, mul_comm a, mul_assoc, h] }
  have d (i) : Ideal.Quotient.mk I (X (ν i) - X (μ i)) = Ideal.Quotient.mk I (divisor (e i)) := Ideal.Quotient.eq.2 fun x => by
    have := c.vertical (μ := μ i + ⟨_, twist_mem (e i)⟩) (ν := ⟨_, graph_mem (e i)⟩ + ν i) (l i).like x
    simp only [add] at this; simp only [divisor, sub_mul, χ.map_sub]; linarith
  have : ∏ i, (X (ν i) - X (μ i)) * (X ⟨_, canon_mem (e i).b⟩ + (X (ν i) - X (μ i))) -
      ∑ s : Finset (Fin r), ∏ i, divisor (e i) * (if i ∈ s then X ⟨_, canon_mem (e i).b⟩ else divisor (e i)) ∈ I := Ideal.Quotient.eq.1 <| by
    simp only [map_prod, map_sum, map_mul, map_add, d, Finset.prod_mul_distrib, ← Finset.mul_sum, Fintype.prod_add, Finset.prod_ite]
    congr! 4 <;> ext <;> simp
  replace := this 1
  rw [mul_one, χ.map_sub, sub_eq_zero, map_sum] at this
  rw [Finset.prod_neg, ← map_smul, Algebra.smul_def, ← mul_assoc]
  simp only [map_pow, map_neg, map_one, Finset.card_univ, Fintype.card_fin, ← mul_pow, neg_mul_neg, one_mul, one_pow, this,
    num π U e fun i => ⟨(u i).1, rfl, rfl, rfl⟩]
  simp

end SteinbergRankThree.Picard.Minors
