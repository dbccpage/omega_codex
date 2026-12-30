import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.TranslationNet
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.RankMultiplicativity
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.RankOneChart

namespace SteinbergForms.Lam.Turn
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Rotation Filter Topology Function
open SteinbergRankThree (AdicField)
open scoped Pointwise

variable [Datum]

theorem exists_roomy {A : Set LeafGroup} (c : IsCompact A) (ne : A.Nonempty) : ∃ W : Set LeafGroup, IsOpen W ∧ IsCompact (closure W) ∧ W.Nonempty ∧ ∃ V ∈ 𝓝 (1 : 𝔾), ∃ C : ℝ,
    ∀ τ : Width, τ.Pos → ∃ Ψ : Cell 𝔾, (∀ u ∈ V, (u, τ) ∈ Ψ) ∧ ∀ {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (T : DisjointFramings K (Fin 4)),
      (∀ a, W ⊆ (T a).label.window ∧ C • τ ≤ (T a).frame.width) → ∀ g ∈ A, ∀ z, Roomy T g z Ψ := by
  obtain ⟨S, near, sparse⟩ := eventually_smallSets.1 (eventually_sparse graphSpread)
  obtain ⟨N, cN, n⟩ := exists_compact_mem_nhds (1 : LeafGroup)
  obtain ⟨O, sub, o, one⟩ := mem_nhds_iff (X := 𝔾).1 (inter_mem near (map_one LeafGroup.toTranslationGroup ▸ LeafGroup.isOpenEmbedding_groupInclusion.isOpenMap.image_mem_nhds n))
  obtain ⟨V, n, l, cV⟩ := local_compact_nhds (o.mem_nhds one)
  obtain ⟨f, one, supp, le⟩ := exists_profile cV o l
  obtain ⟨W, oW, big, cW⟩ := exists_isOpen_superset_and_isCompact_closure (c.mul cN.inv)
  have range : O ⊆ Set.range (α := 𝔾) LeafGroup.toTranslationGroup := fun _ h => Set.image_subset_range _ _ (sub h).2
  replace sparse : Sparse graphSpread O := sparse _ fun _ h => (sub h).1
  refine ⟨W, oW, cW, (ne.mul ⟨1, by simpa using mem_of_mem_nhds ‹N ∈ _›⟩).mono big, V, n, rate * (4 * unitThicknessEdgeWidthCost + 8 * peakDeg m + 1), fun τ p => ?_⟩
  have p₂ := p.smul two_pos
  have mem (u) (k : u ∈ V) : (u, τ) ∈ ((2 : ℝ) • τ) • Cell.cube f := (Cell.mem_scale_cube p₂).2 ⟨p, fun j => by simp [one u k, p j]⟩
  have peak : (((2 : ℝ) • τ) • Cell.cube f).peak ≤ (2 : ℝ) • τ :=
    Cell.peak_le p₂.le fun u _ k j => (((Cell.mem_scale_cube p₂).1 k).2 j).le.trans (mul_le_of_le_one_right (p₂ j).le (le u))
  replace supp := ((Cell.supp_scale_subset ((2 : ℝ) • τ) _).trans (Cell.supp_cube_subset f)).trans supp
  generalize ((2 : ℝ) • τ) • Cell.cube f = Ψ at *
  refine ⟨Ψ, mem, fun T h g a z => ?_⟩
  have win (b) : leavesOf g O ⊆ (T b).label.window := fun x k => by
    obtain ⟨y, n, e⟩ := (sub k).2
    obtain rfl : y = x⁻¹ * g := LeafGroup.isOpenEmbedding_groupInclusion.injective (by simpa [shift] using e)
    exact (h b).1 (big ⟨g, a, _, Set.inv_mem_inv.2 n, by simp⟩)
  have wide (b j) : (2 * unitThicknessEdgeWidthCost + 4 * peakDeg m) * Ψ.peak j < (T b).w j := by
    have : _ * τ j ≤ rate * (T b).w j := (h b).2 j
    rw [mul_assoc, mul_le_mul_iff_right₀ rate_pos] at this
    grw [show Ψ.peak j ≤ 2 * τ j from peak j]; linarith [p j]
  have := unitThicknessEdgeWidthCost.cast_nonneg (α := ℝ); have := (peakDeg m).cast_nonneg (α := ℝ)
  refine ⟨supp.trans range, fun b _ k => win b (supp k), fun b => fills _ o supp ((cN.image LeafGroup.continuous_groupInclusion).closure_of_subset fun _ h => (sub h).2) sparse
    (p.mono (Cell.le_peak (mem 1 (mem_of_mem_nhds n)))) (fun j => by nlinarith [wide b j, Ψ.peak_nonneg j]) (win b) range,
    T.fits_of_sparse ⟨?_, Fin.val, by rintro (_ | k) u ⟨⟩; simp [edges]⟩ (fun _ => sparse.mono le_rfl supp) fun b j => ?_⟩
  · rintro (_ | a) (_ | b) e
    exacts [rfl, (b.castSucc_ne_last e.symm).elim, (a.castSucc_ne_last e).elim, congrArg _ (Fin.castSucc_injective _ e)]
  have deg : ∑ k, (edges (g, z) k).deg b ≤ 2 := by fin_cases b <;> simp [Fin.sum_univ_three, edges, Edge.deg, -Finset.sum_boole]
  have := Ψ.peak_nonneg j
  grw [← Finset.sum_mul, ← Nat.cast_sum, deg]; push_cast; nlinarith [wide b j]

theorem exists_margin {β β₁ : Cell 𝔾} (h : β₁.HasBox β) : ∃ η > (0 : ℝ), ∃ U ∈ 𝓝 (1 : LeafGroup), ∀ a ∈ U, ∀ b ∈ U, ∀ u : Gd, u ∈ β.supp →
    (u * LeafGroup.toTranslationGroup (a⁻¹ * b), β.peak + fun _ => η) ∈ β₁ := by
  have cont : Continuous fun x : (ℝ × LeafGroup × LeafGroup) × Gd => (x.2 * LeafGroup.toTranslationGroup (x.1.2.1⁻¹ * x.1.2.2), β.peak + fun _ => x.1.1) := by fun_prop
  have := IsCompact.eventually_forall_of_forall_eventually (Y := Gd) (x₀ := ((0, 1, 1) : ℝ × LeafGroup × LeafGroup))
    (P := fun x u => (u * LeafGroup.toTranslationGroup (x.2.1⁻¹ * x.2.2), β.peak + fun _ => x.1) ∈ β₁) β.isCompact_supp fun u k =>
      (cont.tendsto' _ (u, β.peak) (by simp [funext_iff, -Fin.forall_fin_two])).eventually_mem (β₁.isOpen.mem_nhds (h u k))
  obtain ⟨η, p, h⟩ := this.curry_nhds.exists_gt
  rw [nhds_prod_eq] at h
  exact ⟨η, p, (mem_prod_self_iff.1 h).imp fun _ => .imp_right fun h _ a _ b => h (Set.mk_mem_prod a b)⟩

theorem exists_best {A : Set LeafGroup} (c : IsCompact A) {R} (p : 1 ≤ R) {β β₁ : Cell 𝔾} {ε : ℝ} (w τ : Width) (ne : β ≠ 0) (box : β₁.HasBox β) (le : β.peak ≤ τ) (pε : 0 < ε) :
    ∃ S : Finset LeafGroup, ∃ V ∈ 𝓝 (1 : 𝔾), ∀ {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (T : DisjointFramings K (Fin 3)) {r : Width} {E E₁ : Cell 𝔾} {n n' X}
      (j) (ξ : Fin m → Fin n) (ζ : Fin m → Fin n'), r.Pos → (T 1).frame.width ≤ r * w → (T 2).frame.width ≤ r * w → E ≠ 0 → E₁.HasBox E → E.supp ⊆ V → E.peak ≤ r * τ →
      X ≤ T.source.space → ∀ g ∈ A, ∀ z ∈ region Hs₂ R, ∃ u ∈ S, exc X (chartKer T g z ![E, r • β, r • β] (tilt z j (2 * (r * τ) j) ξ ζ)) ≤
        (1 + ε) * exc X (⨆ a, T.ofEdge (edge (g, z) a) (if a = 0 then E₁ else (r • β₁).about (LeafGroup.toTranslationGroup u))) := by
  classical
  obtain ⟨C, -, θ, o, main⟩ := exists_translate p
  obtain ⟨η, pη, U, u, margin⟩ := exists_margin box
  obtain ⟨B, nodes⟩ := exists_nodes u c
  obtain ⟨q, big, pq⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (lt_add_of_pos_right 1 pε)).eventually_ge_atTop (B ^ 2 + 1)).and (eventually_gt_atTop 0)).exists
  let v (j) := (m + 1) * (w j / rate + w j / rate) ⊔ 3 * τ j
  obtain ⟨J, small, pJ⟩ := ((eventually_all.2 fun j => ((tendsto_self_mul_const_pow_of_lt_one o.1.le o.2).mul_const (C * q * v j)).eventually_lt_const
    (u := η) (by simpa)).and (eventually_ge_atTop (2 * R + 2))).exists
  obtain ⟨F, S, card, V, near, nodes⟩ := nodes (2 * J) (by omega)
  refine ⟨F.image Γ.toGc * S, LeafGroup.toTranslationGroup '' V, map_one LeafGroup.toTranslationGroup ▸ LeafGroup.isOpenEmbedding_groupInclusion.isOpenMap.image_mem_nhds near, ?_⟩
  intro σ K _ _ _ T r E E₁ n n' X j ξ ζ pr w₁ w₂ nE bE supp peak x g a z reg
  obtain ⟨g₀, s, nodes⟩ := nodes g a
  have lβ : (r • β).peak ≤ r * τ := (Cell.peak_scale pr β).trans_le (mul_le_mul_of_nonneg_left le pr.le)
  have nβ : r • β ≠ 0 := Cell.peak_pos.1 (Cell.peak_scale pr β ▸ pr.mul (Cell.peak_pos.2 ne))
  have pk : 0 < q * J := mul_pos pq (by omega)
  have sum := main T (ι := F) J (g := g) (j := j) (D := 2 * (r * τ) j) (ψ := ![E, r • β, r • β]) (fun δ a => if a = 0 then E₁ else (r • β₁).about (LeafGroup.toTranslationGroup (Γ.toGc δ * g₀)))
    (w := r * v) (η := r * fun _ : Fin 2 => η) ξ ζ reg pk (fun | 0 => nE | 1 | 2 => nβ) x ((add_le_add (peak j) (lβ j)).trans (two_mul _).ge) (fun j => ⟨?_, ?_, ?_⟩) fun h => ?_
  · have : Nonempty F := let ⟨_, _, δ, k, _⟩ := nodes 1; ⟨δ, k⟩
    obtain ⟨δ, best⟩ := Finite.exists_max fun δ : F => exc X (⨆ a, T.ofEdge (edge (g, z) a) (if a = 0 then E₁ else (r • β₁).about (LeafGroup.toTranslationGroup (Γ.toGc δ * g₀)))) ^ (q * J)
    refine ⟨_, Finset.mul_mem_mul (F.mem_image_of_mem _ δ.2) s, le_of_pow_le_pow_left₀ pk.ne' (mul_nonneg (by positivity) (exc_nonneg ..))
      ((sum.trans (Finset.sum_le_card_nsmul _ _ _ fun δ _ => best δ)).trans ?_)⟩
    rw [nsmul_eq_mul, mul_pow, Finset.card_univ, Fintype.card_coe]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (exc_nonneg ..) _)
    grw [card, Nat.cast_pow, pow_mul, pow_mul]; gcongr; linarith
  · have l {a} (h : (T a).frame.width ≤ r * w) : (T a).w j ≤ r j * w j / rate := (le_div_iff₀' rate_pos).2 (h j)
    grw [l w₁, l w₂]; exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left le_sup_left (pr j).le)
  · exact (Finset.sum_le_card_nsmul _ _ ((r * τ) j) fun | 0, _ => peak j | 1, _ | 2, _ => lβ j).trans
      (le_trans (by simp [mul_left_comm]) (mul_le_mul_of_nonneg_left le_sup_right (pr j).le))
  · exact lt_of_eq_of_lt (by simp; ring) (mul_lt_mul_of_pos_left (small j) (pr j))
  obtain ⟨γ, close, δ, f, eq⟩ := nodes h
  have key {p q} (a : p⁻¹ * g ∈ V) (b : q ∈ leavesOf g (r • β).supp) : (shift p q γ, (r • β).peak + r * fun _ : Fin 2 => η) ∈ (r • β₁).about (LeafGroup.toTranslationGroup (Γ.toGc δ * g₀)) := by
    obtain ⟨x, k, y, l, e⟩ := eq p a
    rw [Cell.supp_scale pr] at b
    rw [Cell.peak_scale pr, ← mul_add]
    refine (Cell.mem_about (G := 𝔾)).2 ((Cell.mul_mem_scale pr).2 ((congrArg (fun u : Gd => (u, _) ∈ β₁) ?_).mp (margin x k y l _ b)))
    change _ = shift p q γ * (LeafGroup.toTranslationGroup (Γ.toGc δ * g₀))⁻¹
    simpa [shift, mul_assoc] using congr(LeafGroup.toTranslationGroup $e).symm
  refine ⟨γ, fun j a b => (close j a b).trans (inv_pow_anti (by omega)), ⟨δ, f⟩, fun p k => fun
    | 0 => bE _ (k 0) | 1 => key (p := g) (by simpa using mem_of_mem_nhds near) (k 1) | 2 => key ?_ (k 2)⟩
  obtain ⟨y, n, e⟩ := supp (k 0)
  rwa [show y = (p 0)⁻¹ * g from LeafGroup.isOpenEmbedding_groupInclusion.injective (by simpa [shift] using e)] at n

end SteinbergForms.Lam.Turn
