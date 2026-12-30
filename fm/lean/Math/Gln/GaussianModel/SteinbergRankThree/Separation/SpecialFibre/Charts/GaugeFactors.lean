import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.TestPullback

namespace SteinbergRankThree.Separation.Coords.BezoutWitnessCost
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable [Datum] {K : Lin} [Tensor K] {ι J : Type} [Fintype ι] [Finite J] {𝒞 : Coords K} (𝒮 : 𝒞.BezoutWitnessCost ι)

theorem exists_factors {Γ : 𝒞.Gauge ι J} {y η n} {t v : Fin (n + 1) → Addr} (h : Γ.EvenOn y η t v) :
    ∃ (Q : Partition K (Fin (n + 1))) (S T : Set Site) (α : J → ℝ), S.Countable ∧ T ⊆ S ∧ (∀ j y s u, On T (𝒞.val (Γ.letter j).coord y s u)) ∧
      Q.In (On (S \ T)) ∧ (∀ p, rk (Q p) = (n + 1 : ℝ)⁻¹) ∧ ∀ j (g : Equiv.Perm Site) S', g '' S ⊆ S' → S'.Countable →
        𝒮.IsFactor y (Γ.letter j) S' (α j) η fun u => perm g (Q.mix fun p => (Γ.letter j).val y (u · + t p) (v p)) := by
  choose α h using h
  choose T c o using fun j => 𝒞.on (Γ.letter j).coord
  have o j y s u := On.mono (o j y s u) (Set.subset_iUnion T j)
  have c := Set.countable_iUnion c
  generalize ⋃ j, T j = T at c o
  obtain ⟨U, k, q⟩ := (𝒮.Q n).exists_on
  obtain ⟨f, d⟩ := Site.exists_disjoint k c
  refine ⟨(𝒮.Q n).image (perm f), T ∪ f '' U, T, α, c.union (k.image f), by simp, o, (q.copy f).subset (by grind), by simp [𝒮.uniform],
    fun j g S l s => ⟨?_, s, fun u => ?_⟩⟩
  · rw [Set.image_subset_iff] at l
    refine ⟨n, _, fun p => t p * (Γ.letter j).isogeny.1 + v p, g, T, Set.subset_union_left.trans l, o j, (q.copy f).subset (by grind), fun u => ?_, f, rfl⟩
    simp only [Letter.val, add_mul]; congr! 4; abel
  rw [Emb.rk_eq, Partition.rk_mix _ fun _ => (q.copy f).off_of_disjoint d (by exact o ..)]
  simpa [𝒮.uniform, div_eq_inv_mul, mul_sum] using h j u

variable (J) in
theorem exists_seeded {δ : ℝ} (e : 0 < δ) : ∃ d > 0, ∀ η ≤ d, ∀ {P y} {Γ : 𝒞.Gauge ι J} {N : Type} [Finite N] {u : N → ι → Addr} {G a b},
    Γ.Sampled P y η u G a b δ → 0 ≤ a → 0 ≤ b → 𝒮.Seeded P y Γ.letter η u G a b d := by
  classical
  have := Fintype.ofFinite J
  obtain ⟨r, r0, r1, small⟩ : ∃ r > 0, r ≤ 1 ∧ Fintype.card J * r ≤ δ / 48 := by
    obtain ⟨r, p, l⟩ := exists_pos_mul_lt (a := δ / 48) (by positivity) (Fintype.card J)
    exact ⟨min 1 r, by positivity, min_le_left .., by grw [min_le_right, l]⟩
  have q0 : 0 < r ^ Fintype.card J / (Fintype.card J + 1) := by positivity
  refine ⟨min r (δ / 8 * (r ^ Fintype.card J / (Fintype.card J + 1))), by positivity, fun η l P y Γ N _ u G a b ⟨n, t, v, ev, h⟩ _ _ => ?_⟩
  have l := l.trans (min_le_left ..)
  obtain ⟨Q, S, T, α, c, sub, o, q, un, fac⟩ := 𝒮.exists_factors ev
  obtain ⟨g, cp, -⟩ := exists_copies J Set.countable_empty c c (by simp)
  have fac j := fac j (g j) _ le_rfl (c.image _)
  let A i j := P.emb (Q.mix fun p => (Γ.letter j).val y (u i · + t p) (v p))
  have near i j : |rk (A i j) - α j| ≤ η := by simpa [A] using (fac j).near (u i)
  have h : SeparatedByTest G a b (δ / 2) fun i => .pi (A i) := by
    simpa only [A, Q.map_mix] using h.mix (half_lt_self e) (c.mono sub) (fun _ _ _ => P.emb.on (o ..)) ((q.subset (Set.sdiff_subset_compl ..)).emb P.emb) (by simpa)
  obtain ⟨U, k, h⟩ := Site.exists_large h.eventually_inf_pow
  let F : Finset J := {j | 2 * r ≤ α j}
  obtain ⟨R, f, off, rank, d⟩ := exists_convert (A := A) (F := F) c (fun i j => P.emb.on ((q.subset Set.sdiff_subset).mix fun _ => On.mono (o ..) sub))
    cp.pairwise r0.le r1 (fun i j m => by linarith [abs_le.1 (near i j), (mem_filter.1 m).2]) k (mul_pos (div_pos e (by simp : (0 : ℝ) < 16)) q0)
  rw [← rank] at q0 d ⊢
  refine ⟨F, _, _, α, fun j m => ⟨min_le_of_left_le (by linarith [(mem_filter.1 m).2]), fac j⟩, cp.pairwise, .pull (f := f) (δ := δ / 4 * rk R)
    ((h R off).near (ε := δ / 8 * rk R) (fun i => ?_) (by linarith)) (min_lt_of_right_lt (by nlinarith))⟩
  have s : ∑ j ∈ Fᶜ, rk (A i j) ≤ Fintype.card J • (3 * r) := by
    grw [← card_le_univ Fᶜ]
    · exact sum_le_card_nsmul _ _ _ fun j m => by linarith [abs_le.1 (near i j), show α j < 2 * r by simpa [F] using m]
  rw [nsmul_eq_mul] at s
  simp only [Hom.map_finsetInf, SitedFieldEmbedding.map_perm]
  exact (dist_comm ..).trans_le ((d i).trans (by nlinarith))

end SteinbergRankThree.Separation.Coords.BezoutWitnessCost
