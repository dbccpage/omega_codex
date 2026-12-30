import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Bezout.ImageSpan
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.StableRelations

namespace SteinbergRankThree.Separation.Coords
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Finset Polynomials

variable [Datum] {K : Lin} [Tensor K] [Complete K] [IsRich K] {𝒞 : Coords K}

theorem _root_.SteinbergRankThree.Separation.Polynomials.HasImages.dependent {I : Type} [Fintype I] {n : ℕ} {S : I → Set Site} {α a b} {O : Fin n → K.Sub Unit}
    (h : HasImages S α a b O) (p : ∀ i, 0 < α i) : Dependent S α (n * a - b) O := by
  obtain ⟨T, o, x, y, z⟩ := h
  refine .of_images p o ?_ z
  have := card_nsmul_le_sum univ _ _ fun m _ => x m
  simp only [card_fin, nsmul_eq_mul] at this
  linarith

theorem Letter.IsMean.isFunction {ι : Type} {l : 𝒞.Letter ι} {Q y S X} (h : l.IsMean Q y S X) (c : S.Countable) {C w s η V} {f : Filter (Jets K)}
    (fib : IsFibre C f) (fn : ∀ v, ∀ᶠ 𝒥 in f, 𝒥.IsFunction w s V η fun u => 𝒞.val l.coord (l.isogeny⁻¹ • y l.side) l.scale (u * l.isogeny.1.1 + v)) :
    ∀ᶠ 𝒥 in f, 𝒥.IsFunction w s V η fun u => X fun _ => u := by
  obtain ⟨n, Q, v, g, T, sub, o, q, e, -⟩ := h
  have c' := c.preimage g.injective
  filter_upwards [fib.fresh (c'.union (c'.image g)), eventually_all.2 fun i => fn (l.shift + v i)] with 𝒥 d fn
  simp only [e, Letter.val, add_assoc]
  refine (Jets.IsFunction.mix fn (fun i => On.compl (q i) ?_) (c'.mono sub) fun _ _ => o ..).copy c' (fun u => ?_) d
  · exact Set.disjoint_sdiff_right.union_left (d.symm.mono_right (Set.sdiff_subset.trans Set.subset_union_left))
  · exact Partition.In.mix (fun i => On.mono (q i) Set.sdiff_subset) fun _ => On.mono (o ..) sub

theorem IsPolynomial.bezout_all (h : 𝒞.IsPolynomial) (ι : Type) [Fintype ι] [Nonempty ι] :
    ∃ C > 0, ∃ k V, (∀ a, ∀ η > 0, 0 < k a η ∧ IsOpen (V a η) ∧ 0 ∈ V a η) ∧ ∀ Q, 𝒞.Bezout ι C k V Q := by
  obtain ⟨C, f, fib, fn⟩ := h
  choose! k hk V hV fn using fn
  choose! W op zero half using fun a η p => exists_open_nhds_zero_half (hV a η p)
  have card : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  refine ⟨(max C 1 ^ 4) ^ Fintype.card ι, by positivity, fun a η => 2 * Fintype.card ι * k a η, W,
    fun a η p => ⟨mul_pos (by positivity) (hk a η p), op a η p, zero a η p⟩, ?_⟩
  intro Q y I _ l X S α η hyp dS c sub oc t ht n u O carry
  choose mean cS hα hη o using hyp
  have hk i := hk (l i).coord _ (hη i)
  have nhd i {V : Set Addr} (h : V ∈ 𝓝 0) : {x | x * (l i).isogeny.1.1 ∈ V} ∈ 𝓝 0 := (continuous_mul_const _).tendsto' _ _ (zero_mul _) h
  have := hasImages (O := O) (u := u) (t := t / Fintype.card ι) (side := fun i => (l i).side) (fun k => fib (y k))
    (fun i => (mean i).isFunction (cS i) (fib _) (fn _ _ (hη i) _ _ _)) (fun i => mul_pos (hk i) (div_pos (Real.exp_pos _) (modulus_pos _)))
    (fun i => div_pos (Real.exp_pos _) (hk i)) (fun i => (hα i).le) (fun i => (hη i).le) (fun i => nhd i (hV _ _ (hη i))) cS dS (fun i _ => (o i _).1)
    (fun i _ => (o i _).2) sub oc (by positivity) (iInter_mem.2 fun i => nhd i ((op (l i).coord _ (hη i)).mem_nhds (zero _ _ (hη i)))) fun m v h => ?_
  · convert this.dependent hα using 2
    · rw [max_eq_left (fib (y Classical.ofNonempty)).one_le, div_pow, mul_div_assoc]
    · rw [pow_mul, sum_div]
      congr! 4 with i
      simp only [Letter.degree]; field_simp
  obtain ⟨u₀, a, b⟩ := carry m v fun k _ => h k
  refine ⟨fun i => u₀ i (l i).side, fun i x h => ?_, fun Y h => b Y fun J thick => (h J ?_).trans (sup_congr rfl fun i _ => ?_).le⟩
  · simpa [← add_mul] using half _ _ (hη i) _ (Set.mem_iInter.1 h i) _ (a i)
  · rw [mul_div_cancel₀ _ (by positivity)]
    exact thick.trans (sum_le_sum fun i _ => div_le_div_of_nonneg_left (Real.exp_nonneg _) (hk i) (le_mul_of_one_le_left (hk i).le (by linarith)))
  · obtain ⟨_, _, _, _, _, -, -, -, e, -⟩ := mean i
    simp only [e, Letter.val]

theorem IsPolynomial.bezout (h : 𝒞.IsPolynomial) (ι : Type) [Fintype ι] [Nonempty ι] : ∃ C > 0, ∃ (k V : _) (Q : ∀ n, Partition K (Fin (n + 1))),
    (∀ a, ∀ η > 0, 0 < k a η ∧ IsOpen (V a η) ∧ 0 ∈ V a η) ∧ (∀ n i, rk (Q n i) = (n + 1 : ℝ)⁻¹) ∧ 𝒞.Bezout ι C k V Q := by
  obtain ⟨C, p, k, V, a, b⟩ := h.bezout_all ι
  choose Q hQ _ using fun n => (rich_top (Ω := K)).packings.exists_uniform (Fin (n + 1)) Set.countable_empty
  exact ⟨C, p, k, V, Q, a, by simpa using hQ, b Q⟩

end SteinbergRankThree.Separation.Coords
