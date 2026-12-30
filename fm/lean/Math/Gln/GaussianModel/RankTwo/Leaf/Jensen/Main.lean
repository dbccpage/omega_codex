import Gln.GaussianModel.RankTwo.Leaf.Jensen.PowerDirectImage

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology ValuedField Finset Jensen
open scoped Matrix

variable {τ : Scale} {F K : Lin} [Tensor F] [Complete F] [IsRich F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓕 : Functions 𝒜}

theorem Heights.Counts.jensen [LabelClaim] {H : Heights 𝓕} (h : H.Counts) (V : Place 𝓕 K) : V.Jensen H := by
  intro ι α β _ A M M' u s P w t c a b f top bot comm o z lo hi
  have ab := sub_nonneg.2 ((sum_le_sum (lo · · 0)).trans (hi 0))
  refine ((Place.Degree.of_span (V := V) (H := H) (M := fun j : Option β => j.elim M M') (L := M) (Y := ⊤) f (by simpa) (bot _ (by simp))
    (by simpa [Option.forall] using comm)).sum_le none some (u := u) (c := c) o ab fun A M f r m => ?_).trans' (by simp [Place.exponent_eq_value, ← V.expAt_swap])
  obtain rfl | n := s.eq_empty_or_nonempty
  · simpa using mul_nonneg (H.nonneg f) ab
  have := n.to_subtype
  obtain ⟨C, C0, le⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i : s => tendsto_natCast_atTop_atTop.eventually_ge_atTop (∑ j : u, |c j i|))).exists
  have : Continuous fun η => (H.ht A + η) * (b - ∑ j : u, a j) + 2 * Fintype.card u * Fintype.card s * C * η := by fun_prop
  refine ge_of_tendsto (x := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds (this.tendsto' _ _ (by simp [sum_attach])))
    (eventually_nhdsWithin_of_forall fun η p => ?_)
  obtain ⟨L, full, off, images⟩ := exists_images V h f r m none (fun i : s => o i i.2) p
  obtain ⟨d, d0, deep⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun l => eventually_all.2 fun l' => (full.comm l' l).eventually)).exists
  choose x e using fun i => (eventually_joins V (fun i : s => w i) (t ·) i).exists
  replace e (j i) : (joins V (fun i : s => w i) (t ·) *ᵥ (c j ·)) i = ∑ k ∈ s, c j k * V.level (w k) (t k) (x i) := by
    rw [← sum_coe_sort s]; exact sum_congr rfl fun k _ => by rw [e, mul_comm]
  refine ((images.volumes full off d0 deep).jensen (α := s) (β := u) (c := fun j i => c j i) (a := (a ·)) (isSymm_joins ..)
    (fun j => (sum_coe_sort ..).trans (z j j.2))
    (fun j i => e .. ▸ lo j j.2 _) (fun i => by simpa only [e] using (sum_coe_sort ..).trans_le (hi (x i))) C0 le).trans_eq' (sum_congr rfl fun j _ => ?_)
  rw [← sum_coe_sort s]; simp [dotProduct, V.exponent_swap A _ (M none) (M (some _)), MeasureTheory.integral_neg]

instance [BaseClaim] : HeightClaims := ⟨fun 𝓕 => (BaseClaim.heights 𝓕).imp fun _ h _ _ _ V => h.jensen V⟩

end RankTwoForms.Leaf
