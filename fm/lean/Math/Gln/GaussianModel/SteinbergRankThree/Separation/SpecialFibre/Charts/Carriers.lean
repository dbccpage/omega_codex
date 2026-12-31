import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.Defs
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.LargeDeviations

namespace SteinbergRankThree.Separation.Coords
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset
open scoped Pointwise

variable [Datum] {K : Lin} [Tensor K] {ι B N N' : Type} [Fintype ι] {𝒞 : Coords K} {𝒮 : 𝒞.BezoutWitnessCost ι} {y : ι → CMPoint} {S T T' : Set Site}
  {c c' : Set Addr} {t κ κ' α β η : ℝ} {u : N → ι → Addr} {O O' : N → K.Sub Unit} {l : 𝒞.Letter ι} {X : (ι → Addr) → K.Sub Unit}

theorem Letter.IsMean.on_sites {Q} (h : l.IsMean Q y S X) (u) : On S (X u) := by
  obtain ⟨n, Q, v, g, T, s, o, q, e, -⟩ := h
  rw [e, on_perm]; exact (q.subset Set.sdiff_subset).mix fun _ => On.mono (o ..) s

theorem Letter.IsMean.copy {Q} (h : l.IsMean Q y S X) (g : Equiv.Perm Site) (s : g '' S ⊆ T) : l.IsMean Q y T fun u => perm g (X u) := by
  obtain ⟨n, Q, v, g', U, l, o, q, e, k⟩ := h
  have a : g' ⁻¹' S ⊆ ⇑(g * g') ⁻¹' T := fun _ m => s ⟨_, m, rfl⟩
  exact ⟨n, Q, v, g * g', U, l.trans a, o, q.subset (Set.sdiff_subset_sdiff_left a), fun u => by rw [perm_mul, ← e], k⟩

theorem Letter.IsMean.periodic {Q} (h : l.IsMean Q y S X) {p} (m : p * l.isogeny.1.1 ∈ 𝒞.periods l.coord) (u : ι → Addr) : X (u · + p) = X u := by
  obtain ⟨n, Q, v, g, T, -, -, -, e, -⟩ := h
  simp only [e, Letter.val, add_mul, add_right_comm _ (p * _), m _ _ _]

namespace BezoutWitnessCost

theorem Carries.pos (h : 𝒮.Carries y T c t κ β u O) : 0 < β := by
  obtain ⟨I, _, l, X, S, α, η, h, -, -, -, rfl, -⟩ := h
  exact prod_pos fun i _ => (h i).2.2.1

theorem Carries.countable (h : 𝒮.Carries y T c t κ β u O) : T.Countable := by
  obtain ⟨I, _, l, X, S, α, η, -, -, h, -⟩ := h; exact h

theorem Carries.cover (h : 𝒮.Carries y T c t κ β u O) {u' : N' → ι → Addr} {O' : N' → K.Sub Unit} (k : κ ≤ κ')
    (e : ∀ m', ∀ v' ∈ Set.univ.pi fun _ : ι => c', ∃ m, ∃ v ∈ Set.univ.pi fun _ : ι => c, u m + v = u' m' + v' ∧ O m ≤ O' m') :
    𝒮.Carries y T c' t κ' β u' O' := by
  obtain ⟨I, _, l, X, S, α, η, h, d, s, cost, p, o⟩ := h
  refine ⟨I, _, l, X, S, α, η, h, d, s, cost.trans k, p, fun m' v' i => ?_⟩
  obtain ⟨m, v, i, e, le⟩ := e m' v' i
  exact (o m v i).imp fun w ⟨a, b⟩ => ⟨e ▸ a, fun Y x => (b Y x).trans le⟩

theorem Carries.copy (h : 𝒮.Carries y T c t κ β u O) (g : Equiv.Perm Site) (s : g '' T ⊆ T') (k : T'.Countable) :
    𝒮.Carries y T' c t κ β u fun m => perm g (O m) := by
  obtain ⟨I, _, l, X, S, α, η, h, d, -, cost, p, o⟩ := h
  refine ⟨I, _, l, fun i u => perm g (X i u), (g '' S ·), α, η, fun i => ⟨(h i).1.copy g le_rfl, (Set.image_mono (h i).2.1).trans s, by simpa using (h i).2.2⟩,
    fun i j n => (Set.disjoint_image_iff g.injective).2 (d n), k, cost, p, fun m v i => (o m v i).imp fun w ⟨a, b⟩ => ⟨a, fun Y => ?_⟩⟩
  rw [← perm_perm_inv g Y]; simpa only [← Hom.map_finsetSup, Emb.le_iff] using b _

theorem Carries.prod {F : Finset B} {T : B → Set Site} {κ β : B → ℝ} {O : B → N → K.Sub Unit} (h : ∀ b ∈ F, 𝒮.Carries y (T b) c t (κ b) (β b) u (O b))
    (d : Set.Pairwise F fun a b => Disjoint (T a) (T b)) : 𝒮.Carries y (⋃ b ∈ F, T b) c t (∑ b ∈ F, κ b) (∏ b ∈ F, β b) u fun m => F.inf (O · m) := by
  choose I _ l X S α η h d' s cost p o using fun b : F => h b b.2
  refine ⟨Σ b, I b, inferInstance, fun i => l _ i.2, fun i => X _ i.2, fun i => S _ i.2, fun i => α _ i.2, fun i => η _ i.2,
    fun ⟨b, i⟩ => ⟨(h b i).1, Set.subset_iUnion₂_of_subset b.1 b.2 (h b i).2.1, (h b i).2.2⟩, ?_, F.countable_toSet.biUnion fun b m => s ⟨b, m⟩, ?_, ?_, fun m v i => ?_⟩
  · rintro ⟨a, i⟩ ⟨b, j⟩ n
    obtain rfl | e := eq_or_ne a b
    exacts [d' a (by simpa using n), (d a.2 b.2 (by simpa)).mono (h a i).2.1 (h b j).2.1]
  · rw [Fintype.sum_sigma, ← sum_coe_sort F]; exact sum_le_sum fun b _ => cost b
  · simp only [Fintype.prod_sigma, p, prod_coe_sort]
  · choose w a k using fun b => o b m v i
    refine ⟨fun i => w _ i.2, fun _ => a .., fun Y x => Finset.le_inf fun b m => k ⟨b, m⟩ Y fun J => ?_⟩
    have := x (J.map (.sigmaMk _)); rwa [sum_map, sup_map] at this

theorem IsFactor.carries (h : 𝒮.IsFactor y l S α η X) (e : 0 < η) (a : 2 * η < α) {m r : ℕ} (g : Fin m → Equiv.Perm Site)
    (d : Pairwise fun a b => Disjoint (g a '' S) (g b '' S)) (k : t * 𝒮.k l.coord η ≤ (r + 1) * Real.exp l.scale)
    (o : ∀ i, ∀ v ∈ c, ∃ f, (v - f) * l.isogeny.1.1 ∈ 𝒮.V l.coord η + 𝒞.periods l.coord ∧ atLeast univ (fun a => perm (g a) (X (u i · + f))) (m - r) ≤ O i) :
    𝒮.Carries y (⋃ a, g a '' S) c t (m * (𝒮.k l.coord η * l.degree / t)) ((α - 2 * η) ^ m) u O := by
  refine ⟨Fin m, inferInstance, fun _ => l, fun a u => perm (g a) (X u), (g · '' S), fun _ => α - 2 * η, fun _ => η,
    fun i => ⟨h.isMean.copy _ le_rfl, Set.subset_iUnion (g · '' S) i, sub_pos.2 a, e, fun u => ?_⟩, d, Set.countable_iUnion fun _ => h.countable.image _,
      by simp, by simp, fun i v hv => ?_⟩
  · simp only [Emb.rk_eq]; linarith [(abs_le.1 (h.near u)).1]
  obtain ⟨f, ⟨x, hx, p, hp, (sum : x + p = _)⟩, le⟩ := o i _ (hv l.side trivial)
  obtain ⟨p, rfl⟩ : ∃ q, q * l.isogeny.1.1 = p := ⟨_, Units.inv_mul_cancel_right ..⟩
  refine ⟨fun _ s => u i s + f + p, fun _ => ?_, fun Y b => le_trans ?_ le⟩
  · convert hx; rw [eq_sub_of_add_eq sum, Pi.sub_apply, Pi.add_apply]; noncomm_ring
  obtain big | small := le_total m r; · simp [big]
  refine (le_atLeast_iff (r := r + 1) (fun a _ b _ n => On.indep (On.image (h.isMean.on_sites _) _) (On.image (h.isMean.on_sites _) _) (d n))
    (by simp; omega)).2 fun J _ n => ?_
  simp only [h.isMean.periodic hp (u i · + f)] at b
  exact b J (by simpa [n, ← mul_div_assoc, le_div_iff₀ (𝒮.cell _ η e).1])

end BezoutWitnessCost
end SteinbergRankThree.Separation.Coords
