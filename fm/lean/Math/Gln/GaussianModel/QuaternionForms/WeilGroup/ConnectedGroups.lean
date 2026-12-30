import Gln.GaussianModel.QuaternionForms.WeilGroup.CompactLieGroups
import Gln.GaussianModel.QuaternionForms.WeilGroup.HasseArf

namespace QuaternionForms.Weil
open Subgroup Local Filter Topology Function GaussianFoundations.Lie WeilGroup
variable {D G : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space D]
  {R : ℝ → Subgroup D} {size : D → ℝ} {J : Subgroup D} {θ : D}

theorem Stepanov.subsingleton (st : Stepanov R size) (h : IsFiltration R) [CompactSpace G] [T2Space G] [IsLie G] [ConnectedSpace G] (le : J ≤ R 0)
    (o : IsOpen (J : Set D)) (χ : J →* G) (c : Continuous χ) (s : Surjective χ) (n : θ ∈ normalizer (J : Set D)) (large : 10 ^ 4 ≤ size θ)
    (cen : ∀ a b : J, b = θ * a * θ⁻¹ → χ b = χ a) : Subsingleton G := by
  by_contra! _
  obtain ⟨S, _, _, f, _, _, _, _, cf, sf, sim⟩ := exists_similar G
  have := sf.compactSpace cf
  have := sf.connectedSpace cf
  obtain ⟨ε, pos, H⟩ := st _ large S fun _ => (PreconnectedSpace.infinite (X := S)).false.elim
  have F := h.up o le
  let A (r) := ((up R J r).subgroupOf J).map (f.comp χ)
  have top (k : ℕ) : A (1 + k * ε) = ⊤ := by
    induction k with
    | zero => simpa [A, h.up_start o le le_rfl] using map_top_of_surjective (f.comp χ) (sf.comp s)
    | succ k ih =>
      by_contra ne
      obtain ⟨g, cg, sg, l⟩ := sim _ ((normal_subgroupOf_of_le_normalizer ((h.up_zero o le).ge.trans (F.normal _))).map (f.comp χ) (sf.comp s))
        (((J.isClosed_of_isOpen o).isClosedEmbedding_subtypeVal.isCompact_preimage (F.compact _)).image (cf.comp c)).isClosed ne
      refine H J le o (g.comp (f.comp χ)) (cg.comp (cf.comp c)) θ n rfl (fun a b e => congr(g (f $(cen a b e)))) (1 + k * ε) (by simp; positivity) ?_ ?_
      · rw [← Subgroup.map_map, ← map_top_of_surjective g sg]; exact congrArg _ ih
      · rwa [Subgroup.map_le_iff_le_comap, Nat.cast_succ, add_one_mul, ← add_assoc] at l
  obtain ⟨V, v, small⟩ := (IsLie.eventually_le_ker (f.comp χ) (cf.comp c)).exists_mem_of_smallSets
  obtain ⟨U, u, sub⟩ := (mem_nhds_subtype _ _ _).1 v
  obtain ⟨r, l⟩ := F.exists_subset u
  obtain ⟨k, lt⟩ := exists_nat_gt (r / ε)
  exact top_ne_bot ((top k).symm.trans ((Subgroup.map_eq_bot_iff _).2 (small _ fun g m => sub (l (F.anti (by linarith [(div_lt_iff₀ pos).1 lt]) m)))))

theorem Stepanov.profinite (st : Stepanov R size) (h : IsFiltration R) (b : Balanced D) (large : ∀ k > 0, ∀ a ∈ R 0, 10 ^ 4 ≤ size (a * θ ^ k))
    {V} (n : V ∈ 𝓝 (1 : D)) : ∃ N : Subgroup D, IsOpen (N : Set D) ∧ ↑N ⊆ V := by
  obtain ⟨N, _, le, _, sub, _⟩ := b.exists_lie h.isOpen (h.compact 0) n
  let π := QuotientGroup.mk' N
  have q : IsOpenQuotientMap π := QuotientGroup.isOpenQuotientMap_mk
  let I := (R 0).map π
  let G := connectedComponentOfOne (D ⧸ N)
  have oi : IsOpen (I : Set (D ⧸ N)) := q.isOpenMap _ h.isOpen
  have ci := (h.compact 0).image q.continuous
  have gi : G ≤ I := IsClopen.connectedComponent_subset ⟨I.isClosed_of_isOpen oi, oi⟩ I.one_mem
  have : CompactSpace I := isCompact_iff_compactSpace.1 ci
  have : CompactSpace G := isCompact_iff_compactSpace.1 (ci.of_isClosed_subset isClosed_connectedComponent gi)
  have : ConnectedSpace G := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have o : IsOpen (G.comap π : Set D) := (isOpen_mono (H₁ := (connectedComponentOfOne I).map I.subtype) (H₂ := G)
    (continuous_subtype_val.image_connectedComponent_subset (1 : I)) (oi.isOpenMap_subtype_val _ (isOpen_component I))).preimage q.continuous
  obtain ⟨k, pos, _, m, cen⟩ := (b.map q).exists_inner G (π θ)
  obtain ⟨a, ma, rfl⟩ := gi m
  have := st.subsingleton h (θ := a * θ ^ k) ((Subgroup.comap_mono gi).trans (comap_map_eq_self (by simpa [π])).le) o (π.subgroupComap G)
    ((q.continuous.comp continuous_subtype_val).subtype_mk _) (π.subgroupComap_surjective G q.surjective) (le_normalizer_of_normal (mem_top _))
    (large k pos a ma) fun x y e => Subtype.ext ((congrArg π e).trans (cen _ x.2))
  exact ⟨N, by rwa [G.eq_bot_of_subsingleton, MonoidHom.comap_bot, QuotientGroup.ker_mk'] at o, sub⟩

variable {p : ℕ} [prime : Fact p.Prime] {q : D →* WeilGroup p}

theorem Over.injective (h : Over R q) : Injective q := by
  refine (injective_iff_map_eq_one q).2 fun g e => by_contra fun n => ?_
  obtain ⟨θ, f, -, d, large, -⟩ := h.exists_frobenius h.filt.isOpen (10 ^ 4)
  obtain ⟨N, o, sub⟩ := h.stepanov.profinite (θ := θ) h.filt h.balanced (fun k pos a m => by
    have z : deg (q a) = 0 := (h.comap_zero.ge m).1
    rw [map_mul, show ∀ v w : WeilGroup p, deg (v * w) = deg v + deg w from fun _ _ => rfl, z, map_pow, deg_pow, d, zero_add]
    exact mod_cast large.trans (Nat.pow_le_pow_right prime.1.pos (Nat.le_mul_of_pos_left f pos))) (compl_singleton_mem_nhds (Ne.symm n))
  exact sub (h.ker_le o e) rfl

end QuaternionForms.Weil
