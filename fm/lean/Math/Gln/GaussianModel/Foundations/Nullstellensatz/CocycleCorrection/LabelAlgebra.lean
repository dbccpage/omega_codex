import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.ApproximateCocycle

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Correction
open Galois MeasureTheory Filter Topology Set Equiv Label

variable {L : Lin} {G A T : Type} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

section
variable [Tensor L] [Complete L] {S : Set Site} {g : Perm Site} {P : Spins} {W : Label L (ℕ → ℕ → G)}

omit [Complete L] in
theorem IsArray.isCocycle (h : IsArray P W) (e : ∀ᵐ ω ∂W.law, ω 0 1 * ω 1 2 = ω 0 2) (n : S.Countable) (d : Disjoint S (g '' S))
    (m : ∀ q, P.site (0, q) ∈ S) (f : ∀ q, g (P.site (0, q)) = P.site (1, q)) : (W.map fun ω => ω 0 1).IsCocycle S g := by
  have l : P.sites {0, 1} ⊆ S ∪ g '' S := by
    rintro _ ⟨⟨_, q⟩, rfl | rfl, rfl⟩; exacts [.inl (m q), .inr ⟨_, m q, f q⟩]
  refine ⟨n, d, (h.on 0 1).subset l, fun h' k r => ?_⟩
  obtain ⟨π, fix, third⟩ := Site.exists_glue₂ (P.countable_sites {0, 1}) (P.countable_sites {2}) 1 (k * P.move (swap 1 2))
    (P.disjoint_sites (by simp)) (by
      rw [Perm.coe_one, image_id, disjoint_right]
      rintro _ ⟨_, ⟨⟨_, q⟩, rfl, rfl⟩, rfl⟩ x
      have y := l x
      simp only [Perm.mul_apply, Spins.move_site, swap_apply_right, ← f] at y
      obtain y | ⟨s, y, z⟩ := y
      · exact disjoint_left.1 d (k.injective (r _ y).2.1 ▸ y) ⟨_, m q, rfl⟩
      · exact disjoint_left.1 d y ⟨_, m q, h'.injective (by rw [(r _ y).1, z, (r _ (m q)).2.2])⟩)
  have f₀ q : π (P.site (0, q)) = P.site (0, q) := fix _ (by simp)
  have f₁ q : π (P.site (1, q)) = P.site (1, q) := fix _ (by simp)
  have f₂ q : π (P.site (2, q)) = k (P.site (1, q)) := by simpa using third (P.site (2, q)) (by simp)
  replace r q := r _ (m q); simp only [f] at r
  have mv x y a b : (W.map fun ω => ω a b).image (perm (P.move (swap x y))) = W.map fun ω => ω (swap x y a) (swap x y b) := by
    rw [Label.image_map, h.move, Label.map_map]; rfl
  have c₁₃ := mv 1 2 0 1
  have c₂₃ := mv 0 1 0 2
  simp only [show swap 1 2 0 = 0 from rfl, show swap 0 1 2 = 2 from rfl, swap_apply_left] at c₁₃ c₂₃
  have := IsMul.image (perm π) (show IsMul (W.map fun ω => ω 0 1) (W.map fun ω => ω 1 2) (W.map fun ω => ω 0 2) from
    ⟨W.map fun ω => (ω 0 1, ω 1 2), by simp, by simp, by rw [Label.map_map]; exact map_congr_ae e⟩)
  rw [← c₂₃, ← c₁₃, (h.on 0 1).fixed fix] at this; simp only [perm_perm] at this
  convert this using 1 <;> refine (h.on 0 1).congr ?_ <;> rintro _ ⟨⟨_, q⟩, rfl | rfl, rfl⟩ <;> simp [swap_apply_def, f₀, f₁, f₂, r q]

theorem isCocycle_twist {a c : Label L G} (h : c.IsCocycle S g) (o : a.In (On S)) (p : a.Commute c) (q : (a.image (perm g)).Commute c) :
    (a * c * (a.image (perm g))⁻¹).IsCocycle S g := by
  refine ⟨h.countable, h.disjoint, ((o.subset subset_union_left).mul h.on (On.closed _)).mul ((o.copy g).subset subset_union_right).inv (On.closed _),
    fun h' k r => ?_⟩
  obtain ⟨cc, e⟩ := isMul_iff.1 (h.mul h' k r)
  have e₁ : a.image (perm h') = a.image (perm g) := o.congr fun s m => (r s m).1
  have e₂ : a.image (perm k) = a := o.fixed fun s m => (r s m).2.1
  have e₃ : (a.image (perm g)).image (perm h') = (a.image (perm g)).image (perm k) := (o.copy g).congr (forall_mem_image.2 fun s m => (r s m).2.2)
  have s₁ : h' '' S = g '' S := image_congr fun s m => (r s m).1
  have s₂ : k '' S = S := Site.image_of_fix fun s m => (r s m).2.1
  have s₃ : h' '' (g '' S) = k '' (g '' S) := image_congr (forall_mem_image.2 fun s m => (r s m).2.2)
  have d₁₃ := (disjoint_image_iff k.injective).2 h.disjoint
  have d₂₃ := (disjoint_image_iff h'.injective).2 h.disjoint
  rw [s₂] at d₁₃; rw [s₁, s₃] at d₂₃
  have p' := (commute_image (perm h')).2 p; have q' := (commute_image (perm h')).2 q
  rw [e₁] at p'; rw [e₃] at q'
  have o₃ := (o.copy g).copy k
  have far : a.Commute (c.image (perm h')) := o.commute (h.on.copy h') (by rw [image_union, s₁, s₃]; exact h.disjoint.union_right d₁₃)
  obtain ⟨w, w₁, w₂, w₃, w₄⟩ := exists_joint₄ ((o.commute (o.copy g) h.disjoint).mul_left q.symm) (far.mul_left cc)
    ((o.commute o₃ d₁₃).mul_left (h.on.commute o₃ (d₁₃.union_left d₂₃))) p' ((o.copy g).commute o₃ d₂₃) q'.symm
  simp only [Label.image_mul, Label.image_inv, e₁, e₂, e₃]
  rw [← e, ← p.mul_assoc far cc, ← w₁, ← w₄, ← w₂, ← w₃, isMul_iff]
  simp [mul_assoc]

end

variable [Ranked L] [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A] [MeasurableSpace T] {a b : Label L A} {y : Label L T}

theorem event_biUnion {β : Type} (y : Label L T) (s : Finset β) {V : β → Set T} (m : ∀ t, MeasurableSet (V t)) :
    y (⋃ t ∈ s, V t) = s.sup fun t => y (V t) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert t s _ i => rw [Finset.set_biUnion_insert, y.union (m t) (s.measurableSet_biUnion fun t _ => m t), i, Finset.sup_insert]

theorem excess_finsetSup_le_card_mul₂ {β : Type} (s : Finset β) {X : β → L.Sub Unit} {Y} {δ : ℝ} (h : ∀ t, exc (X t) Y ≤ δ) : exc (s.sup X) Y ≤ s.card * δ := by
  induction s using Finset.cons_induction with
  | empty => simp [exc]
  | cons t s _ i => grw [Finset.sup_cons, excess_sup_le₂, i, h]; simp; linarith

variable [Complete L] [TopologicalSpace T] [CompactSpace T] [TopologicalSpace.PseudoMetrizableSpace T] [BorelSpace T] {F F' : T → G} {V V' : Set G}

theorem finite_mul_apply (c : a.Commute y) (x : A → G) (m : Measurable F) (v : MeasurableSet V) :
    (a.map x * y.map F) V = Finset.univ.sup fun s => a {s} ⊓ y {p | x s * F p ∈ V} := by
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨w, rfl, rfl⟩ := c.exists_joint
  have k s : MeasurableSet {p | x s * F p ∈ V} := (m.const_mul _) v
  simp only [Label.map_map, map_mul_map, w.map_apply v, w.map_apply (k _), w.map_apply (measurableSet_singleton (α := A) _),
    ← w.inter (measurable_fst (measurableSet_singleton _)) (measurable_snd (k _))]
  rw [← event_biUnion _ _ fun s => (measurable_fst (measurableSet_singleton s)).inter (measurable_snd (k s))]
  congr 1; ext; simp

theorem excess_mul_le_of_near_commute (ca : a.Commute y) (cb : b.Commute y) (x : A → G) (m : Measurable F) (m' : Measurable F') (v : MeasurableSet V)
    (v' : MeasurableSet V') {δ : ℝ} (h : ∀ s, exc (a {s}) (Finset.univ.sup fun t => a {s} ⊓ b {t}) ≤ δ)
    (k : ∀ s t, rk (a {s} ⊓ b {t} ⊓ y ({p | x s * F p ∈ V} \ {p | x t * F' p ∈ V'})) ≤ δ) :
    exc ((a.map x * y.map F) V) ((b.map x * y.map F') V') ≤ Fintype.card A * (δ + Fintype.card A * δ) := by
  rw [finite_mul_apply ca x m v, finite_mul_apply cb x m' v']
  refine excess_finsetSup_le_card_mul₂ _ fun s => ?_
  have u : MeasurableSet {p | x s * F p ∈ V} := (m.const_mul _) v
  specialize k s; generalize {p | x s * F p ∈ V} = U at u k
  have i t : y.Inv (a {s} ⊓ b {t}) := y.Inv.inf (ca.symm _) (cb.symm _)
  have e (B : Finset A) : (B.sup fun t => a {s} ⊓ b {t}) ⊓ y U = B.sup fun t => a {s} ⊓ b {t} ⊓ y U := by
    induction B using Finset.cons_induction with
    | empty => simp
    | cons t B _ e => simpa [← e] using Cuts.sup_inf u (i t U u) (y.Inv.finsetSup (s := B) (fun t _ => i t) U u)
  refine (excess_triangle₄ _ _ _).trans (add_le_add ((excess_inf_right_le ..).trans (h s)) ?_)
  rw [e]; refine excess_finsetSup_le_card_mul₂ _ fun t => ?_
  have u' : MeasurableSet {p | x t * F' p ∈ V'} := (m'.const_mul _) v'
  have c := Cuts.inf_union (u.inter u') (u.diff u') disjoint_sdiff_inter.symm (i t _ (u.inter u'))
  simp only [inter_union_sdiff, Lin.Sub.pow_unit] at c
  grw [c, excess_sup_le₂, excess_eq_zero₂.2, excess_le_rk₂, k, zero_add]
  exact le_trans (inf_le_inf inf_le_right (y.mono u' inter_subset_right)) (Finset.le_sup (f := fun t => b {t} ⊓ y {p | x t * F' p ∈ V'}) (Finset.mem_univ t))

end GaussianFoundations.Nullstellensatz.Correction
