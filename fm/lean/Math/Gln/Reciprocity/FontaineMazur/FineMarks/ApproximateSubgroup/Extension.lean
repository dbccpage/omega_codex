import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.SubgroupNoise

noncomputable section

open Function Set Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Fine

section

variable {A' A A'' : Type} [AddCommGroup A'] [AddCommGroup A] [AddCommGroup A''] {ι : A' →+ A} {q : A →+ A''}

variable (ι q) in
structure IsSplitting (e : A'' × A' ≃ A) : Prop where
  fst : ∀ x, q (e x) = x.1
  add : ∀ y a b, e (y, a + b) = ι a + e (y, b)

theorem exists_isSplitting (inj : Injective ι) (onto : Surjective q) (exact : ∀ x, q x = 0 ↔ ∃ a, ι a = x) :
    ∃ e, IsSplitting ι q e := by
  choose s hs using onto
  have fst a y : q (ι a + s y) = y := by rw [map_add, (exact _).2 ⟨a, rfl⟩, hs, zero_add]
  refine ⟨.ofBijective (fun x => ι x.2 + s x.1) ⟨fun x y e => ?_, fun x => ?_⟩, fun _ => fst .., 
    fun y a b => show ι (a + b) + s y = ι a + (ι b + s y) by simp [add_assoc]⟩
  · have := congrArg q e
    simp only [fst] at this
    exact Prod.ext this (inj (by simpa [this] using e))
  · obtain ⟨a, e⟩ := (exact (x - s (q x))).1 (by simp [hs])
    exact ⟨(q x, a), by simp [e]⟩

theorem isSplitting_prodComm : IsSplitting (.inl A' A'') (.snd _ _) (.prodComm _ _) := ⟨fun _ => rfl, by simp⟩

end

namespace Scale

variable {I : Type*} (S : Scale I) {P : I → Points} {A' A A'' : I → Type} [∀ i, AddCommGroup (A' i)]
  [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (A'' i)]

structure IsExtension (ι : ∀ i, A' i →+ A i) (q : ∀ i, A i →+ A'' i) (K' : ∀ i, Set (A' i)) (K : ∀ i, Set (A i))
    (K'' : ∀ i, Set (A'' i)) : Prop where
  preimage : ∀ (Ω : I → Type) (f : ∀ i, Ω i → A' i), S.Within f K' ↔ S.Within (fun i x => ι i (f i x)) K
  image : ∀ (Ω : I → Type) (f : ∀ i, Ω i → A'' i), S.Within f K'' ↔ ∃ k, S.Within k K ∧ S.Close f fun i x => q i (k i x)

variable {S} {ι : ∀ i, A' i →+ A i} {q : ∀ i, A i →+ A'' i} {K' : ∀ i, Set (A' i)} {K : ∀ i, Set (A i)}
  {K'' : ∀ i, Set (A'' i)} {e : ∀ i, A'' i × A' i ≃ A i}

variable (ι q) in
theorem IsApprox.isExtension (h : S.IsApprox K) :
    S.IsExtension ι q (fun i => almostPreimage (ι i) (K i)) K fun i => q i '' K i :=
  ⟨fun _ _ => (isAlmostHom ι).within_preimage h, fun _ _ => (isAlmostHom q).within_image⟩

theorem IsAlmostHom.within_equiv_image {e : ∀ i, A i ≃ A' i} (h : S.IsAlmostHom fun i => e i) {Ω : I → Type}
    {f : ∀ i, Ω i → A' i} : (S.Within f fun i => e i '' K i) ↔ S.Within (fun i x => (e i).symm (f i x)) K :=
  ⟨Maps.within (maps_of_mem (by simp)) h.symm, fun w => by simpa using maps_image.within h w⟩

theorem IsAlmostHom.shear {θ : ∀ i, A i → A' i} (h : S.IsAlmostHom θ) : S.IsAlmostHom fun i => shearBy (θ i) :=
  isAlmostHom_fst.prod (isAlmostHom_snd.add (h.comp isAlmostHom_fst))

variable (S) in
structure IsMeetSum (θ : ∀ i, A i → A' i) (K : ∀ i, Set (A i)) (L : ∀ i, Set (A' i)) (K₀ : ∀ i, Set (A i))
    (L₀ : ∀ i, Set (A' i)) : Prop where
  meet : ∀ (Ω : I → Type) (f : ∀ i, Ω i → A i), S.Within f K₀ ↔ S.Within f K ∧ S.Within (fun i x => θ i (f i x)) L
  sum : ∀ (Ω : I → Type) (g : ∀ i, Ω i → A' i), S.Within g L₀ ↔ ∃ f, S.Within f K ∧ S.Within (fun i x => g i x - θ i (f i x)) L

theorem IsMeetSum.isExtension {θ : ∀ i, A i → A' i} {K₀ L L₀} (h : S.IsMeetSum θ K L K₀ L₀) (hθ : S.IsAlmostHom θ)
    (approx : S.IsApprox L) :
    S.IsExtension (fun _ => .inl _ _) (fun _ => .snd _ _) K₀ (fun i => shearBy (θ i) '' K i ×ˢ L i) L₀ := by
  constructor <;> intro Ω f <;> simp only [hθ.shear.within_equiv_image, within_prod, h.meet, h.sum]
  · exact and_congr_right' ⟨fun w => by simpa using approx.neg w, fun w => by simpa using approx.neg w⟩
  · exact ⟨fun ⟨a, w⟩ => ⟨fun i x => (a i x, f i x), w, .rfl⟩, fun ⟨a, w, c⟩ => ⟨_, w.1, (c.sub .rfl).within w.2⟩⟩

open scoped Pointwise in
theorem IsApprox.isMeetSum {L : ∀ i, Set (A i)} (h : S.IsApprox K) (k : S.IsApprox L) :
    S.IsMeetSum (fun _ a => a) K L (fun i => almostInter (K i) (L i)) fun i => K i + L i :=
  ⟨fun _ _ => h.within_inter k, fun _ _ => within_sum⟩

theorem IsExtension.maps_left (h : S.IsExtension ι q K' K K'') : S.Maps (fun i => ι i) K' K := (h.preimage _ _).1 within_self

theorem IsExtension.maps_right (h : S.IsExtension ι q K' K K'') : S.Maps (fun i => q i) K K'' :=
  (h.image _ _).2 ⟨_, within_self, .rfl⟩

variable [∀ i, Finite (A' i)] [∀ i, Finite (A i)] [∀ i, Finite (A'' i)] {x' : ∀ i, (P i).Point (A' i)}
  {x : ∀ i, (P i).Point (A i)} {x'' : ∀ i, (P i).Point (A'' i)}

theorem IsExtension.exists_shear (ext : S.IsExtension ι q K' K K'') (split : ∀ i, IsSplitting (ι i) (q i) (e i))
    (h' : S.Represents x' K') (h : S.Represents x K) (h'' : S.Represents x'' K'') : ∃ t : ∀ i, A'' i → A' i,
    S.Short fun i => dist (x i) ((P i).relabel ((shearBy (t i)).trans (e i)) ((P i).sum (x'' i) (x' i))) := by
  obtain ⟨_, κ, h, s⟩ := h
  obtain ⟨_, κ', h', s'⟩ := h'
  obtain ⟨_, κ'', h'', s''⟩ := h''
  obtain ⟨g, d, w⟩ := h.exists_centre
  obtain ⟨g', d', w'⟩ := h'.exists_centre
  obtain ⟨k, b, hk, db, sum⟩ : ∃ k b : ∀ i, A'' i → A i, S.Within k K ∧ S.Determines κ'' b ∧ ∀ i y, q i (k i y + b i y) = y := by
    obtain ⟨g, d, w⟩ := h''.exists_centre
    obtain ⟨k, hk, c⟩ := (ext.image _ _).1 w
    have : S.Close g fun i y => y - q i (k i y) := c.symm.of_sub fun _ _ => by abel
    exact ⟨k, _, hk, (d.trans this.determines).map fun i y => e i (y, 0), fun i y => by simp [(split i).fst]⟩
  have (i : I) y : ∃ a, e i (y, a) = k i y + b i y := by
    obtain ⟨⟨z, a⟩, eq⟩ := (e i).surjective (k i y + b i y)
    obtain rfl : z = y := by rw [← sum i y, ← eq, (split i).fst]
    exact ⟨a, eq⟩
  choose t ht using this
  let f i := (shearBy (t i)).trans (e i)
  have hf i x : f i x = ι i x.2 + (k i x.1 + b i x.1) := by rw [← ht, ← (split i).add]; rfl
  have there : S.Determines (fun i x => (κ'' i x.1, κ' i x.2)) fun i x => κ i (f i x) :=
    (((Determines.refl.fst.trans (db.comp _)).prod (Determines.refl.snd.trans (d'.comp _))).map
      fun i x => x.1 + ι i x.2).trans <| h.determines <|
      (h.approx.add (((ext.preimage _ _).1 w').comp fun _ => Prod.snd) (hk.comp fun _ => Prod.fst)).of_eq fun i x => by
        simp only [hf, map_sub]; abel
  have first : S.Determines (fun i x => κ i (f i x)) fun i x => κ'' i x.1 :=
    ((h.determines_of_maps h'' (isAlmostHom q) ext.maps_right).comp fun i => f i).of_eq fun i x =>
      congrArg _ ((split i).fst _)
  let u i x := g i (f i x) - b i x.1
  have du : S.Determines (fun i x => κ i (f i x)) u := ((d.comp _).prod (first.trans (db.comp _))).map fun _ x => x.1 - x.2
  have wu : S.Within (fun i x => ι i x.2 - u i x) K :=
    (h.approx.sub (w.comp fun i => f i) (hk.comp fun _ => Prod.fst)).of_eq fun i x => by simp only [u, hf]; abel
  have second : S.Determines (fun i x => κ i (f i x)) fun i x => κ' i x.2 :=
    (du.map fun i a => (invFun (u i) a).2).trans <| h'.determines <| (ext.preimage _ _).2 <|
      (h.approx.sub wu (wu.comp fun i x => invFun (u i) (u i x))).of_eq fun i x => by
        rw [invFun_eq (f := u i) ⟨x, rfl⟩, map_sub]; abel
  have short := (first.prod second).short P there (fun i => (h.uniform i).comp_equiv _) (h''.prod h').uniform
  refine ⟨t, s.dist_trans ((short.add (s''.add s')).of_dist_le fun i => ?_)⟩
  grw [← (P i).dist_relabel (f i).symm, Points.relabel_symm_relabel, Points.noise_relabel_infoSubWhole, ← Points.noise_dist_infoSubWhole,
    (P i).noise_infoSubWhole_prodMap (h''.uniform i) (h'.uniform i), ← Points.dist_sum_le]
  exact dist_triangle_right ..

theorem IsExtension.short (ext : S.IsExtension ι q K' K K'') (split : ∀ i, IsSplitting (ι i) (q i) (e i))
    (h' : S.Represents x' K') (h : S.Represents x K) (h'' : S.Represents x'' K'') :
    S.Short fun i => dist ((P i).relabel (e i).symm (x i) ∔ (P i).sum ((P i).whole _) 0)
      ((P i).sum (x'' i) (x' i) ∔ (P i).sum ((P i).whole _) 0) := by
  obtain ⟨t, s⟩ := ext.exists_shear split h' h h''
  obtain ⟨_, κ, -, s''⟩ := h''
  have a := ((Arrow.of_eq_zero fun i => (P i).shearDist_info_zero (t i) (κ i)).near_left (S := S)
    (x' := fun i => x'' i ∔ (P i).whole _) (s''.dist_symm.of_dist_le fun i => by
      rw [← Points.noise_infoSubWhole_coneAdd_whole, Points.dist_coneAdd_whole])).coneAdd (h'.isCrudeSubgroup.from_zero t)
  refine .dist_trans (s.of_dist_le fun i => ?_) (a.short.of_dist_le (x := fun i =>
    (P i).relabel (shearBy (t i)) ((P i).sum (x'' i) (x' i) ∔ (P i).sum ((P i).whole _) 0)) fun i => ?_)
  · rw [Points.relabel_coneAdd, dist_eq_zero.1 ((P i).shearDist_whole_zero (t i)), ← Points.relabel_relabel,
      ← (P i).dist_relabel (e i).symm (x i), Points.relabel_symm_relabel]
    exact (dist_coneAdd_coneAdd_le ..).trans (by simp)
  · simp [Points.shearDist_eq, Points.sum_coneAdd_sum]

end Scale

end FontaineMazurTheory.Fine
