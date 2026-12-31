import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Basic
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls

variable {K K' : Lin} {P Q ι κ μ : Type} {α : Type*} [Finite ι] [Finite κ] [Finite μ] {Λ : ℝ}

section
variable {R : K.Sub (ι ⊕ κ)} {E N J : K.Sub ι} {F N' : K.Sub κ} {A : P → K.Sub ι} {Z : K.Sub Unit}

theorem graphIso_refl (N : K.Sub ι) : GraphIso (N.comap .fst ⊓ relOfMat 1) ⊥ N ⊥ N := by
  constructor <;> ext <;> simp only [mem_map_fst, mem_map_snd, mem_comap_inl, mem_comap_inr] <;> aesop

theorem graphIso_trans {R' : K.Sub (κ ⊕ μ)} {G N''} (h : GraphIso R E N F N') (k : GraphIso R' F N' G N'') : GraphIso (R'.relComp R) E N G N'' := by
  constructor <;> ext x <;> simp only [mem_map_fst, mem_map_snd, mem_comap_inl, mem_comap_inr, rel_relComp]
  · exact ⟨fun ⟨_, y, r, _⟩ => h.mem_source.2 ⟨y, r⟩, fun m => let ⟨y, r⟩ := h.mem_source.1 m; (k.mem_source.1 (h.mem_target.2 ⟨_, r⟩)).imp fun _ s => ⟨y, r, s⟩⟩
  · simp only [← k.mem_kernel, and_comm, ← mem_relPreimage, ← relImage_relSymm, ← h.symm.relImage_kernel]; simp [and_comm]
  · exact ⟨fun ⟨_, y, _, r⟩ => k.mem_target.2 ⟨y, r⟩, fun m => let ⟨y, r⟩ := k.mem_target.1 m; (h.mem_target.1 (k.mem_source.2 ⟨_, r⟩)).imp fun _ s => ⟨y, s, r⟩⟩
  · simp only [← h.mem_slack, ← mem_relImage, k.relImage_kernel]

theorem relImage_source_inf (h : GraphIso R E N F N') (X) : R.relImage (N ⊓ X) = R.relImage X := by
  ext; simp only [mem_relImage, mem_inf, h.mem_source]; grind

namespace Weight
variable [Ranked K] (w : Weight P)

theorem share_relImage (h : GraphIso R E N F N') (i : J ≤ N) (a : ∀ z, E ≤ A z := by simp) : w.share (fun z => R.relImage (A z)) (R.relImage J) = w.share A J := by
  simp only [share, h.excess_relImage i (a _)]

theorem hull_relImage (h : GraphIso R E N F N') (A : P → K.Sub ι) (a : ∀ z, E ≤ A z := by simp) (l : 0 ≤ Λ := by positivity) :
    w.hull Λ N' (fun z => R.relImage (A z)) = w.hull Λ N A := by
  have e {J} (i : J ≤ N) : exc N' (R.relImage J) ≤ exc N J := by simpa [h.relImage_source] using exc_relImage_le₂ R R N J
  refine le_antisymm (w.le_hull_of_le fun J i => ?_) (w.le_hull_of_le fun J i => ?_)
  · grw [w.hull_le _ _ _ (R.relImage J), e i, w.share_relImage h i a]
  have f : R.relImage (R.relSymm.relImage J) = J ⊔ F := by rw [relImage_relSymm, h.relImage_relPreimage, inf_eq_left.2 i]
  grw [w.hull_le _ _ _ (R.relSymm.relImage J), ← w.share_relImage h h.symm.relImage_le a, ← h.excess_relImage le_rfl h.symm.le_relImage, f, h.relImage_source,
    share_sup_le, w.share_eq_zero (J := F) fun _ => h.le_relImage, add_zero, ← le_sup_left]

variable {w} in
protected theorem IsMinimiser.relImage (m : w.IsMinimiser Λ N A J) (h : GraphIso R ⊥ N F N') (l : 0 ≤ Λ := by positivity) :
    w.IsMinimiser Λ N' (fun z => R.relImage (A z)) (R.relImage J) :=
  ⟨h.relImage_le, by rw [w.hull_relImage h A, w.share_relImage h m.le, ← m.eq, ← h.excess_relImage le_rfl bot_le, h.relImage_source]⟩

end Weight

variable [Tensor K]

theorem relImage_inf_pow (h : GraphIso R ⊥ N ⊥ N') (i : Indep R Z) (X) : R.relImage (X ⊓ Z.pow ι) = R.relImage X ⊓ Z.pow κ := by
  have {x y} (r : R.Rel x y) : x ∈ Z.pow ι ↔ y ∈ Z.pow κ := by
    constructor <;> intro m
    · obtain ⟨y', s, t⟩ := mem_map_fst.1 ((map_inf_pow i .fst).ge ⟨mem_map_fst.2 ⟨_, r⟩, m⟩)
      obtain rfl : y = y' := sub_eq_zero.1 (h.mem_slack.2 (by simpa using r.sub s))
      exact mem_pow.2 fun k => mem_pow.1 t (.inr k)
    · obtain ⟨x', s, t⟩ := mem_map_snd.1 ((map_inf_pow i .snd).ge ⟨mem_map_snd.2 ⟨_, r⟩, m⟩)
      obtain rfl : x = x' := sub_eq_zero.1 (h.mem_kernel.2 (by simpa using r.sub s))
      exact mem_pow.2 fun k => mem_pow.1 t (.inl k)
  ext; simp only [mem_relImage, mem_inf]; grind

theorem graphIso_inf_pow (h : GraphIso R ⊥ N ⊥ N') (i : Indep R Z) : GraphIso (R ⊓ Z.pow _) ⊥ (N ⊓ Z.pow ι) ⊥ (N' ⊓ Z.pow κ) :=
  ⟨by rw [map_inf_pow i, h.source], by simp [comap_inf, h.kernel], by rw [map_inf_pow i, h.target], by simp [comap_inf, h.slack]⟩

theorem inf_pow_relImage (h : GraphIso R ⊥ N ⊥ N') (i : Indep R Z) (X) : (R ⊓ Z.pow _).relImage X = R.relImage X ⊓ Z.pow κ := by
  rw [← inf_right_idem (R.relImage X), ← relImage_inf_pow h i]
  ext; simp [Lin.Sub.Rel]; tauto

end

namespace Samp
variable [Tensor K] [Tensor K'] {X Y Z X' Y' : Samp K P} {N N' : K.Sub Unit} {A : P → K.Sub Unit} {R : K.Sub (Unit ⊕ Unit)}

theorem iso_sampled_relImage (h : GraphIso R ⊥ N ⊥ N') (A : P → K.Sub Unit) [HasLim A] : (sampledSystem₂ N A).Iso (sampledSystem₂ N' fun z => R.relImage (A z)) := ⟨N, N', A, R, ‹_›, h, rfl, rfl⟩

theorem iso_iff [HasLim A] : (sampledSystem₂ N A).Iso Y ↔ ∃ N' R, GraphIso R ⊥ N ⊥ N' ∧ sampledSystem₂ N' (fun z => R.relImage (A z)) = Y := by
  refine ⟨?_, fun ⟨_, _, h, e⟩ => e ▸ iso_sampled_relImage h A⟩
  rintro ⟨M, M', B, R, _, h, e, rfl⟩
  obtain ⟨g, rfl, a⟩ := sample_eq_iff.1 e
  have k : GraphIso (perm g R) ⊥ (perm g M) ⊥ (perm g M') := by simpa using h.hom (perm g).toHom
  refine ⟨_, _, k, .trans ?_ (sampled_perm g ..)⟩
  congr 1; funext z
  rw [← relImage_source_inf k, ← a, ← Hom.map_relImage, relImage_source_inf h]

namespace Iso

@[refl, simp] protected theorem refl (X : Samp K P) : X.Iso X :=
  X.ind fun N A _ => iso_iff.2 ⟨_, _, graphIso_refl N, sampled_congr fun z => by ext; simp +contextual⟩

@[symm] protected theorem symm (h : X.Iso Y) : Y.Iso X := by
  obtain ⟨N, N', A, R, _, h, rfl, rfl⟩ := h
  exact iso_iff.2 ⟨_, _, h.symm, sampled_congr fun z => by simp [h.relPreimage_relImage, inf_comm]⟩

@[trans] protected theorem trans (h : X.Iso Y) (k : Y.Iso Z) : X.Iso Z := by
  obtain ⟨N, N', A, R, _, h, rfl, rfl⟩ := h
  obtain ⟨M, R', h', rfl⟩ := iso_iff.1 k
  exact iso_iff.2 ⟨_, _, graphIso_trans h h', by simp⟩

theorem mul_right (h : X.Iso Y) (Z : Samp K P) : (X * Z).Iso (Y * Z) := by
  obtain ⟨N, N', A, R, _, h, rfl, rfl⟩ := h
  obtain ⟨S, s, r, a⟩ : ∃ S : Set Site, S.Countable ∧ On S R ∧ ∀ z, On S (A z) :=
    let ⟨S, s, a⟩ := HasLim.exists_on A; let ⟨U, u, r⟩ := exists_on R; ⟨_, s.union u, On.inr r, (On.inl <| a ·)⟩
  obtain ⟨M, B, T, t, d, m, b, -, rfl⟩ := Z.exists_off s
  have := HasLim.of_on t b
  rw [← sampled_inf_kernel N, sampled_mul_of_disjoint d (h.source ▸ Class.map _ r) (fun z => Class.inf _ (h.source ▸ Class.map _ r) (a z)) m b,
    sampled_mul_of_disjoint d (h.target ▸ Class.map _ r) (fun z => Class.relImage _ r (a z)) m b]
  refine iso_iff.2 ⟨N' ⊓ M, R ⊓ M.pow _, by simpa only [pow_unit] using graphIso_inf_pow h (On.indep r m d), sampled_congr fun z => ?_⟩
  have e := relImage_inf_pow h (On.indep r (b z) d) ⊤
  rw [pow_unit, top_inf_eq, relImage_top, h.target] at e
  rw [inf_pow_relImage h (On.indep r m d), h.relImage_sup inf_le_left, e, relImage_source_inf h, pow_unit, inf_comm N' (B z), ← sup_inf_assoc_of_le _ h.relImage_le]
  order

@[gcongr] protected theorem mul (h : X.Iso Y) (h' : X'.Iso Y') : (X * X').Iso (Y * Y') :=
  (h.mul_right X').trans (by simpa only [mul_comm Y] using h'.mul_right Y)

@[gcongr] protected theorem prod {s : Finset α} {X Y : α → Samp K P} (h : ∀ a ∈ s, (X a).Iso (Y a)) : (∏ a ∈ s, X a).Iso (∏ a ∈ s, Y a) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s _ e => rw [Finset.forall_mem_cons] at h; simpa only [Finset.prod_cons] using h.1.mul (e h.2)

@[gcongr] protected theorem pow (h : X.Iso Y) (m : ℕ) : (X ^ m).Iso (Y ^ m) := by simpa using Iso.prod (s := .range m) fun _ _ => h

variable (h : X.Iso Y) (w : Weight P)
include h

theorem size_eq : X.size = Y.size := by obtain ⟨N, N', A, R, _, h, rfl, rfl⟩ := h; simpa using h.rk_sub

theorem rank_eq : X.rank = Y.rank := by obtain ⟨N, N', A, R, _, h, rfl, rfl⟩ := h; ext; simp [← h.excess_relImage le_rfl bot_le, h.relImage_source]

theorem hull_eq (l : 0 ≤ Λ := by positivity) : X.hull w Λ = Y.hull w Λ := by
  obtain ⟨N, N', A, R, _, h, rfl, rfl⟩ := h; simp [l, w.hull_relImage h A (by simp) l]

theorem deficit_eq (l : 0 ≤ Λ := by positivity) : X.deficit w Λ = Y.deficit w Λ := by rw [deficit, h.rank_eq, h.hull_eq w, deficit]

protected theorem map (σ : SitedFieldEmbedding K K') : (X.map σ.toPoint).Iso (Y.map σ.toPoint) := by
  obtain ⟨N, N', A, R, _, h, rfl, rfl⟩ := h
  simpa using iso_sampled_relImage (show GraphIso (σ R) ⊥ (σ N) ⊥ (σ N') by simpa using h.hom σ.toHom) fun z => σ (A z)

protected theorem comp (e : Q → P) : (X.comp e).Iso (Y.comp e) := by
  obtain ⟨N, N', A, R, _, h, rfl, rfl⟩ := h; have := HasLim.comp A e; simpa only [comp_sampled] using iso_sampled_relImage h fun z => A (e z)

end Iso
end Samp
end RankTwoForms
