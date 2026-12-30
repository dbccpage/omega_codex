import Gln.Reciprocity.FontaineMazur.Local.Lattice.Digits

noncomputable section

open Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale Function
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Local.Lattice.Grading

section

variable {A B : Type} [AddCommGroup A] [Finite A] [AddCommGroup B] [Finite B] (f : A →+ B) (h : Nat.card A = Nat.card B)

include h

theorem card_ker_eq : Nat.card f.ker = Nat.card (B ⧸ f.range) := by
  have a := f.ker.card_mul_index
  rw [AddSubgroup.index_ker, h, ← f.range.index_mul_card] at a
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos a

theorem exists_equiv_near : ∃ (e : A ≃ B) (c : A → B ⧸ f.range), ∀ x, e x = f x + (c x).out := by
  obtain ⟨ι⟩ := Finite.card_eq.1 (card_ker_eq f h)
  let c (x : A) := ι ⟨x - invFun f (f x), by simp [invFun_eq (f := f) ⟨x, rfl⟩]⟩
  refine ⟨.ofBijective (fun x => f x + (c x).out) ((Nat.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, h⟩), c, fun _ => rfl⟩
  have z (x) : (f x : B ⧸ f.range) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩
  have k : c x = c y := by simpa [z] using congrArg (QuotientAddGroup.mk (s := f.range)) e
  have : f x = f y := by simpa [k] using e
  simpa [c, this] using k

end

variable {I : Type} {S : Scale I} {A B α β Ω : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)] {K : ∀ i, Set (A i)} {N : ∀ i, AddSubgroup (A i)}

theorem fewValues_of_small_card [∀ i, Finite (α i)] (h : S.Small fun i => log (Nat.card (α i))) (f : ∀ i, Ω i → α i) : S.HasSmallRange f :=
  fewValues_of_mem_finite (F := fun _ => .univ) (fun _ => Set.finite_univ) (by simpa using h) fun _ _ => trivial

theorem exists_equiv_close (f : ∀ i, A i →+ B i) (h : ∀ i, Nat.card (A i) = Nat.card (B i))
    (few : (S.HasSmallRange fun i (x : (f i).ker) => (x : A i)) ∨ S.HasSmallRange fun i (x : B i) => (x : B i ⧸ (f i).range)) :
    ∃ e : ∀ i, A i ≃ B i, S.Close (fun i => e i) fun i => f i := by
  choose e c eq using fun i => exists_equiv_near (f i) (h i)
  refine ⟨e, ⟨((fewValues_of_small_card ?_ c).map fun _ q => q.out).of_eq (by simp [eq])⟩⟩
  rcases few with few | few
  · exact few.small.mono fun i => by rw [logRange_of_injective Subtype.val_injective, card_ker_eq _ (h i)]
  · exact few.small.mono fun i => (logRange_of_surjective QuotientAddGroup.mk_surjective).ge

theorem determines_of_within {κ : ∀ i, A i → α i} (h : S.IsGauge κ K) {f g : ∀ i, Ω i → A i}
    (w : S.Within (fun i x => f i x - g i x) K) : S.Determines (fun i x => κ i (g i x)) fun i x => κ i (f i x) := by
  obtain ⟨c, d, k⟩ := h.exists_centre
  exact (d.comp g).trans (h.determines ((h.approx.add w (k.comp g)).of_eq (by simp)))

theorem small_inner (P : Points) {κ : ∀ i, A i → α i} {κ' : ∀ i, A i → β i}
    (h : S.Maps (fun _ x => x) (fun i => almostKer (κ i)) K) (uniform : ∀ i, IsUniform (κ i)) (h' : S.IsGauge κ' K) :
    S.Small fun i => -⟪P.noise (κ i), P.info (κ' i)⟫ := by
  choose W frame using fun i => (uniform i).exists_isFrame
  choose r r₁ r₂ using fun i => (frame i).exists_pair
  have inv i : Involutive fun x : A i × A i => (r i x.1 x.2, r i x.2 x.1) := fun x => by
    ext <;> apply (frame i).eq <;> simp [r₁, r₂]
  have hZ i : IsUniform fun x : A i × A i => κ' i x.1 := (h'.uniform i).comp_fst
  have hU i : IsUniform fun x : A i × A i => κ' i (r i x.1 x.2) := (hZ i).comp_equiv (inv i).toPerm
  have w : S.Within (fun i (x : A i × A i) => r i x.1 x.2 - x.1) K := h.within isAlmostHom_id (within_of_mem fun i x => ⟨_, _, r₁ .., rfl⟩)
  have short := (determines_of_within h' w).short (fun _ => P) (determines_of_within h' (by simpa using h'.approx.neg w)) hZ hU
  refine (short.small.const_mul (1 / 2)).mono fun i => ?_
  have := P.noise_neg_dist_sq_le_inner_infoSubWhole (hZ i) (hU i) ((uniform i).prodMap isUniform_id)
    (fun x y e => congrArg (κ' i) (by simp only [Prod.mk.injEq] at e; apply (frame i).eq <;> simp [r₁, r₂, e]))
    (logRange_comp (Z := fun x : A i × A i => κ' i x.1) (inv i).surjective).ge
  nth_rw 2 [P.info_comp_fst] at this
  rw [P.noise_infoSubWhole_prodMap (uniform i) isUniform_id, P.inner_sum, EuclideanCone.inner_zero_left, EuclideanCone.inner_comm] at this
  linarith

theorem short_infoMod (P : Points) {e : ∀ i, A i ≃ B i} {f : ∀ i, A i →+ B i} (c : S.Close (fun i => e i) fun i => f i)
    {L : ∀ i, AddSubgroup (B i)} (maps : ∀ i, ∀ x ∈ N i, f i x ∈ L i) (eq : ∀ i, logIndex (N i) = logIndex (L i)) :
    S.Short fun i => dist (P.relabel (e i) (P.infoMod (N i))) (P.infoMod (L i)) := by
  have hom := (isAlmostHom (S := S) fun i => QuotientAddGroup.mk' (L i)).comp ((isAlmostHom f).congr c.symm)
  have few : S.HasSmallRange fun i (x : almostKer (QuotientAddGroup.mk' (N i))) => QuotientAddGroup.mk' (L i) (e i x) :=
    ((isAlmostHom fun i => QuotientAddGroup.mk' (L i)).close (c.comp fun i (x : almostKer (QuotientAddGroup.mk' (N i))) => x.1)).fewValues_of_close <| fewValues_of_eq_zero fun i ⟨x, hx⟩ =>
      (QuotientAddGroup.eq_zero_iff _).2 (maps i _ (by rwa [almostKer_hom, QuotientAddGroup.ker_mk'] at hx))
  refine ((small_inner P (κ := fun i => QuotientAddGroup.mk' (N i)) (hom.within_ker.2 few) (fun _ => isUniform_mk _)
    (hom.isGauge fun i => (isUniform_mk _).comp_equiv (e i))).const_mul 2).mono fun i => ?_
  have k : (P.info fun x => QuotientAddGroup.mk' (L i) (e i x)) = P.relabel (e i).symm (P.infoMod (L i)) := (P.relabel_info (e i).symm _).symm
  have d := P.innerPairing.dis_sq_eq_norm_sq_add_sub_pair (P.relabel (e i) (P.infoMod (N i))) (P.infoMod (L i))
  rw [Points.innerPairing_dis_eq_dist, Points.innerPairing_pair, P.norm_relabel, P.norm_infoMod_sq, P.norm_infoMod_sq, eq] at d
  rw [k, P.noise_inner_infoSubWhole_left, P.mass_relabel, P.mass_infoMod, ← P.inner_relabel (e i), P.relabel_relabel_symm,
    show P.info (QuotientAddGroup.mk' (N i)) = P.infoMod (N i) from rfl]
  linarith

theorem exists_nat {κ : ∀ i, A i → B i} (hom : S.IsAlmostHom κ) (uniform : ∀ i, IsUniform (κ i))
    (h : ∀ (Ω : I → Type) (g : ∀ i, Ω i → A i), (S.HasSmallRange fun i x => κ i (g i x)) ↔ S.Within g K) :
    ∃ κ' : ∀ i, A i → ℕ, (∀ i x y, κ' i x = κ' i y ↔ κ i x = κ i y) ∧ S.IsGauge κ' K ∧
      S.Maps (fun _ x => x) (fun i => almostKer (κ' i)) K := by
  choose n inj using fun i => exists_injective_nat (B i)
  have le : S.Maps (fun _ x => x) (fun i => almostKer (κ i)) K := (h _ _).1 (hom.within_ker.1 within_self)
  obtain ⟨a, _, ⟨g, d, w⟩, t⟩ := (hom.isGauge uniform).congr le (hom.within_ker.2 ((h _ _).2 within_self))
  exact ⟨fun i x => n i (κ i x), fun i _ _ => (inj i).eq_iff, ⟨a, fun i => (uniform i).congr fun _ _ => (inj i).eq_iff.symm,
    ⟨g, .trans (determines_of_factors fun i _ _ e => inj i e) d, w⟩, t.map n⟩, by simpa only [almostKer, (inj _).eq_iff] using le⟩

variable (S K N) in
structure IsSection (j : ∀ i, A i ⧸ N i → A i) : Prop where
  mk_eq : ∀ i q, (j i q : A i ⧸ N i) = q
  hom : S.IsAlmostHom j
  within : S.Within j K
  close : ∀ {Ω : I → Type} {g : ∀ i, Ω i → A i}, S.Within g K → S.Close g fun i x => j i (g i x)

theorem exists_isSection (approx : S.IsApprox K) (h : IsComplement S K N) : ∃ j, IsSection S K N j := by
  obtain ⟨low, mem, eq, within, close⟩ := h
  have few {Ω : I → Type} {f : ∀ i, Ω i → A i} (w : S.Within f K) (k : ∀ i x, (f i x : A i ⧸ N i) = 0) : S.HasSmallRange f := by
    obtain ⟨g, c, hg⟩ := w
    refine c.fewValues_of_close ((close.comp fun i x => ⟨g i x, hg i x⟩).symm.fewValues_of_close ((c.symm.few.map low).of_eq fun i x => eq _ _ _ ?_))
    simpa using k i x
  obtain ⟨j, mk, w⟩ : ∃ j : ∀ i, A i ⧸ N i → A i, (∀ i q, (j i q : A i ⧸ N i) = q) ∧ S.Within j K :=
    ⟨fun i q => low i q.out, fun i q => (QuotientAddGroup.eq_iff_sub_mem.2 (mem i _)).symm.trans q.out_eq, within.comp _⟩
  exact ⟨j, mk, ⟨⟨few (approx.sub (w.comp _) (approx.add (w.comp _) (w.comp _))) (by simp [mk])⟩⟩, w,
    fun h => ⟨few (approx.sub h (w.comp _)) (by simp [mk])⟩⟩

theorem _root_.FontaineMazurTheory.Local.Lattice.IsComplement.size (h : IsComplement S K N) (approx : S.IsApprox K) :
    S.Small fun i => |logIndex (N i) - log (K i).ncard| := by
  obtain ⟨j, h⟩ := exists_isSection approx h
  have := fun i => (approx.nonempty i).to_subtype
  have b := ((h.close within_self).within (within_of_mem (K := fun i => Set.range (j i)) fun _ _ => ⟨_, rfl⟩)).logRange_le
  refine (h.within.logRange_le.max b).mono fun i => ?_
  have inj : Injective (j i) := LeftInverse.injective (h.mk_eq i)
  rw [logRange_of_injective inj, logRange_of_injective Subtype.val_injective, Set.ncard_range_of_injective inj, abs_eq_max_neg, neg_sub]
  rfl

theorem pull_complement {J : Type} {S' : Scale J} {p : J → I} (h : IsComplement S K N)
    (hp : ∀ {f}, S.Small f → S'.Small fun j => f (p j)) : IsComplement S' (fun j => K (p j)) fun j => N (p j) :=
  let ⟨low, a, b, c, d⟩ := h; ⟨fun j => low (p j), fun _ => a _, fun _ => b _, c.pull hp, d.pull hp⟩

end FontaineMazurTheory.Local.Lattice.Grading
