import Gln.GaussianModel.Ramanujan.Field.ScalarExtension

noncomputable section

namespace FormsAsCovers.Tuples.Stab
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open RamanujanBound (copyAlong)

abbrev Hid := ℕ × Bool × ℕ

def code : (Hid ⊕ Option Site) × Site ≃ Site := Nonempty.some <| Cardinal.eq.1 <| by
  have : Cardinal.mk Site = Cardinal.continuum := Cardinal.mk_real
  simp [this, Cardinal.add_one_eq Cardinal.aleph0_le_continuum]

theorem forall_site {p : Site → Prop} :
    (∀ s, p s) ↔ (∀ h s, p (code (.inl h, s))) ∧ (∀ s, p (code (.inr none, s))) ∧ ∀ t s, p (code (.inr (some t), s)) := by
  rw [code.surjective.forall, Prod.forall, Sum.forall, Option.forall]

def zone (H : Set Hid) (S T : Set Site) : Set Site :=
  {x | (code.symm x).1.elim (· ∈ H) (·.elim ((code.symm x).2 ∈ S) fun _ => (code.symm x).2 ∈ T)}

def mv (g π : Laurent.Sym) : Laurent.Sym := code.permCongr (.prodCongrRight (Sum.elim 1 (·.elim g fun _ => π)))

def flipHidden (p : ℕ → Bool) : Equiv.Perm Hid := Involutive.toPerm (fun h => (h.1, p h.1 ^^ h.2.1, h.2.2)) fun _ => by simp

def flips (p : ℕ → Bool) : Laurent.Sym := code.permCongr (.prodCongr (.sumCongr (flipHidden p) (.refl _)) (.refl _))

variable {H H' : Set Hid} {S S' T T' : Set Site} {h : Hid} {s t : Site} {g g' π π' : Laurent.Sym} {p q : ℕ → Bool}

@[simp] theorem code_inl_mem_zone_iff : code (.inl h, s) ∈ zone H S T ↔ h ∈ H := by simp [zone]
@[simp] theorem const_mem : code (.inr none, s) ∈ zone H S T ↔ s ∈ S := by simp [zone]
@[simp] theorem label_mem : code (.inr (some t), s) ∈ zone H S T ↔ s ∈ T := by simp [zone]
@[simp] theorem mv_code_inl : mv g π (code (.inl h, s)) = code (.inl h, s) := by simp [mv]
@[simp] theorem mv_const : mv g π (code (.inr none, s)) = code (.inr none, g s) := by simp [mv]
@[simp] theorem mv_label : mv g π (code (.inr (some t), s)) = code (.inr (some t), π s) := by simp [mv]
theorem flipHidden_apply : flipHidden p h = (h.1, p h.1 ^^ h.2.1, h.2.2) := rfl
@[simp] theorem flips_code_inl : flips p (code (.inl h, s)) = code (.inl (flipHidden p h), s) := by simp [flips]
@[simp] theorem flips_inr {o} : flips p (code (.inr o, s)) = code (.inr o, s) := by simp [flips]

@[simp] theorem mv_one : mv 1 1 = 1 := Equiv.ext (forall_site.2 (by simp))
theorem mv_mul : mv g π * mv g' π' = mv (g * g') (π * π') := Equiv.ext (forall_site.2 (by simp))
@[simp] theorem flips_false : flips (fun _ => false) = 1 := Equiv.ext (forall_site.2 (by simp [flipHidden_apply]))
theorem flips_mul : flips p * flips q = flips fun u => p u ^^ q u := Equiv.ext (forall_site.2 (by simp [flipHidden_apply]))
theorem flips_mv : flips p * mv g π = mv g π * flips p := Equiv.ext (forall_site.2 (by simp))
theorem zone_compl : (zone H S T)ᶜ = zone Hᶜ Sᶜ Tᶜ := Set.ext (forall_site.2 (by simp))

theorem zone_mono (a : H ⊆ H') (b : S ⊆ S') (c : T ⊆ T') : zone H S T ⊆ zone H' S' T' :=
  forall_site.2 ⟨fun _ _ m => code_inl_mem_zone_iff.2 (a (code_inl_mem_zone_iff.1 m)), fun _ m => const_mem.2 (b (const_mem.1 m)), fun _ _ m => label_mem.2 (c (label_mem.1 m))⟩

variable {R : Type} [OpField R] {x y : R}

theorem widen (l : Lies (zone H S T) x) (a : H ⊆ H' := by simp) (b : S ⊆ S' := by simp) (c : T ⊆ T' := by simp) : Lies (zone H' S' T') x :=
  l.mono (zone_mono a b c)

theorem apart_zone (l : Lies (zone H S T) x) (k : Lies (zone H' S' T') y) (a : Disjoint H H' := by simp) (b : Disjoint S S' := by simp)
    (c : Disjoint T T' := by simp) : x ⫫ y :=
  ⟨_, l, zone_compl ▸ widen k a.subset_compl_left b.subset_compl_left c.subset_compl_left⟩

theorem lies_mv (l : Lies (zone H S T) x) (g π : Laurent.Sym) : Lies (zone H (g '' S) (π '' T)) (mv g π • x) :=
  (l.image _).mono (Set.image_subset_iff.2 (forall_site.2 (by simp)))

theorem lies_flips (l : Lies (zone H S T) x) (m : ∀ h ∈ H, flipHidden p h ∈ H') : Lies (zone H' S T) (flips p • x) :=
  (l.image _).mono (Set.image_subset_iff.2 (forall_site.2 ⟨fun h _ => by simpa using m h, by simp⟩))

theorem mv_congr (l : Lies (zone H S T) x) (a : ∀ s ∈ S, g s = g' s) (b : ∀ s ∈ T, π s = π' s) : mv g π • x = mv g' π' • x :=
  l.congr (forall_site.2 (by simp +contextual [a, b]))

theorem flips_eq (l : Lies (zone H S T) x) (f : ∀ h ∈ H, p h.1 = false := by simp) : flips p • x = x :=
  l.fixed (forall_site.2 ⟨fun h _ m => by simp [flipHidden_apply, f h (code_inl_mem_zone_iff.1 m)], by simp⟩)

theorem exists_swap {V : Set Site} (big : ¬V.Countable) (f : ∀ s ∉ V, g s = s) {I : Type} [Countable I] (x : I → R) :
    ∃ θ : Rˣ, Lies V θ.1 ∧ Lies V θ⁻¹.1 ∧ ∀ i, θ * x i = g • x i * θ := by
  obtain ⟨C, c, l⟩ := exists_lies (x, g • x); rw [lies_prod] at l
  obtain ⟨e, onto⟩ := exists_surjective_nat (Option I)
  obtain ⟨θ, u, o, q⟩ := OpField.swaps g (C \ V) (fun n => (e n).elim 0 x) (c.mono Set.sdiff_subset) fun s m => f s m.2
  obtain ⟨D, sub, d, o⟩ := o.exists_countable
  have : Infinite ↑(V \ C) := Set.infinite_coe_iff.2 fun h => big ((h.countable.union c).mono (Set.subset_sdiff_union ..))
  obtain ⟨n, inj⟩ := Set.countable_iff_exists_injOn.1 d
  let v := Infinite.natEmbedding ↑(V \ C)
  classical
  obtain ⟨k, eq⟩ := Site.exists_extend (c.union d) (f := fun s => if s ∈ C then s else v (n s)) fun s a t b h => by
    have := (v (n s)).2.2; have := (v (n t)).2.2
    dsimp only at h; split_ifs at h with p q q
    exacts [h, by simp_all, by simp_all, inj (a.resolve_left p) (b.resolve_left q) (v.injective (Subtype.ext h))]
  have fix : ∀ s ∈ C, k s = s := fun s m => by simp [eq s (.inl m), m]
  have lies : Lies V (k • θ) := (o.image k).mono <| by
    rintro _ ⟨s, m, rfl⟩; rw [eq s (.inr m)]; split; exacts [of_not_not fun n => sub m ⟨‹_›, n⟩, (v _).2.1]
  obtain ⟨w, hw⟩ : IsUnit (k • θ) := u.map (MulSemiringAction.toRingHom _ R k)
  refine ⟨w, hw ▸ lies, lies.of fun g h => Units.eq_inv_of_mul_eq_one_left ?_, fun i => ?_⟩
  · rw [← hw] at h; rw [← h, ← smul_mul', w.mul_inv, smul_one]
  · obtain ⟨m, h⟩ := onto (some i)
    simpa [h, hw, (l.1.apply i).fixed fix, show k • g • x i = g • x i from (l.2.apply i).fixed fix] using congrArg (k • ·) (q m)

theorem smul_copyAlong {e e' : Site ↪ Site} (h : ∀ s, g (e s) = e' (π s)) (x : R) : g • copyAlong e x = copyAlong e' (π • x) := by
  obtain ⟨S, c, l⟩ := exists_lies x
  obtain ⟨k, eq⟩ := Site.exists_extend c e.injective.injOn
  rw [RamanujanBound.copyAlong_eq l eq, RamanujanBound.copyAlong_eq (g := g * k * π⁻¹) (l.image π) (by rintro _ ⟨s, m, rfl⟩; simp [eq s m, h])]; simp [mul_smul]

def con : R →+* R := copyAlong ⟨fun s => code (.inr none, s), fun _ _ => by simp⟩

theorem mv_con : mv g π • con x = con (g • x) := smul_copyAlong (fun _ => mv_const) x

theorem lies_con (l : Lies S x) : Lies (zone ∅ S ∅) (con x) := by
  obtain ⟨T, sub, c, l⟩ := l.exists_countable
  obtain ⟨k, eq⟩ := Site.exists_extend c (f := fun s => code (.inr none, s)) fun _ _ _ _ => by simp
  rw [con, RamanujanBound.copyAlong_eq l eq]
  exact (l.image k).mono (by rintro _ ⟨s, m, rfl⟩; simpa [eq s m] using sub m)

variable (R) in
def lab {N : ℕ} (u : Fin (N + 1)) (s : Site) : R :=
  copyAlong ⟨fun t => code (.inr (some t), s), fun _ _ => by simp⟩ ((exists_matrix_units R (Fin (N + 1))).choose u u)

variable {N : ℕ} {u v : Fin (N + 1)} {F F' : Finset Site}

theorem mv_smul_labelIdempotent : mv g π • lab R u s = lab R u (π s) := (smul_copyAlong (π := 1) (by exact fun _ => mv_label) _).trans (congrArg _ (one_smul ..))
theorem lies_zone_labelIdempotent (u : Fin (N + 1)) (s) : Lies (zone ∅ ∅ {s}) (lab R u s) := (RamanujanBound.lies_copyAlong ..).mono (by rintro _ ⟨t, rfl⟩; exact label_mem.2 rfl)

theorem norm_labelIdempotent : ‖lab R u s‖ = (N + 1 : ℝ)⁻¹ := by
  obtain ⟨S, c, l⟩ := exists_lies ((exists_matrix_units R (Fin (N + 1))).choose u u)
  obtain ⟨k, eq⟩ := Site.exists_extend c (f := fun t => code (.inr (some t), s)) fun _ _ _ _ => by simp
  rw [lab, RamanujanBound.copyAlong_eq l eq, rank_smul, (exists_matrix_units R (Fin (N + 1))).choose_spec.2.2]; simp

variable (R N) in
theorem completeOrthogonalIdempotents_label (s) : CompleteOrthogonalIdempotents fun u : Fin (N + 1) => lab R u s := by
  have ⟨m, e, _⟩ := (exists_matrix_units R (Fin (N + 1))).choose_spec
  exact CompleteOrthogonalIdempotents.map _ (e := fun u => (exists_matrix_units R (Fin (N + 1))).choose u u)
    ⟨⟨fun _ => (m ..).trans (by simp), fun _ _ h => (m ..).trans (by simp [h])⟩, e⟩

theorem commute_labelIdempotent : Commute (lab R u s) (lab R v t) := by
  obtain rfl | h := eq_or_ne s t
  · obtain rfl | h := eq_or_ne u v
    exacts [.refl _, ((completeOrthogonalIdempotents_label R N s).ortho h).trans ((completeOrthogonalIdempotents_label R N s).ortho h.symm).symm]
  · exact (apart_zone (lies_zone_labelIdempotent u s) (lies_zone_labelIdempotent v t) (c := by simpa)).commute

variable (R) in
def miss (u : Fin (N + 1)) (F : Finset Site) : R :=
  F.noncommProd (1 - lab R u ·) fun _ _ _ _ _ => (Commute.one_left _).sub_left ((Commute.one_right _).sub_right commute_labelIdempotent)

@[simp] theorem miss_empty : miss R u ∅ = 1 := rfl
theorem miss_insert (h : s ∉ F) : miss R u (insert s F) = (1 - lab R u s) * miss R u F := Finset.noncommProd_insert_of_notMem _ _ _ _ h
@[simp] theorem miss_singleton : miss R u {s} = 1 - lab R u s := by simp [miss]
theorem miss_union (h : Disjoint F F') : miss R u (F ∪ F') = miss R u F * miss R u F' := Finset.noncommProd_union_of_disjoint h ..

theorem lies_miss (u : Fin (N + 1)) (F : Finset Site) : Lies (zone ∅ ∅ F) (miss R u F) :=
  (lying R _).toSubmonoid.noncommProd_mem _ _ _ fun s m => (lying R _).sub_mem (one_mem _) (widen (lies_zone_labelIdempotent u s) (c := by simpa))

theorem miss_idem : IsIdempotentElem (miss R u F) := by
  induction F using Finset.induction with
  | empty => exact .one
  | insert s F h k =>
    rw [miss_insert h]
    exact .mul_of_commute ((Commute.one_left _).sub_left (apart_zone (lies_zone_labelIdempotent u s) (lies_miss u F) (c := by simpa)).commute)
      ((completeOrthogonalIdempotents_label R N s).idem u).one_sub k

theorem mv_miss : mv g π • miss R u F = miss R u (F.image π) := by
  induction F using Finset.induction with
  | empty => simp
  | insert s F h k => rw [Finset.image_insert, miss_insert h, miss_insert (by simpa)]; simp [k, smul_sub, mv_smul_labelIdempotent]

theorem norm_miss : ‖1 - miss R u F‖ ≤ F.card / (N + 1) := by
  induction F using Finset.induction with
  | empty => simp
  | insert s F h k =>
    rw [miss_insert h, Finset.card_insert_of_notMem h, sub_mul, one_mul, ← sub_add, Nat.cast_succ, add_div, one_div]
    exact (norm_add_le ..).trans (add_le_add k ((rank_mul_le_left ..).trans norm_labelIdempotent.le))

end FormsAsCovers.Tuples.Stab
