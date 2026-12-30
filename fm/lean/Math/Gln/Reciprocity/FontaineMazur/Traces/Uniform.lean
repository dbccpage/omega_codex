import Gln.ForMathlib.Probability.Balanced

noncomputable section

open Function Set Real

namespace FontaineMazurTheory.Traces

variable {Ω Ω' A B α β γ δ : Type} {Z : Ω → α} {W : Ω → β} {Z' : Ω → γ} {W' : Ω → δ}

def IsUniform (Z : Ω → α) : Prop := ∀ x y, Nat.card {z // Z z = Z x} = Nat.card {z // Z z = Z y}

def logRange (Z : Ω → α) : ℝ := log (Nat.card (range Z))

structure IsIndependent (Z : Ω → α) (W : Ω → β) : Prop where
  exists_pair : ∀ x y, ∃ z, Z z = Z x ∧ W z = W y
  pair : IsUniform fun x => (Z x, W x)

structure IsFrame (Z : Ω → α) (W : Ω → β) : Prop where
  exists_pair : ∀ x y, ∃ z, Z z = Z x ∧ W z = W y
  eq : ∀ x y, Z x = Z y → W x = W y → x = y

theorem IsUniform.congr (hZ : IsUniform Z) (h : ∀ x y, Z x = Z y ↔ W x = W y) : IsUniform W :=
  fun x y => by simpa only [h] using hZ x y

theorem isUniform_congr (h : ∀ x y, Z x = Z y ↔ W x = W y) : IsUniform Z ↔ IsUniform W :=
  ⟨(·.congr h), (·.congr fun x y => (h x y).symm)⟩

theorem IsUniform.comp_equiv (hZ : IsUniform Z) (e : Ω' ≃ Ω) : IsUniform fun x => Z (e x) := by
  have this (a) : Nat.card {z // Z (e z) = a} = Nat.card {z // Z z = a} :=
    Nat.card_congr (e.subtypeEquiv fun _ => .rfl)
  exact fun x y => (this _).trans ((hZ _ _).trans (this _).symm)

theorem isUniform_comp_equiv (e : Ω' ≃ Ω) : IsUniform (fun x => Z (e x)) ↔ IsUniform Z :=
  ⟨fun h => by simpa using h.comp_equiv e.symm, (·.comp_equiv e)⟩

theorem isUniform_of_injective (h : Injective Z) : IsUniform Z := fun x y => by simp [h.eq_iff]

theorem isUniform_id : IsUniform fun x : Ω => x := isUniform_of_injective injective_id

theorem isUniform_const (a : α) : IsUniform fun _ : Ω => a := fun _ _ => rfl

theorem IsUniform.prodMap {W : Ω' → β} (hZ : IsUniform Z) (hW : IsUniform W) :
    IsUniform fun x : Ω × Ω' => (Z x.1, W x.2) := by
  have this (a b) : Nat.card {z : Ω × Ω' // Z z.1 = a ∧ W z.2 = b} =
      Nat.card {z // Z z = a} * Nat.card {z // W z = b} :=
    (Nat.card_congr (Equiv.subtypeProdEquivProd (p := (Z · = a)) (q := (W · = b)))).trans
      (Nat.card_prod ..)
  intro x y
  simp only [Prod.mk.injEq, this, hZ x.1 y.1, hW x.2 y.2]

theorem IsUniform.comp_fst (hZ : IsUniform Z) : IsUniform fun x : Ω × Ω' => Z x.1 :=
  (hZ.prodMap (isUniform_const ())).congr (by simp)

theorem IsUniform.comp_snd (hZ : IsUniform Z) : IsUniform fun x : Ω' × Ω => Z x.2 :=
  ((isUniform_const ()).prodMap hZ).congr (by simp)

theorem isUniform_fst : IsUniform (Prod.fst : A × B → A) := isUniform_id.comp_fst

theorem isUniform_snd : IsUniform (Prod.snd : A × B → B) := isUniform_id.comp_snd

theorem isUniform_comp_fst [Finite Ω'] [Nonempty Ω'] :
    IsUniform (fun x : Ω × Ω' => Z x.1) ↔ IsUniform Z := by
  refine ⟨fun h x y => ?_, .comp_fst⟩
  have this (a) : Nat.card {z : Ω × Ω' // Z z.1 = a} = Nat.card {z // Z z = a} * Nat.card Ω' :=
    (Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := (Z · = a)))).trans (Nat.card_prod ..)
  have e := h (x, Classical.arbitrary _) (y, Classical.arbitrary _)
  simp only [this] at e
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos e

theorem IsUniform.piMap {ι : Type} [Finite ι] {Ω α : ι → Type} {Z : ∀ i, Ω i → α i}
    (h : ∀ i, IsUniform (Z i)) : IsUniform fun (x : ∀ i, Ω i) i => Z i (x i) := by
  have := Fintype.ofFinite ι
  have key (x : ∀ i, Ω i) : Nat.card {z : ∀ i, Ω i // ∀ i, Z i (z i) = Z i (x i)} =
      ∏ i, Nat.card {z // Z i z = Z i (x i)} :=
    (Nat.card_congr (Equiv.subtypePiEquivPi (p := fun i z => Z i z = Z i (x i)))).trans Nat.card_pi
  intro x y
  simp only [funext_iff, key]
  exact Finset.prod_congr rfl fun i _ => h i _ _

theorem isUniform_of_equiv (e : A × B ≃ Ω) (h : ∀ x y, Z (e x) = Z (e y) ↔ x.1 = y.1) :
    IsUniform Z := (isUniform_comp_equiv e).1 ((isUniform_congr h).2 isUniform_fst)

theorem _root_.Discrete.IsBalanced.isUniform (h : Discrete.IsBalanced Z) : IsUniform Z := by
  obtain ⟨γ, r, hr⟩ := h
  exact isUniform_fst.comp_equiv (.ofBijective _ hr)

theorem IsFrame.symm (h : IsFrame Z W) : IsFrame W Z :=
  ⟨fun x y => (h.exists_pair y x).imp fun _ => .symm, fun x y a b => h.eq x y b a⟩

theorem IsFrame.congr (h : IsFrame Z W) (hZ : ∀ x y, Z x = Z y ↔ Z' x = Z' y)
    (hW : ∀ x y, W x = W y ↔ W' x = W' y) : IsFrame Z' W' :=
  ⟨by simpa only [hZ, hW] using h.exists_pair, by simpa only [hZ, hW] using h.eq⟩

theorem isFrame_of_bijective (h : Bijective fun x => (Z x, W x)) : IsFrame Z W :=
  ⟨fun x y => by simpa using h.2 (Z x, W y), fun _ _ a b => h.1 (Prod.ext a b)⟩

theorem isFrame_of_equiv (e : Ω ≃ A × B) : IsFrame (fun x => (e x).1) fun x => (e x).2 :=
  isFrame_of_bijective e.bijective

theorem isFrame_fst_snd : IsFrame (Prod.fst : A × B → A) Prod.snd := isFrame_of_equiv (.refl _)

theorem IsFrame.comp_equiv (h : IsFrame Z W) (e : Ω' ≃ Ω) :
    IsFrame (fun x => Z (e x)) fun x => W (e x) :=
  ⟨fun x y => e.surjective.exists.1 (h.exists_pair (e x) (e y)),
    fun _ _ a b => e.injective (h.eq _ _ a b)⟩

theorem IsFrame.exists_equiv (h : IsFrame Z W) :
    ∃ e : range Z × range W ≃ Ω, (∀ x, Z (e x) = x.1) ∧ ∀ x, W (e x) = x.2 := by
  have bij : Bijective fun x => (rangeFactorization Z x, rangeFactorization W x) := by
    refine ⟨fun x y e => h.eq x y (congrArg (·.1.1) e) (congrArg (·.2.1) e), ?_⟩
    rintro ⟨⟨_, x, rfl⟩, _, y, rfl⟩
    exact (h.exists_pair x y).imp fun z e => Prod.ext (Subtype.ext e.1) (Subtype.ext e.2)
  exact ⟨(Equiv.ofBijective _ bij).symm,
    fun x => congrArg (·.1.1) ((Equiv.ofBijective _ bij).apply_symm_apply x),
    fun x => congrArg (·.2.1) ((Equiv.ofBijective _ bij).apply_symm_apply x)⟩

theorem IsFrame.left (h : IsFrame Z W) : IsUniform Z := by
  obtain ⟨e, he, -⟩ := h.exists_equiv
  exact isUniform_of_equiv e fun x y => by rw [he, he, Subtype.val_inj]

theorem IsFrame.right (h : IsFrame Z W) : IsUniform W := h.symm.left

theorem IsFrame.injective (h : IsFrame Z W) : Injective fun x => (Z x, W x) :=
  fun x y e => h.eq x y (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem IsFrame.isIndependent (h : IsFrame Z W) : IsIndependent Z W :=
  ⟨h.exists_pair, isUniform_of_injective h.injective⟩

theorem IsIndependent.symm (h : IsIndependent Z W) : IsIndependent W Z :=
  ⟨fun x y => (h.exists_pair y x).imp fun _ => .symm, h.pair.congr (by simp [and_comm])⟩

theorem IsIndependent.congr (h : IsIndependent Z W) (hZ : ∀ x y, Z x = Z y ↔ Z' x = Z' y)
    (hW : ∀ x y, W x = W y ↔ W' x = W' y) : IsIndependent Z' W' :=
  ⟨by simpa only [hZ, hW] using h.exists_pair, h.pair.congr (by simp [hZ, hW])⟩

theorem IsIndependent.comp_equiv (h : IsIndependent Z W) (e : Ω' ≃ Ω) :
    IsIndependent (fun x => Z (e x)) fun x => W (e x) :=
  ⟨fun x y => e.surjective.exists.1 (h.exists_pair (e x) (e y)), h.pair.comp_equiv e⟩

theorem IsIndependent.comp_fst (h : IsIndependent Z W) :
    IsIndependent (fun x : Ω × Ω' => Z x.1) fun x => W x.1 :=
  ⟨fun x y => let ⟨z, hz⟩ := h.exists_pair x.1 y.1; ⟨(z, x.2), hz⟩, h.pair.comp_fst⟩

theorem IsUniform.isIndependent {W : Ω' → β} (hZ : IsUniform Z) (hW : IsUniform W) :
    IsIndependent (fun x : Ω × Ω' => Z x.1) fun x => W x.2 :=
  ⟨fun x y => ⟨(x.1, y.2), rfl, rfl⟩, hZ.prodMap hW⟩

theorem logRange_nonneg (Z : Ω → α) : 0 ≤ logRange Z := log_natCast_nonneg _

theorem logRange_comp {f : Ω' → Ω} (h : Surjective f) : logRange (fun x => Z (f x)) = logRange Z :=
  congrArg (fun s : Set α => log (Nat.card s)) (h.range_comp Z)

theorem logRange_of_surjective (h : Surjective Z) : logRange Z = log (Nat.card α) := by
  rw [logRange, h.range_eq, Nat.card_univ]

theorem logRange_of_injective (h : Injective Z) : logRange Z = log (Nat.card Ω) := by
  rw [logRange, Nat.card_range_of_injective h]

variable [Finite Ω]

theorem isUniform_of_forall_exists
    (h : ∀ x y, ∃ f : Ω → Ω, Injective f ∧ ∀ z, Z z = Z x → Z (f z) = Z y) : IsUniform Z := by
  have le (x y) : Nat.card {z // Z z = Z x} ≤ Nat.card {z // Z z = Z y} :=
    let ⟨f, inj, hf⟩ := h x y
    Nat.card_le_card_of_injective _ (Subtype.map_injective hf inj)
  exact fun x y => (le x y).antisymm (le y x)

theorem isUniform_of_translate [AddGroup Ω] (h : ∀ x y, ∃ a, ∀ z, Z z = Z x → Z (z + a) = Z y) :
    IsUniform Z :=
  isUniform_of_forall_exists fun x y => let ⟨a, ha⟩ := h x y; ⟨_, add_left_injective a, ha⟩

theorem isUniform_addMonoidHom [AddGroup Ω] [AddGroup α] (f : Ω →+ α) : IsUniform f :=
  isUniform_of_translate fun x y => ⟨-x + y, fun z h => by simp [h]⟩

variable [Nonempty Ω]

theorem IsUniform.exists_equiv (h : IsUniform Z) :
    ∃ (n : ℕ) (e : range Z × Fin (n + 1) ≃ Ω), ∀ x, Z (e x) = x.1 := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  have : Nonempty {z // Z z = Z x₀} := ⟨⟨x₀, rfl⟩⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := {z // Z z = Z x₀})).ne'
  have f (a : range Z) : Fin (n + 1) ≃ {z // Z z = a} := by
    refine (Finite.equivFinOfCardEq ?_).symm
    obtain ⟨_, x, rfl⟩ := a
    exact (h x x₀).trans hn
  refine ⟨n, .ofBijective (fun x => f x.1 x.2) ⟨?_, fun z => ?_⟩, fun x => (f x.1 x.2).2⟩
  · rintro ⟨a, i⟩ ⟨b, j⟩ e
    obtain rfl : a = b := Subtype.ext ((f a i).2.symm.trans ((congrArg Z e).trans (f b j).2))
    exact congrArg _ ((f a).injective (Subtype.ext e))
  · exact ⟨(⟨Z z, z, rfl⟩, (f ⟨Z z, z, rfl⟩).symm ⟨z, rfl⟩), by simp⟩

theorem IsUniform.exists_isFrame (h : IsUniform Z) : ∃ W : Ω → ℕ, IsFrame Z W := by
  obtain ⟨n, e, he⟩ := h.exists_equiv
  refine ⟨fun x => (e.symm x).2, (isFrame_of_equiv e.symm).congr (fun x y => ?_) fun _ _ => Fin.ext_iff⟩
  rw [← Subtype.val_inj, ← he, ← he]
  simp

theorem IsUniform.card_range_dvd (h : IsUniform Z) : Nat.card (range Z) ∣ Nat.card Ω := by
  obtain ⟨n, e, -⟩ := h.exists_equiv
  exact ⟨_, (Nat.card_congr e.symm).trans (Nat.card_prod ..)⟩

theorem IsUniform.comp_iff (h : IsUniform Z) (g : α → β) :
    IsUniform (fun x => g (Z x)) ↔ IsUniform fun a : range Z => g a := by
  obtain ⟨n, e, he⟩ := h.exists_equiv
  rw [← isUniform_comp_equiv e]
  simp only [he]
  exact isUniform_comp_fst (Z := fun a : range Z => g a)

theorem IsUniform.comp {g : α → β} (hg : IsUniform g) (h : IsUniform Z) (onto : Surjective Z) :
    IsUniform fun x => g (Z x) :=
  (h.comp_iff g).2 (hg.comp_equiv (Equiv.subtypeUnivEquiv onto))

theorem IsIndependent.exists_equiv (h : IsIndependent Z W) :
    ∃ (n : ℕ) (e : (range Z × range W) × Fin (n + 1) ≃ Ω),
      (∀ x, Z (e x) = x.1.1) ∧ ∀ x, W (e x) = x.1.2 := by
  obtain ⟨n, e, he⟩ := h.pair.exists_equiv
  have eq : range Z ×ˢ range W = range fun x => (Z x, W x) := by
    refine Subset.antisymm ?_ (range_pair_subset Z W)
    rintro ⟨_, _⟩ ⟨⟨x, rfl⟩, y, rfl⟩
    simpa using h.exists_pair x y
  exact ⟨n, (((Equiv.Set.prod _ _).symm.trans (Set.equivOfEq eq)).prodCongr (.refl _)).trans e,
    fun x => congrArg Prod.fst (he _), fun x => congrArg Prod.snd (he _)⟩

theorem IsIndependent.left (h : IsIndependent Z W) : IsUniform Z := by
  obtain ⟨n, e, he, -⟩ := h.exists_equiv
  exact (isUniform_comp_equiv e).1
    (isUniform_fst.comp_fst.congr fun x y => by rw [he, he, Subtype.val_inj])

theorem IsIndependent.right (h : IsIndependent Z W) : IsUniform W := h.symm.left

omit [Finite Ω] in
theorem exists_eq_comp (h : W.FactorsThrough Z) : ∃ g : α → β, W = fun x => g (Z x) :=
  have : Nonempty β := .map W ‹_›
  (factorsThrough_iff W).1 h

theorem IsIndependent.mono_left (h : IsIndependent Z W) (hZ : IsUniform Z')
    (le : Z'.FactorsThrough Z) : IsIndependent Z' W := by
  refine ⟨fun x y => (h.exists_pair x y).imp fun _ e => ⟨le e.1, e.2⟩, ?_⟩
  obtain ⟨g, rfl⟩ := exists_eq_comp le
  obtain ⟨n, e, he, he'⟩ := h.exists_equiv
  refine (isUniform_comp_equiv e).1
    ((((h.left.comp_iff g).1 hZ).prodMap isUniform_id).comp_fst.congr fun x y => ?_)
  simp only [he, he', Prod.mk.injEq, Subtype.val_inj]

theorem IsIndependent.mono_right (h : IsIndependent Z W) (hW : IsUniform W')
    (le : W'.FactorsThrough W) : IsIndependent Z W' := (h.symm.mono_left hW le).symm

theorem IsUniform.exists_complement (hZ : IsUniform Z) (hW : IsUniform W) (le : W.FactorsThrough Z) :
    ∃ D : Ω → ℕ, IsIndependent W D ∧ ∀ x y, Z x = Z y ↔ W x = W y ∧ D x = D y := by
  obtain ⟨g, rfl⟩ := exists_eq_comp le
  obtain ⟨D, hD⟩ := ((hZ.comp_iff g).1 hW).exists_isFrame
  have same (x y) : Z x = Z y ↔
      g (Z x) = g (Z y) ∧ D (rangeFactorization Z x) = D (rangeFactorization Z y) :=
    ⟨fun e => by simp [rangeFactorization, e], fun e =>
      congrArg Subtype.val (hD.eq (rangeFactorization Z x) (rangeFactorization Z y) e.1 e.2)⟩
  refine ⟨fun x => D (rangeFactorization Z x), ⟨fun x y => ?_, hZ.congr (by simpa using same)⟩, same⟩
  exact rangeFactorization_surjective.exists.1
    (hD.exists_pair (rangeFactorization Z x) (rangeFactorization Z y))

theorem logRange_mono (le : W.FactorsThrough Z) : logRange W ≤ logRange Z := by
  obtain ⟨g, rfl⟩ := exists_eq_comp le
  refine log_le_log (mod_cast Nat.card_pos) (Nat.cast_le.2 ?_)
  rw [range_comp' g Z]
  exact Nat.card_image_le (finite_range Z)

theorem logRange_congr (h : ∀ x y, Z x = Z y ↔ W x = W y) : logRange Z = logRange W :=
  (logRange_mono fun x y => (h x y).2).antisymm (logRange_mono fun x y => (h x y).1)

theorem logRange_le_log_card (Z : Ω → α) : logRange Z ≤ log (Nat.card Ω) :=
  (logRange_mono (Z := id) fun _ _ => congrArg Z).trans (logRange_of_injective injective_id).le

theorem logRange_le_log_ncard {s : Set α} (hs : s.Finite) (h : ∀ x, Z x ∈ s) :
    logRange Z ≤ log s.ncard :=
  log_le_log (mod_cast Nat.card_pos) (Nat.cast_le.2 (ncard_le_ncard (range_subset_iff.2 h) hs))

theorem log_card_prod [Finite Ω'] [Nonempty Ω'] :
    log (Nat.card (Ω × Ω')) = log (Nat.card Ω) + log (Nat.card Ω') := by
  rw [Nat.card_prod, Nat.cast_mul, log_mul (mod_cast Nat.card_pos.ne') (mod_cast Nat.card_pos.ne')]

theorem IsIndependent.logRange_pair (h : IsIndependent Z W) :
    logRange (fun x => (Z x, W x)) = logRange Z + logRange W := by
  obtain ⟨n, e, he, he'⟩ := h.exists_equiv
  rw [← logRange_comp e.surjective, logRange_congr (W := Prod.fst),
    logRange_of_surjective Prod.fst_surjective, log_card_prod, logRange, logRange]
  intro x y
  simp only [he, he', Prod.ext_iff, Subtype.val_inj]

theorem IsFrame.logRange_add (h : IsFrame Z W) : logRange Z + logRange W = log (Nat.card Ω) := by
  rw [← h.isIndependent.logRange_pair, logRange_of_injective h.injective]

end FontaineMazurTheory.Traces
