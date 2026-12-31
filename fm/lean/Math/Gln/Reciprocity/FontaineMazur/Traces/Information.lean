import Gln.Reciprocity.FontaineMazur.Traces.Points
import Gln.Reciprocity.FontaineMazur.Traces.Uniform

noncomputable section

open Function Real CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Traces

theorem entropy_congr {Ω Ω' α β : Type} [Fintype Ω] [Fintype Ω'] (e : Ω' ≃ Ω) {c : Ω → α}
    {c' : Ω' → β} (h : ∀ x y, c' x = c' y ↔ c (e x) = c (e y)) :
    Finset.univ.entropy c' = Finset.univ.entropy c := by
  refine Fintype.expect_equiv e _ _ fun x => ?_
  rw [Finset.surprisal_eq_log_sub (Finset.mem_univ _), Finset.surprisal_eq_log_sub (Finset.mem_univ _),
    Finset.card_univ, Finset.card_univ, Fintype.card_congr e]
  congr 3
  exact Finset.card_equiv e fun y => by simp [Finset.fibre, h]

theorem entropy_nonneg {Ω α : Type} (s : Finset Ω) (c : Ω → α) : 0 ≤ s.entropy c :=
  Finset.expect_nonneg fun _ _ => Finset.surprisal_nonneg _

namespace Points

variable (P : Points) {Ω Ω' A B α β γ δ : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
  [Finite A] [Nonempty A] [Finite B] [Nonempty B] {Z : Ω → α} {W : Ω → β} {U : Ω → γ}

open Classical in
irreducible_def info (Z : Ω → α) : P.Point Ω :=
  if h : IsUniform Z then P.relabel h.exists_equiv.choose_spec.choose (P.sum (P.whole _) 0) else 0

def noise (Z : Ω → α) : P.Point Ω := P.info Z ∔ P.neg Ω

theorem info_of_not_isUniform (h : ¬IsUniform Z) : P.info Z = 0 := by rw [info_def, dif_neg h]

private theorem dist_le_entropy [Fintype Ω] {A' B' : Type} [Finite A'] [Nonempty A'] [Finite B']
    [Nonempty B'] (e : A × B ≃ Ω) (e' : A' × B' ≃ Ω) (hZ : ∀ x y, Z (e x) = Z (e y) ↔ x.1 = y.1)
    (hW : ∀ x y, W (e' x) = W (e' y) ↔ x.1 = y.1) (c : Ω → γ)
    (h : ∀ x y, c x = c y → (Z x = Z y ↔ W x = W y)) :
    dist (P.relabel e (P.sum (P.whole A) 0)) (P.relabel e' (P.sum (P.whole A') 0)) ≤
      2 * √(Finset.univ.entropy c) := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have := Fintype.ofFinite A'
  have := Fintype.ofFinite B'
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Set.range c)
  have same (x y) : f (Set.rangeFactorization c (e x)) = f (Set.rangeFactorization c (e y)) ↔
      c (e x) = c (e y) := hf.eq_iff.trans Subtype.ext_iff
  rw [← entropy_congr e same, ← P.dist_relabel e'.symm, relabel_symm_relabel, relabel_relabel]
  refine P.carries _ _ fun x y eq => ?_
  rw [← hZ, ← hW]
  simpa using h _ _ ((same x y).1 eq)

theorem info_eq (e : A × B ≃ Ω) (h : ∀ x y, Z (e x) = Z (e y) ↔ x.1 = y.1) :
    P.info Z = P.relabel e (P.sum (P.whole A) 0) := by
  have := Fintype.ofFinite Ω
  have hZ := isUniform_of_equiv e h
  have he := hZ.exists_equiv.choose_spec.choose_spec
  rw [info_def, dif_pos hZ, ← dist_le_zero]
  refine (dist_le_entropy P (Z := Z) _ e (fun x y => by rw [he, he, Subtype.val_inj]) h (fun _ => ())
    fun _ _ _ => .rfl).trans ?_
  simp [Finset.entropy]

theorem exists_info_eq (h : IsUniform Z) : ∃ (n : ℕ) (e : Set.range Z × Fin (n + 1) ≃ Ω),
    (∀ x, Z (e x) = x.1) ∧ (∀ x y, Z (e x) = Z (e y) ↔ x.1 = y.1) ∧
      P.info Z = P.relabel e (P.sum (P.whole _) 0) := by
  obtain ⟨n, e, he⟩ := h.exists_equiv
  have this (x y) : Z (e x) = Z (e y) ↔ x.1 = y.1 := by rw [he, he, Subtype.val_inj]
  exact ⟨n, e, he, this, P.info_eq e this⟩

theorem info_congr (h : ∀ x y, Z x = Z y ↔ W x = W y) : P.info Z = P.info W := by
  by_cases hZ : IsUniform Z
  · obtain ⟨n, e, -, he, eq⟩ := P.exists_info_eq hZ
    rw [eq, P.info_eq e fun x y => (h ..).symm.trans (he x y)]
  · rw [P.info_of_not_isUniform hZ, P.info_of_not_isUniform (mt (isUniform_congr h).2 hZ)]

theorem relabel_info (e : Ω ≃ Ω') (Z : Ω → α) :
    P.relabel e (P.info Z) = P.info fun x => Z (e.symm x) := by
  by_cases hZ : IsUniform Z
  · obtain ⟨n, f, -, hf, eq⟩ := P.exists_info_eq hZ
    rw [eq, relabel_relabel, P.info_eq (f.trans e) fun x y => by simpa using hf x y]
  · rw [P.info_of_not_isUniform hZ, P.info_of_not_isUniform (mt (isUniform_comp_equiv _).1 hZ),
      relabel_zero]

theorem relabel_info_eq (e : Ω ≃ Ω') {W : Ω' → β} (h : ∀ x y, Z x = Z y ↔ W (e x) = W (e y)) :
    P.relabel e (P.info Z) = P.info W := by
  rw [P.info_congr h, relabel_info]
  simp

theorem info_fst : P.info (Prod.fst : A × B → A) = P.sum (P.whole A) 0 := by
  simpa using P.info_eq (Z := Prod.fst) (.refl (A × B)) fun _ _ => .rfl

theorem info_snd : P.info (Prod.snd : A × B → B) = P.sum 0 (P.whole B) := by
  rw [P.info_eq (Z := Prod.snd) (.prodComm B A) fun _ _ => .rfl, relabel_prodComm]

theorem info_prodMap {W : Ω' → β} (hZ : IsUniform Z) (hW : IsUniform W) :
    (P.info fun x : Ω × Ω' => (Z x.1, W x.2)) = P.sum (P.info Z) (P.info W) := by
  obtain ⟨n, e, -, he, eq⟩ := P.exists_info_eq hZ
  obtain ⟨n', e', -, he', eq'⟩ := P.exists_info_eq hW
  rw [eq, eq', ← relabel_prodCongr, ← relabel_prodProdProdComm, sum_zero, sum_whole, relabel_relabel]
  exact P.info_eq _ fun x y => by simp [he, he', Prod.ext_iff]

theorem norm_info_sq (h : IsUniform Z) : ‖P.info Z‖ ^ 2 = logRange Z := by
  obtain ⟨n, e, -, -, eq⟩ := P.exists_info_eq h
  rw [eq, norm_relabel, norm_sum_zero, norm_whole_sq, logRange]

theorem norm_info (h : IsUniform Z) : ‖P.info Z‖ = √(logRange Z) := by
  rw [← P.norm_info_sq h, sqrt_sq (EuclideanCone.norm_nonneg _)]

theorem mass_info (h : IsUniform Z) : P.mass (P.info Z) = logRange Z := by
  obtain ⟨n, e, -, -, eq⟩ := P.exists_info_eq h
  rw [eq, mass_relabel, mass_sum, mass_whole, mass_zero, add_zero, logRange]

theorem mass_info_eq_norm_sq (Z : Ω → α) : P.mass (P.info Z) = ‖P.info Z‖ ^ 2 := by
  by_cases h : IsUniform Z
  · rw [P.mass_info h, P.norm_info_sq h]
  · simp [P.info_of_not_isUniform h]

theorem norm_info_sq_le (Z : Ω → α) : ‖P.info Z‖ ^ 2 ≤ logRange Z := by
  by_cases h : IsUniform Z
  · rw [P.norm_info_sq h]
  · simp [P.info_of_not_isUniform h, logRange_nonneg]

@[simp] theorem info_const (a : α) : (P.info fun _ : Ω => a) = 0 := by
  simpa [logRange] using P.norm_info_sq (isUniform_const (Ω := Ω) a)

theorem info_of_forall_eq (h : ∀ x y, Z x = Z y) : P.info Z = 0 :=
  (P.info_congr fun x y => by simp [h x y]).trans (P.info_const ())

theorem info_of_injective (h : Injective Z) : P.info Z = P.whole Ω := by
  refine eq_of_norm_sq_add_norm_sq_le_two_mul_inner ?_
  rw [inner_whole, mass_info_eq_norm_sq, P.norm_info_sq (isUniform_of_injective h), norm_whole_sq,
    logRange_of_injective h, two_mul]

@[simp] theorem info_id : (P.info fun x : Ω => x) = P.whole Ω := P.info_of_injective injective_id

theorem info_comp_fst (Z : Ω → α) : (P.info fun x : Ω × Ω' => Z x.1) = P.sum (P.info Z) 0 := by
  by_cases h : IsUniform Z
  · rw [← P.info_const (), ← P.info_prodMap h (isUniform_const ())]
    exact P.info_congr (by simp)
  · rw [P.info_of_not_isUniform h, P.info_of_not_isUniform (mt isUniform_comp_fst.1 h), sum_zero]

theorem info_comp_snd (Z : Ω → α) : (P.info fun x : Ω' × Ω => Z x.2) = P.sum 0 (P.info Z) := by
  rw [← relabel_prodComm, ← info_comp_fst, relabel_info]
  rfl

theorem inner_info_comp (hZ : IsUniform Z) (f : α → β) (g : α → γ) :
    ⟪P.info fun x => f (Z x), P.info fun x => g (Z x)⟫ =
      ⟪P.info fun a : Set.range Z => f a, P.info fun a : Set.range Z => g a⟫ := by
  obtain ⟨n, e, he⟩ := hZ.exists_equiv
  rw [← P.inner_relabel e.symm]
  simp only [relabel_info, Equiv.symm_symm, he]
  rw [P.info_comp_fst fun a : Set.range Z => f a, P.info_comp_fst fun a : Set.range Z => g a]
  simp

theorem inner_info_eq_norm_sq (hZ : IsUniform Z) (le : W.FactorsThrough Z) :
    ⟪P.info W, P.info Z⟫ = ‖P.info W‖ ^ 2 := by
  obtain ⟨g, rfl⟩ := exists_eq_comp le
  rw [← EuclideanCone.inner_self, P.inner_info_comp hZ g g, P.inner_info_comp hZ g fun a => a,
    P.info_of_injective Subtype.val_injective, inner_whole, mass_info_eq_norm_sq,
    EuclideanCone.inner_self]

theorem inner_info_of_factorsThrough (hW : IsUniform W) (hZ : IsUniform Z)
    (le : W.FactorsThrough Z) : ⟪P.info W, P.info Z⟫ = logRange W := by
  rw [P.inner_info_eq_norm_sq hZ le, P.norm_info_sq hW]

theorem dist_info_sq_of_factorsThrough (hW : IsUniform W) (hZ : IsUniform Z)
    (le : W.FactorsThrough Z) : dist (P.info W) (P.info Z) ^ 2 = logRange Z - logRange W := by
  rw [dist_sq_eq, P.inner_info_of_factorsThrough hW hZ le, P.norm_info_sq hW, P.norm_info_sq hZ]
  ring

theorem inner_info_eq_zero (h : IsIndependent Z W) : ⟪P.info Z, P.info W⟫ = 0 := by
  obtain ⟨n, e, he, he'⟩ := h.exists_equiv
  rw [← P.inner_relabel e.symm]
  simp only [relabel_info, Equiv.symm_symm, he, he']
  rw [P.info_comp_fst fun a : Set.range Z × Set.range W => a.1.1,
    P.info_comp_fst fun a : Set.range Z × Set.range W => a.2.1, P.info_comp_fst Subtype.val,
    P.info_comp_snd Subtype.val]
  simp

theorem info_pair (h : IsIndependent Z W) : (P.info fun x => (Z x, W x)) = P.info Z ∔ P.info W := by
  refine eq_coneAdd_of_norm_sq_add_le_inner ?_
  rw [EuclideanCone.inner_comm _ (P.info Z), P.inner_info_eq_zero h,
    EuclideanCone.inner_comm _ (P.info W),
    P.inner_info_of_factorsThrough h.left h.pair fun _ _ => congrArg Prod.fst,
    P.inner_info_of_factorsThrough h.right h.pair fun _ _ => congrArg Prod.snd,
    P.norm_info_sq h.pair, P.norm_info_sq h.left, P.norm_info_sq h.right, h.logRange_pair]
  linarith

theorem info_eq_coneAdd (h : IsIndependent Z W) (same : ∀ x y, U x = U y ↔ Z x = Z y ∧ W x = W y) :
    P.info U = P.info Z ∔ P.info W := (P.info_congr (by simpa using same)).trans (P.info_pair h)

theorem info_coneAdd_info_of_isFrame (h : IsFrame Z W) : P.info Z ∔ P.info W = P.whole Ω := by
  rw [← P.info_pair h.isIndependent, P.info_of_injective h.injective]

theorem info_coneAdd_info (hW : IsUniform W) (hU : IsUniform U) (pair : IsUniform fun x => (Z x, W x))
    (le : U.FactorsThrough Z) (le' : U.FactorsThrough W)
    (commute : ∀ x y, U x = U y → ∃ z, Z z = Z x ∧ W z = W y) :
    P.info Z ∔ P.info W = (P.info fun x => (Z x, W x)) ∔ P.info U ∧
      ⟪P.info Z, P.info W⟫ = logRange U := by
  obtain ⟨D, hD, same⟩ := hW.exists_complement hU le'
  have same' (x y) : (Z x, W x) = (Z y, W y) ↔ Z x = Z y ∧ D x = D y := by
    rw [Prod.mk.injEq, same]
    exact and_congr_right fun e => and_iff_right (le e)
  have indep : IsIndependent Z D := by
    refine ⟨fun x y => ?_, pair.congr fun x y => by rw [same', Prod.mk.injEq]⟩
    obtain ⟨y', a, b⟩ := hD.exists_pair x y
    obtain ⟨z, c, d⟩ := commute x y' a.symm
    exact ⟨z, c, ((same ..).1 d).2.trans b⟩
  have additive : ⟪P.info U, P.info Z ∔ P.info D⟫ = ⟪P.info U, P.info Z⟫ + ⟪P.info U, P.info D⟫ := by
    rw [← P.info_pair indep, P.inner_info_eq_norm_sq indep.pair fun _ _ e => le (congrArg Prod.fst e),
      P.inner_info_eq_norm_sq indep.left le, P.inner_info_eq_zero hD, add_zero]
  rw [P.info_eq_coneAdd indep same', P.info_eq_coneAdd hD same, coneAdd_comm (P.info U),
    inner_coneAdd_rotate additive, P.inner_info_eq_zero indep, zero_add, EuclideanCone.inner_comm]
  exact ⟨(coneAdd_assoc_of_additive additive.le).symm, P.inner_info_of_factorsThrough hU indep.left le⟩

theorem inner_info_nonneg (Z : Ω → α) (W : Ω → β) : 0 ≤ ⟪P.info Z, P.info W⟫ := by
  by_cases hW : IsUniform W
  swap
  · simp [P.info_of_not_isUniform hW]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := Set.range W)).ne'
  have f : Set.range W ≃ ZMod (n + 1) := Finite.equivFinOfCardEq hn
  obtain ⟨w, onto, same⟩ : ∃ w : Ω → ZMod (n + 1), Surjective w ∧ ∀ x y, W x = W y ↔ w x = w y :=
    ⟨f ∘ Set.rangeFactorization W, f.surjective.comp Set.rangeFactorization_surjective,
      fun x y => by simp [Set.rangeFactorization]⟩
  have hw := hW.congr same
  have same' (x y : Ω × ZMod (n + 1)) :
      (w x.1, x.2) = (w y.1, y.2) ↔ x.2 + w x.1 = y.2 + w y.1 ∧ x.2 = y.2 := by
    rw [Prod.mk.injEq]
    exact and_congr_left fun e => by rw [e, add_right_inj]
  have indep : IsIndependent (fun x : Ω × ZMod (n + 1) => x.2 + w x.1) Prod.snd := by
    refine ⟨fun x y => ?_, (hw.prodMap isUniform_id).congr fun x y => by rw [same', Prod.mk.injEq]⟩
    obtain ⟨z, hz⟩ := onto (x.2 + w x.1 - y.2)
    exact ⟨(z, y.2), by simp [hz], rfl⟩
  have zero : ⟪P.sum (P.info Z) 0, P.info fun x : Ω × ZMod (n + 1) => x.2 + w x.1⟫ = 0 := by
    let σ : Equiv.Perm (Ω × ZMod (n + 1)) := .prodShear (.refl _) fun x => .addRight (w x)
    rw [← P.inner_relabel σ, ← info_comp_fst, 
      P.relabel_info_eq σ (Z := fun x => Z x.1) (W := fun x => Z x.1) fun _ _ => .rfl,
      P.relabel_info_eq σ (Z := fun x => x.2 + w x.1) (W := Prod.snd) fun _ _ => .rfl, info_comp_fst,
      info_snd]
    simp
  have := inner_add_inner_le (P.sum (P.info Z) 0) (P.info fun x : Ω × ZMod (n + 1) => x.2 + w x.1)
    (P.info Prod.snd)
  rw [← P.info_eq_coneAdd indep same', zero, info_snd, P.info_prodMap hw isUniform_id,
    ← P.info_congr same] at this
  simpa using this

theorem inner_info_mono (Z : Ω → α) (hW : IsUniform W) (le : U.FactorsThrough W) :
    ⟪P.info Z, P.info U⟫ ≤ ⟪P.info Z, P.info W⟫ := by
  by_cases hU : IsUniform U
  · obtain ⟨D, hD, same⟩ := hW.exists_complement hU le
    rw [P.info_eq_coneAdd hD same]
    linarith [inner_add_inner_le (P.info Z) (P.info U) (P.info D), P.inner_info_nonneg Z D]
  · simpa [P.info_of_not_isUniform hU] using P.inner_info_nonneg Z W

theorem inner_info_le (Z : Ω → α) (W : Ω → β) : ⟪P.info Z, P.info W⟫ ≤ logRange Z := by
  refine (P.inner_info_mono Z isUniform_id (U := W) fun _ _ => congrArg W).trans ?_
  rw [info_id, inner_whole, mass_info_eq_norm_sq]
  exact P.norm_info_sq_le Z

theorem inner_info_add_inner_info_le (Z : Ω → α) (h : IsIndependent W U) :
    ⟪P.info Z, P.info W⟫ + ⟪P.info Z, P.info U⟫ ≤ logRange Z :=
  (inner_add_inner_le ..).trans (P.info_pair h ▸ P.inner_info_le Z _)

theorem dist_info_sq_le_entropy [Fintype Ω] (hZ : IsUniform Z) (hW : IsUniform W) (c : Ω → γ)
    (h : ∀ x y, c x = c y → (Z x = Z y ↔ W x = W y)) :
    dist (P.info Z) (P.info W) ^ 2 ≤ 4 * Finset.univ.entropy c := by
  obtain ⟨n, e, -, he, eq⟩ := P.exists_info_eq hZ
  obtain ⟨n', e', -, he', eq'⟩ := P.exists_info_eq hW
  grw [eq, eq', dist_le_entropy P e e' he he' c h, mul_pow, sq_sqrt (entropy_nonneg ..)]
  norm_num

theorem dist_info_sq_le (hZ : IsUniform Z) (hW : IsUniform W) (c : Ω → γ)
    (h : ∀ x y, c x = c y → (Z x = Z y ↔ W x = W y)) :
    dist (P.info Z) (P.info W) ^ 2 ≤ 4 * logRange c := by
  have := Fintype.ofFinite Ω
  grw [P.dist_info_sq_le_entropy hZ hW c h, Finset.entropy_le_log_card Finset.univ_nonempty
    (t := (Set.finite_range c).toFinset) (by simp), logRange,
    Nat.card_eq_card_finite_toFinset (Set.finite_range c)]

theorem eq_iff_eq_of_sub_eq {G : Type} [AddCommGroup G] {a b a' b' : G} (h : a - b = a' - b') :
    a = a' ↔ b = b' := by rw [← sub_eq_zero, sub_eq_sub_iff_sub_eq_sub.1 h, sub_eq_zero]

theorem dist_info_sq_le_log_ncard [AddCommGroup α] {Z' : Ω → α} (hZ : IsUniform Z)
    (hZ' : IsUniform Z') {s : Set α} (hs : s.Finite) (h : ∀ x, Z x - Z' x ∈ s) :
    dist (P.info Z) (P.info Z') ^ 2 ≤ 4 * log s.ncard := by
  grw [P.dist_info_sq_le hZ hZ' (fun x => Z x - Z' x) fun _ _ => eq_iff_eq_of_sub_eq,
    logRange_le_log_ncard hs h]

theorem dist_info_sq_le_card_mul {ι : Type} [Finite ι] [AddCommGroup α] {Z Z' : Ω → ι → α}
    (hZ : IsUniform Z) (hZ' : IsUniform Z') {s : Set α} (hs : s.Finite)
    (h : ∀ x i, Z x i - Z' x i ∈ s) :
    dist (P.info Z) (P.info Z') ^ 2 ≤ 4 * (Nat.card ι * log s.ncard) := by
  refine (P.dist_info_sq_le_log_ncard hZ hZ' (Set.Finite.pi fun _ => hs) fun x i _ => h x i).trans ?_
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi _), Nat.card_fun, Nat.cast_pow, log_pow,
    Nat.card_coe_set_eq]

theorem noise_inner_infoSubWhole_right (y : P.Point Ω) (Z : Ω → α) : ⟪y, P.noise Z⟫ = ⟪y, P.info Z⟫ - P.mass y :=
  P.inner_coneAdd_neg ..

theorem noise_inner_infoSubWhole_left (Z : Ω → α) (y : P.Point Ω) : ⟪P.noise Z, y⟫ = ⟪P.info Z, y⟫ - P.mass y :=
  P.coneAdd_neg_inner ..

@[simp] theorem noise_infoSubWhole_coneAdd_whole (Z : Ω → α) : P.noise Z ∔ P.whole Ω = P.info Z :=
  P.coneAdd_neg_whole _

@[simp] theorem noise_dist_infoSubWhole (Z : Ω → α) (W : Ω → β) :
    dist (P.noise Z) (P.noise W) = dist (P.info Z) (P.info W) := P.dist_coneAdd_neg ..

theorem mass_noise (h : IsUniform Z) : P.mass (P.noise Z) = logRange Z - log (Nat.card Ω) := by
  rw [noise, mass_coneAdd, P.mass_info h, mass_neg, sub_eq_add_neg]

theorem norm_noise_sq (h : IsUniform Z) : ‖P.noise Z‖ ^ 2 = log (Nat.card Ω) - logRange Z := by
  rw [noise, norm_coneAdd_sq, P.norm_info_sq h, norm_neg_sq, inner_neg, P.mass_info h]
  ring

theorem noise_infoSubWhole_congr (h : ∀ x y, Z x = Z y ↔ W x = W y) : P.noise Z = P.noise W := by
  rw [noise, P.info_congr h, noise]

theorem noise_relabel_infoSubWhole (e : Ω ≃ Ω') (Z : Ω → α) :
    P.relabel e (P.noise Z) = P.noise fun x => Z (e.symm x) := by
  rw [noise, relabel_coneAdd, relabel_info, relabel_neg, noise]

theorem noise_relabel_infoSubWhole_eq (e : Ω ≃ Ω') {W : Ω' → β} (h : ∀ x y, Z x = Z y ↔ W (e x) = W (e y)) :
    P.relabel e (P.noise Z) = P.noise W := by
  rw [noise, relabel_coneAdd, P.relabel_info_eq e h, relabel_neg, noise]

theorem noise_infoSubWhole_prodMap {W : Ω' → β} (hZ : IsUniform Z) (hW : IsUniform W) :
    (P.noise fun x : Ω × Ω' => (Z x.1, W x.2)) = P.sum (P.noise Z) (P.noise W) := by
  rw [noise, P.info_prodMap hZ hW, ← sum_neg, sum_coneAdd_sum, noise, noise]

theorem noise_infoSubWhole_of_injective (h : Injective Z) : P.noise Z = 0 := by
  rw [noise, P.info_of_injective h, whole_coneAdd_neg]

theorem noise_infoSubWhole_fst : P.noise (Prod.fst : A × B → A) = P.sum 0 (P.neg B) := by
  simp [noise, info_fst, ← sum_neg, sum_coneAdd_sum]

theorem noise_infoSubWhole_snd : P.noise (Prod.snd : A × B → B) = P.sum (P.neg A) 0 := by
  simp [noise, info_snd, ← sum_neg, sum_coneAdd_sum]

theorem isOpposite_info_infoSubWhole_for_noise (h : IsFrame Z W) : IsOpposite (P.info Z) (P.noise W) := by
  rw [IsOpposite, noise, ← coneAdd_neg_assoc, P.info_coneAdd_info_of_isFrame h, whole_coneAdd_neg]

theorem exists_eq_of_isFrame (h : IsFrame Z W) : ∃ e : Set.range Z × Set.range W ≃ Ω,
    P.info Z = P.relabel e (P.sum (P.whole _) 0) ∧ P.noise W = P.relabel e (P.sum (P.neg _) 0) := by
  obtain ⟨e, he, he'⟩ := h.exists_equiv
  refine ⟨e, P.info_eq e fun x y => by rw [he, he, Subtype.val_inj], ?_⟩
  rw [← noise_infoSubWhole_snd, P.noise_relabel_infoSubWhole_eq e (W := W) fun x y => by rw [he', he', Subtype.val_inj]]

theorem isMark_info (h : IsUniform Z) : P.IsMark (P.info Z) :=
  let ⟨_, e, _, _, eq⟩ := P.exists_info_eq h
  ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, e, .inl eq⟩

theorem isMark_infoSubWhole_for_noise (h : IsUniform Z) : P.IsMark (P.noise Z) :=
  let ⟨_, hW⟩ := h.exists_isFrame
  let ⟨e, _, eq⟩ := P.exists_eq_of_isFrame hW.symm
  ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, e, .inr eq⟩

theorem noise_inner_info_infoSubWhole_of_factorsThrough (hW : IsUniform W) (le : Z.FactorsThrough W) :
    ⟪P.info Z, P.noise W⟫ = 0 := by
  rw [noise_inner_infoSubWhole_right, P.inner_info_eq_norm_sq hW le, mass_info_eq_norm_sq, sub_self]

theorem noise_inner_info_infoSubWhole_nonpos (hZ : IsUniform Z) (W : Ω → β) : ⟪P.info Z, P.noise W⟫ ≤ 0 := by
  rw [noise_inner_infoSubWhole_right, P.mass_info hZ]
  exact sub_nonpos.2 (P.inner_info_le Z W)

theorem noise_neg_le_inner_info_infoSubWhole (hZ : IsUniform Z) (W : Ω → β) :
    -logRange Z ≤ ⟪P.info Z, P.noise W⟫ := by
  rw [noise_inner_infoSubWhole_right, P.mass_info hZ]
  linarith [P.inner_info_nonneg Z W]

theorem noise_info_pair_coneAdd_infoSubWhole (h : IsFrame W U) (hZ : IsUniform Z) (le : Z.FactorsThrough W) :
    (P.info fun x => (Z x, U x)) ∔ P.noise W = P.info Z := by
  have inj : Injective fun x => ((Z x, U x), W x) :=
    fun x y e => h.eq x y (congrArg (·.2) e) (congrArg (·.1.2) e)
  rw [noise, ← coneAdd_neg_assoc, (P.info_coneAdd_info (Z := fun x => (Z x, U x)) h.left hZ
    (isUniform_of_injective inj) (fun _ _ => congrArg Prod.fst) le fun x y e => ?_).1,
    P.info_of_injective inj, coneAdd_comm (P.whole Ω), coneAdd_whole_neg]
  obtain ⟨z, a, b⟩ := h.exists_pair y x
  exact ⟨z, Prod.ext ((le a).trans e.symm) b, a⟩

theorem noise_neg_dist_sq_le_inner_infoSubWhole (hZ : IsUniform Z) (hU : IsUniform U) (hW : IsUniform W)
    (le : U.FactorsThrough W) (large : logRange Z ≤ logRange U) :
    -(dist (P.info Z) (P.info U) ^ 2 / 2) ≤ ⟪P.info Z, P.noise W⟫ := by
  rw [noise_inner_infoSubWhole_right, dist_sq_eq, P.mass_info hZ, P.norm_info_sq hZ, P.norm_info_sq hU]
  linarith [P.inner_info_mono Z hW le]

end Points

namespace Model

variable (M : Model) {Ω α : Type} [Finite Ω] [Nonempty Ω]

theorem height_zero : M.HeightLE (0 : M.Point Ω) 0 := by
  simpa using M.height_coneAdd (M.height_whole Ω) (M.height_neg Ω)

theorem height_of_isMark {x : M.Point Ω} (h : M.IsMark x) : M.HeightLE x 0 := by
  obtain ⟨A, B, _, _, _, _, e, rfl | rfl⟩ := h
  · simpa using M.height_relabel (M.height_sum (M.height_whole A) M.height_zero) e
  · simpa using M.height_relabel (M.height_sum (M.height_neg A) M.height_zero) e

theorem height_info (Z : Ω → α) : M.HeightLE (M.info Z) 0 := by
  by_cases h : IsUniform Z
  · exact M.height_of_isMark (M.isMark_info h)
  · rw [M.info_of_not_isUniform h]
    exact M.height_zero

theorem noise_heightLE_infoSubWhole (Z : Ω → α) : M.HeightLE (M.noise Z) 0 :=
  M.height_mono (M.height_coneAdd (M.height_info Z) (M.height_neg Ω)) (by simp)

end Model

end FontaineMazurTheory.Traces
