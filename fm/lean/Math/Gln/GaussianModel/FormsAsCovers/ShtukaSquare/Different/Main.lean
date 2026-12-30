import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.DeepCosets
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.Additivity

noncomputable section
namespace FormsAsCovers.Blur.Different
open Grand GaussianFoundations GaussianFoundations.Galois 𝔸 Diagonal Hodge Filter
open Matrix hiding vec
open scoped Matrix.Norms.Elementwise Pointwise MatrixGroups

theorem exists_cosets {q k : ℕ} [prime : Fact q.Prime] (b : SL(k, ℚ_[q])) (m : ℕ) : ∃ t : Finset SL(k, ℚ_[q]), t.card ≤ (q ^ k) ^ k ∧
    (∀ c ∈ t, ‖c.1 - b.1‖ = rad q m) ∧ ∀ g : SL(k, ℚ_[q]), ‖g.1 - b.1‖ = rad q m → ∃ c ∈ t, ‖g.1 - c.1‖ ≤ rad q (m + 1) := by
  classical
  have e : ‖(q : ℚ_[q]) ^ m‖ = rad q m := by simp [rad]
  have this (g : {g : SL(k, ℚ_[q]) // ‖g.1 - b.1‖ = rad q m}) : ∃ d : Fin k → Fin k → Fin q, ‖g.1.1 - (b.1 + .of fun i j => (q : ℚ_[q]) ^ m * (d i j).1)‖ ≤ rad q (m + 1) := by
    choose d l using fun i j => exists_digit (a := (g.1.1 - b.1) i j / (q : ℚ_[q]) ^ m) <| by
      rw [norm_div, e, div_le_one (rad_pos m)]; exact (norm_entry_le_entrywise_sup_norm _).trans g.2.le
    refine ⟨d, norm_lt_rad.1 ((norm_lt_iff (rad_pos m)).2 fun i j => ?_)⟩
    have := l i j
    rwa [div_sub' (by simp [prime.out.ne_zero]), norm_div, e, div_lt_one (rad_pos m), Matrix.sub_apply, sub_sub] at this
  choose d l using this
  refine ⟨.image (fun x => (Set.rangeSplitting d x).1) .univ, Finset.card_image_le.trans ((set_fintype_card_le_univ _).trans (by simp)),
    Finset.forall_mem_image.2 fun x _ => (Set.rangeSplitting d x).2, fun g h => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨_, ⟨g, h⟩, rfl⟩), norm_sub_le_of (l ⟨g, h⟩) ?_⟩⟩
  have := l (Set.rangeSplitting d ⟨_, ⟨g, h⟩, rfl⟩)
  rwa [Set.apply_rangeSplitting d, norm_sub_rev] at this

theorem sum_halves (m : ℕ) : ∑ t ∈ .range m, (2⁻¹ : ℝ) ^ (t / 2) ≤ 4 := by
  have : ∑ t ∈ .range (2 * m), (2⁻¹ : ℝ) ^ (t / 2) = 4 - 4 * 2⁻¹ ^ m := by
    induction m with
    | zero => simp
    | succ m i => rw [mul_add, Finset.sum_range_succ, Finset.sum_range_succ, i, show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]; ring
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity).trans (this.trans_le (by simp))

variable {L : Lin} [World L] [Arith L] {n q a m : ℕ} [HasField n] [NeZero n] [prime : Fact q.Prime] {ι : Fld n →+* ℚ_[q]} {S : Square L n} {θ C : ℝ} {E β : Set (Label n)}
  {𝔾 : Subgroup (Label n)}

theorem cell_subset {b c : SL(frank n, ℚ_[q])} {m'} (l : m ≤ m') (h : ‖b.1 - c.1‖ ≤ rad q m) : cell ι b m' E ⊆ cell ι c m E :=
  Set.mul_subset_mul_right (Set.image_mono fun _ k => norm_sub_le_of (le_trans k (rad_anti.antitone l)) h)

theorem IsLarge.coprime (large : IsLarge ι) (z : a ≠ 0) (pos : 0 < m) (comm : ∀ x ∈ E, ∀ g, Commute x (label ι g)) (steps : ∀ i, label ι (step i) ∈ 𝔾)
    (sep : ∀ e < 2, S.Separates 𝔾 a θ (cell ι 1 (m + e + 1) E) (exactLevelLabels ι (m + e) E)) : ∃ C ≥ 0, ∀ {Ω : Type} (A : Ω → Set (Label n)) (b : Ω → SL(frank n, ℚ_[q])) (M : ℕ),
      (∀ ω, ‖(b ω).1 - 1‖ ≤ rad q m) → (∀ ω, A ω ⊆ cell ι (b ω) (m + M) E) →
        ∀ o, label ι (b o) ∈ 𝔾 → Coprime S θ A C C {ω | ‖(b ω).1 - (b o).1‖ ≤ rad q (m + M)} {ω | ‖(b ω).1 - (b o).1‖ ≤ rad q (m + M)}ᶜ := by
  obtain ⟨C, p, meets⟩ := ((eventually_ge_atTop 0).and ((Set.finite_Iio 2).eventually_all.2 fun e l => large.meets z (by omega) comm steps (sep e l))).exists
  have cosets := exists_cosets (q := q) (k := frank n)
  generalize (q ^ frank n) ^ frank n = N at cosets
  have pN : 0 ≤ N * C := by positivity
  refine ⟨N * C * 4 + C, by positivity, fun {Ω} A b M near sub o mem => ?_⟩
  have := coprime_tower (S := S) (θ := θ) (A := A) (C := (N + 1) * C) (U := fun t => {ω | ‖(b ω).1 - (b o).1‖ ≤ rad q (m + t)}) (δ := fun t => N * C * 2⁻¹ ^ (t / 2))
    (fun _ => by positivity) (fun _ _ k => le_trans k (rad_anti.antitone (by omega))) M fun t l => by
      obtain ⟨F, card, far, cover⟩ := cosets (b o) (m + t)
      have h := meets (t % 2) (t.mod_lt two_pos) (t / 2) (b o)
      rw [add_assoc m, Nat.mod_add_div] at h
      refine ((coprime_shell (A := A) F (fun c k => h c mem ((near o).trans_lt (rad_lt_one pos)) (far c k)) p (by positivity)).weaken (by positivity)
        (by rw [← mul_assoc]; gcongr)).mono (by gcongr) (fun ω k => (sub ω).trans (cell_subset (by omega) k)) fun ω k => ?_
      obtain ⟨c, i, k⟩ := cover (b ω) (eq_of_le_of_not_lt k.1 (norm_lt_rad.not.2 k.2))
      exact ⟨c, i, (sub ω).trans (cell_subset (by omega) k)⟩
  exact (this.weaken (by positivity) (by grw [← Finset.mul_sum, sum_halves]; linarith)).mono (by linarith) le_rfl fun ω k =>
    ⟨norm_sub_le_of (near ω) (norm_sub_rev (b o).1 1 ▸ near o), k⟩

variable (ι) in
theorem continuous_label : Continuous (label ι) := by
  have c : Continuous fun g : SL(frank n, ℚ_[q]) => (label ι g).1.1 := continuous_matrix fun i j => by
    have this (g : SL(frank n, ℚ_[q])) : (label ι g).1.1 i j = (Pi.single j 1 + lift ι (g.1 *ᵥ part ι (Pi.single j 1) - part ι (Pi.single j 1)) : Fin n → 𝔸) i := by
      have := congrFun (embed_mulVec ι g.toGL (Pi.single j 1)) i
      rwa [mulVec_single_one] at this
    simp only [this, Pi.add_apply, lift_apply]; fun_prop
  exact continuous_induced_rng.2 (Units.continuous_iff.2 ⟨c, by simpa [Function.comp_def] using c.comp continuous_inv⟩)

theorem isCompact_label {K : Set (Mat q (frank n))} (h : IsCompact K) (k : IsCompact E) : IsCompact (label ι '' {g | g.1 ∈ K} * E) :=
  ((SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage h).image (continuous_label ι)).mul k

instance {k} : ProperSpace (Mat q k) := inferInstanceAs (ProperSpace (Fin k → Fin k → ℚ_[q]))

theorem isCompact_cell (h : IsCompact E) (b m) : IsCompact (cell ι b m E) := by
  simpa only [cell, mem_closedBall_iff_norm] using isCompact_label (ι := ι) (isCompact_closedBall b.1 (rad q m)) h

theorem isCompact_rim_of_isCompact (h : IsCompact E) (m) : IsCompact (exactLevelLabels ι m E) := by
  simpa only [exactLevelLabels, mem_sphere_iff_norm] using isCompact_label (ι := ι) (isCompact_sphere 1 (rad q m)) h

variable (ι) in
def away : Subgroup (Label n) where
  carrier := {x | (∀ v, part ι (x.1.1 *ᵥ v) = part ι v) ∧ ∀ y, x.1.1 *ᵥ lift ι y = lift ι y}
  one_mem' := by simp
  mul_mem' a b := by simp [← mulVec_mulVec, a.1, a.2, b.1, b.2]
  inv_mem' {x} a := ⟨fun v => by rw [← a.1, mulVec_mulVec, Subgroup.coe_inv, x.1.mul_inv, one_mulVec],
    fun y => by nth_rw 1 [← a.2]; rw [mulVec_mulVec, Subgroup.coe_inv, x.1.inv_mul, one_mulVec]⟩

theorem label_mulVec (g v) : (label ι g).1.1 *ᵥ v = v + lift ι (g.1 *ᵥ part ι v - part ι v) := embed_mulVec ..

theorem commute_away {x} (h : x ∈ away ι) (g) : Commute x (label ι g) := Subtype.ext <| Units.ext <| ext_iff_mulVec.2 fun v => by
  simp only [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, label_mulVec, mulVec_add, h.1, h.2]

omit [NeZero n] in
variable (ι) in
theorem part_lift_ne {q' : ℕ} [Fact q'.Prime] (ι' : Fld n →+* ℚ_[q']) (ne : q ≠ q') (y) : part ι (lift ι' y) = 0 := by
  simp [part_apply, lift_apply, ev_single_ne ne, ← Pi.zero_def]

theorem label_mem_away {q' : ℕ} [Fact q'.Prime] (ι' : Fld n →+* ℚ_[q']) (ne : q ≠ q') (g) : label ι' g ∈ away ι := by
  constructor <;> intro v <;> rw [label_mulVec]
  · rw [map_add, part_lift_ne ι ι' ne, add_zero]
  · rw [part_lift_ne ι' ι ne.symm, mulVec_zero, sub_self, map_zero, add_zero]

theorem eq_of_label {g g' x x'} (h : x ∈ away ι) (k : x' ∈ away ι) (e : label ι g * x = label ι g' * x') : g = g' := Subtype.ext <| ext_iff_mulVec.2 fun y => by
  have := congrArg (fun x : Label n => part ι (x.1.1 *ᵥ lift ι y)) e
  simpa only [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, h.2, k.2, label_mulVec, map_add, part_lift, add_sub_cancel] using this

theorem separates (sep : S.HasSeparation 𝔾 a θ β) (compact : IsCompact E) (off : E ⊆ away ι) (sub : cell ι 1 m E ⊆ β) (e) :
    S.Separates 𝔾 a θ (cell ι 1 (m + e + 1) E) (exactLevelLabels ι (m + e) E) := by
  have le {m'} (l : m ≤ m') := (cell_subset (b := 1) l (by simpa using (rad_pos m).le)).trans sub
  refine sep _ (le (by omega)) _ (.trans (Set.mul_subset_mul_right (Set.image_mono fun _ => Eq.le)) (le (m.le_add_right e))) (isCompact_cell compact ..)
    (isCompact_rim_of_isCompact compact _) (Set.disjoint_left.2 ?_)
  rintro _ ⟨_, ⟨g, l, rfl⟩, x, i, rfl⟩ ⟨_, ⟨g', k, rfl⟩, x', i', eq⟩
  exact (norm_lt_rad.2 l).ne (eq_of_label (off i') (off i) eq ▸ k)

variable (ι) in
theorem exists_countable : ∃ Q : Set (Label n), Q.Countable ∧ (∀ i, label ι (step i) ∈ Q) ∧ ∀ (g : SL(frank n, ℚ_[q])) m, ∃ b, label ι b ∈ Q ∧ ‖g.1 - b.1‖ ≤ rad q m := by
  have : SecondCountableTopology (Mat q (frank n)) := inferInstanceAs (SecondCountableTopology (Fin _ → Fin _ → ℚ_[q]))
  have : SecondCountableTopology {g : Mat q (frank n) // g.det = 1} := Topology.IsInducing.subtypeVal.secondCountableTopology
  obtain ⟨Q, c, dense⟩ := TopologicalSpace.exists_countable_dense {g : Mat q (frank n) // g.det = 1}
  refine ⟨label ι '' (.range step ∪ Q), ((Set.countable_range _).union c).image _, fun i => ⟨_, .inl ⟨i, rfl⟩, rfl⟩, fun g m => ?_⟩
  obtain ⟨b, k, l⟩ := dense.exists_dist_lt ⟨g.1, g.2⟩ (rad_pos (q := q) m)
  exact ⟨b, ⟨b, .inr k, rfl⟩, (dist_eq_norm g.1 b.1).ge.trans l.le⟩

theorem different {P : Type} [Finite P] {q : P → ℕ} [∀ p, Fact (q p).Prime] {ι : ∀ p, Fld n →+* ℚ_[q p]} {E : P → Set (Label n)} (sep : S.HasSeparation 𝔾 a θ β)
    (z : a ≠ 0) (pos : 0 < m) (large : ∀ p, IsLarge (ι p)) (compact : ∀ p, IsCompact (E p)) (off : ∀ p, E p ⊆ away (ι p)) (sub : ∀ p, cell (ι p) 1 m (E p) ⊆ β)
    (steps : ∀ p i, label (ι p) (step i) ∈ 𝔾) :
    ∀ᶠ C in atTop, ∀ {Ω : Type} [Finite Ω] (A : Ω → Set (Label n)) (b : ∀ p, Ω → SL(frank n, ℚ_[q p])) (M : ℕ), (∀ p ω, label (ι p) (b p ω) ∈ 𝔾) →
      (∀ p ω, ‖(b p ω).1 - 1‖ ≤ rad (q p) m) →
      (∀ p ω, A ω ⊆ cell (ι p) (b p ω) (m + M) (E p)) → (∀ ω o, (∀ p, ‖(b p ω).1 - (b p o).1‖ ≤ rad (q p) (m + M)) → ω = o) → S.Glues θ C A := by
  have := Fintype.ofFinite P
  choose C pC h using fun p => (large p).coprime z pos (fun _ k => commute_away (off p k)) (steps p) fun e _ => separates sep (compact p) (off p) (sub p) e
  refine (eventually_ge_atTop (∑ p, C p)).mono fun C' le Ω _ A b M mem near sub inj => glues fun o => ?_
  have nonneg (t : Finset P) := Finset.sum_nonneg (s := t) fun p _ => pC p
  have this (t : Finset P) : let U := ⋂ p ∈ t, {ω | ‖(b p ω).1 - (b p o).1‖ ≤ rad (q p) (m + M)}; Coprime S θ A C' (∑ p ∈ t, C p) U Uᶜ := by
    classical
    induction t using Finset.induction with
    | empty => simpa using coprime_empty le_rfl
    | insert p t k i =>
      rw [Finset.sum_insert k, Finset.set_biInter_insert]
      exact ((h p A (b p) M (near p) (sub p) o (mem p o)).mono ((Finset.single_le_sum (fun p _ => pC p) (Finset.mem_univ p)).trans le) le_rfl le_rfl).inter i (pC p) (nonneg t)
  exact ((this .univ).weaken (nonneg _) le).mono le_rfl (by simp [(rad_pos _).le]) (Set.compl_subset_compl.2 fun ω k => inj ω o (by simpa using k))

theorem _root_.FormsAsCovers.Blur.Diagonal.Square.Glues.length_le {Ω : Type} [Fintype Ω] {A : Ω → Set (Label n)} (h : S.Glues θ C A) (sub : ∀ ω, A ω ⊆ β) {D} (d : (C, C) ≤ D) :
    ∑ ω, S.length (A ω) θ D ≤ S.length β θ ((C, C) + D) := by
  have fin (D X) : S.G (S.Γ D) X ≠ ⊤ := ne_top_of_le_ne_top (S.finite D) (S.G.anti_right bot_le)
  simp only [Square.length, Square.rel, S.G.self_inf]
  rw [← ENNReal.toReal_sum fun _ _ => fin _ _]
  refine ENNReal.toReal_mono (fin _ _) (le_trans (b := ∑ ω, S.G (S.im (S.theta (C, C)) D) (S.null (A ω) θ)) (Finset.sum_le_sum fun ω _ => ?_) ?_)
  · rw [Square.im, S.G.map_left]
    refine S.G.anti_right fun ξ k => ?_
    have : S.null (A ω) θ ≤ (S.null (A ω) θ).comap (act S (S.theta (-(C, C)))) := iSup₂_le fun f e => iSup_le fun D => Submodule.map_le_iff_le_comap.1 <|
      le_iSup₂_of_le _ (e.mul_left (mul_mem (Pair.fst_mem _) (Pair.snd_mem _))) (le_iSup_of_le D (im_mul ..).ge)
    have := this k
    simp only [Submodule.mem_comap, DistribSMul.toLinearMap_apply, ← mul_smul, ← theta_add, neg_add_cancel] at this
    simpa [Square.theta] using this
  rw [← S.G.pi]
  refine (S.G.triangle ..).trans ((add_le_add (h D d).le (S.G.sup_le_add ..)).trans ?_)
  have le (A D) : S.ideal A θ D ≤ S.null A θ := iSup_le fun _ => iSup₂_le fun f e => le_iSup₂_of_le f e.2 (le_iSup_of_le _ le_rfl)
  rw [S.G.eq_zero (Submodule.pi_mono fun ω _ => le (A ω) _), zero_add, add_zero, S.G.map_left]
  exact S.G.anti_right fun ξ k ω _ => (iSup₂_le fun f e => le_iSup₂_of_le f (e.subset (sub ω)) le_rfl : S.null β θ ≤ S.null (A ω) θ) k

end FormsAsCovers.Blur.Different
