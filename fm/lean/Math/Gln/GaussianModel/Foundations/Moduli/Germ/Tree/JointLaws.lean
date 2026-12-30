import Gln.GaussianModel.Foundations.Moduli.Germ.Defs

noncomputable section
namespace GaussianFoundations.Moduli.Germ.Tree
open Set MeasureTheory Filter Topology
variable {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] {Y B B' : α} {P : α → Prop}

def Free (Y : α) (P : α → Prop) : Prop := ∀ ⦃B⦄, P B → rk (Y ⊓ B) = rk Y * rk B

theorem corank_sup_eq_mul_iff : latticeCorank (Y ⊔ B) = latticeCorank Y * latticeCorank B ↔ rk (Y ⊓ B) = rk Y * rk B := by
  unfold latticeCorank; constructor <;> intro h <;> linarith [rk_sup_add_inf Y B]

theorem Free.inf_sup (h : Free Y P) (l : Flag.IsLat P) (b : P B) (b' : P B') : Y ⊓ (B ⊔ B') = Y ⊓ B ⊔ Y ⊓ B' := by
  refine (eq_of_le_of_rk_le le_inf_sup (le_of_eq ?_)).symm
  have e := rk_sup_add_inf (Y ⊓ B) (Y ⊓ B')
  rw [← inf_inf_distrib_left, h b, h b', h (l.inf b b')] at e
  rw [h (l.sup b b')]; linear_combination rk Y * rk_sup_add_inf B B' - e

theorem Free.inf_finsetSup (h : Free Y P) (l : Flag.IsLat P) {γ : Type} {Q : γ → α} (b : ∀ c, P (Q c)) (s : Finset γ) :
    Y ⊓ s.sup Q = s.sup fun c => Y ⊓ Q c := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons c s _ ih => simp [h.inf_sup l (b c) (Finset.sup_induction l.bot (fun _ h _ => l.sup h) fun c (_ : c ∈ s) => b c), ih]

section
variable {γ X : Type} [SemilatticeSup γ] [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {Q : γ → α} {S : γ → Set X} {V : ℝ}

theorem law_of_distrib [DecidableEq γ] (hQ : ∀ c d, Q (c ⊔ d) = Q c ⊓ Q d) (hS : ∀ c d, S (c ⊔ d) = S c ⊓ S d) (m : ∀ c, MeasurableSet (S c))
    (r : ∀ c, rk (Q c) = μ.real (S c) / V)
    (h : ∀ s : Finset γ, s.Nonempty → ∃ c ∈ s, Q c ⊓ (s.erase c).sup Q ≤ (s.erase c).sup fun d => Q c ⊓ Q d) :
    (∀ s : Finset γ, rk (s.sup Q) = μ.real (s.sup S) / V) ∧ ∀ c (s : Finset γ), Q c ⊓ s.sup Q = s.sup fun d => Q c ⊓ Q d := by
  have le c (s : Finset γ) : (s.sup fun d => Q c ⊓ Q d) ≤ Q c ⊓ s.sup Q := Finset.sup_le fun d h => inf_le_inf_left _ (Finset.le_sup h)
  have img c (s : Finset γ) : (s.image (c ⊔ ·)).sup Q = s.sup fun d => Q c ⊓ Q d := by simp [Function.comp_def, hQ]
  have sets c (s : Finset γ) : μ.real ((insert c s).sup S) + μ.real ((s.image (c ⊔ ·)).sup S) = μ.real (S c) + μ.real (s.sup S) := by
    simp only [Finset.sup_insert, Finset.sup_image, Function.comp_def, hS, ← Finset.sup_inf_distrib_left]
    exact measureReal_union_add_inter' (m c)
  have law n : ∀ s : Finset γ, s.card = n → rk (s.sup Q) = μ.real (s.sup S) / V := by
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    rintro s rfl
    obtain rfl | n := s.eq_empty_or_nonempty
    · simp
    obtain ⟨c, mem, l⟩ := h s n
    have a := ih _ (Finset.card_erase_lt_of_mem mem) _ rfl
    have b := ih _ ((Finset.card_image_le (f := (c ⊔ ·))).trans_lt (Finset.card_erase_lt_of_mem mem)) _ rfl
    have d := sets c (s.erase c)
    have e := rk_sup_add_inf (Q c) ((s.erase c).sup Q)
    rw [img, (le ..).antisymm l] at b; rw [← Finset.sup_insert] at e; rw [Finset.insert_erase mem] at d e
    linear_combination e - d / V + a - b + r c
  refine ⟨fun s => law _ s rfl, fun c s => (eq_of_le_of_rk_le (le c s) (le_of_eq ?_)).symm⟩
  have e := rk_sup_add_inf (Q c) (s.sup Q)
  rw [← Finset.sup_insert] at e; rw [← img]
  linear_combination e - sets c s / V + law _ s rfl - law _ (insert c s) rfl - law _ (s.image (c ⊔ ·)) rfl + r c

theorem inf_corner {ι T β : Type} [LinearOrder T] [Lattice β] [OrderTop β] {y : ι → T → β} (a : ∀ i, Antitone (y i)) (t : Finset ι) (c d : ι → T) :
    (t.inf fun i => y i ((c ⊔ d) i)) = (t.inf fun i => y i (c i)) ⊓ t.inf fun i => y i (d i) := by
  rw [← Finset.inf_inf]; exact Finset.inf_congr rfl fun i _ => (a i).map_sup ..

theorem law_finite {ι T : Type} [LinearOrder ι] [LinearOrder T] {y : ι → T → α} {E : ι → T → Set X} (one : rk (⊤ : α) = 1)
    (a : ∀ i, Antitone (y i)) (a' : ∀ i, Antitone (E i)) (m : ∀ i c, MeasurableSet (E i c))
    (r : ∀ (t : Finset ι) (c : ι → T), ∏ i ∈ t, rk (y i (c i)) = μ.real (t.inf fun i => E i (c i)) / V)
    (free : ∀ i, ∃ P, Flag.IsLat P ∧ (∀ k < i, ∀ c, P (y k c)) ∧ ∀ c, Free (y i c) P) (t : Finset ι) (s : Finset (ι → T)) :
    rk (s.sup fun c => t.inf fun i => y i (c i)) = μ.real (s.sup fun c => t.inf fun i => E i (c i)) / V := by
  classical
  choose P l mem free using free
  let Q (t : Finset ι) (c : ι → T) := t.inf fun i => y i (c i)
  have inP {i t} (h : ∀ k ∈ t, k < i) c : P i (Q t c) := Finset.inf_induction (l i).top (fun _ h _ => (l i).inf h) fun k m => mem i k (h k m) _
  have prod t c : rk (Q t c) = ∏ i ∈ t, rk (y i (c i)) := by
    induction t using Finset.induction_on_max with
    | empty => simpa [Q]
    | insert i t h ih => rw [Finset.prod_insert fun m => (h i m).false, ← ih, ← free i _ (inP h c)]; simp [Q]
  have law t := law_of_distrib (Q := Q t) (inf_corner a t) (inf_corner a' t)
    (fun c => Finset.inf_induction (p := MeasurableSet) .univ (fun _ h _ => h.inter) fun _ _ => m ..) fun c => (prod t c).trans (r t c)
  refine (law t ?_).1 s
  induction t using Finset.induction_on_max with
  | empty => exact fun s ⟨c, m⟩ => ⟨c, m, by simp [Q]⟩
  | insert i t h ih =>
    intro s n
    obtain ⟨c, m, top⟩ := s.exists_max_image (· i) n
    have e d : Q (insert i t) d = y i (d i) ⊓ Q t d := Finset.inf_insert
    refine ⟨c, m, le_trans (b := y i (c i) ⊓ (Q t c ⊓ (s.erase c).sup (Q t))) ?_ ?_⟩
    · rw [← inf_assoc, e]; exact inf_le_inf_left _ (Finset.sup_mono_fun fun d _ => e d ▸ inf_le_right)
    rw [(law t ih).2, (free i _).inf_finsetSup (l i) fun d => (l i).inf (inP h c) (inP h d)]
    refine Finset.sup_mono_fun fun d m => ?_
    have := a i (top d (Finset.mem_of_mem_erase m))
    rw [e, e]; order

end

theorem le_side {N : ℝ} (p : 0 < N) (i) : N ≤ side N i := le_mul_of_one_le_left p.le (by simp)

theorem isLaw [CompleteSpace α] {N : ℝ} {y : Fin 4 → ℝ → α} (p : 0 < N) (one : rk (⊤ : α) = 1) (a : ∀ i, Antitone (y i))
    (r : ∀ i, ∀ c ∈ Icc 0 N, latticeCorank (y i c) = c / side N i)
    (free : ∀ i, ∃ P, Flag.IsLat P ∧ (∀ k < i, ∀ c : Icc 0 N, P (y k c)) ∧ ∀ c : Icc 0 N, Free (y i c) P) : IsLaw N y := by
  classical
  intro U up
  let μ : Measure (Fin 4 → ℝ) := volume.restrict (Icc 0 (side N))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  let C := {c // c ∈ U ∧ ∀ i, c i ∈ Icc 0 N}
  have fin (s : Finset C) : rk (s.sup fun c => Finset.univ.inf fun i => y i (c.1 i)) = μ.real (⋃ c ∈ s, Ici c.1) / (24 * N ^ 4) := by
    have h := law_finite (μ := μ) (V := 24 * N ^ 4) (y := fun i (c : Icc 0 N) => y i c) (E := fun i c => {p | c.1 ≤ p i}) one
      (fun i _ _ l => a i l) (fun i c d l p (h : d.1 ≤ p i) => le_trans (a := c.1) l h) (fun _ _ => measurableSet_le (by fun_prop) (by fun_prop))
      (fun t c => ?_) free .univ (s.image fun c i => ⟨c.1 i, c.2.2 i⟩)
    · rw [Finset.sup_image, Finset.sup_image] at h
      refine h.trans ?_; congr 2; ext; simp [Pi.le_def]
    let d i := if i ∈ t then (c i).1 else 0
    have l i : d i ∈ Icc 0 N := by simp only [d]; split; exacts [(c i).2, ⟨le_rfl, p.le⟩]
    have e : (t.inf fun i => {p : Fin 4 → ℝ | (c i).1 ≤ p i}) ∩ Icc 0 (side N) = Icc d (side N) := by
      ext q; simp only [Finset.inf_set_eq_iInter, mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_Icc, Pi.le_def, ← and_assoc, Pi.zero_apply]
      refine and_congr_left' (forall_and.symm.trans (forall_congr' fun i => ?_))
      have := (c i).2.1
      simp only [d]; grind
    rw [measureReal_restrict_apply' measurableSet_Icc, e, Measure.real, Real.volume_Icc_pi_toReal fun i => (l i).2.trans (le_side p i),
      show 24 * N ^ 4 = ∏ i, side N i by simp [Fin.prod_univ_four, side]; ring, ← Finset.prod_div_distrib, ← Fintype.prod_ite_mem]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [sub_div, div_self (p.trans_le (le_side p i)).ne']
    simp only [d]; split
    · simp [← r i _ (c i).2, latticeCorank]
    · simp
  let W := ⋃ c : C, Ici c.1
  have e : volume.real {p : Fin 4 → ℝ | (∀ i, p i ∈ Icc 0 (side N i)) ∧ (fun i => min (p i) N) ∈ U} = μ.real W := by
    rw [measureReal_restrict_apply' measurableSet_Icc]; congr 1; ext q
    refine ⟨fun ⟨h, m⟩ => ⟨mem_iUnion.2 ⟨⟨_, m, fun i => ⟨le_min (h i).1 p.le, min_le_right ..⟩⟩, fun i => min_le_left ..⟩,
      fun i => (h i).1, fun i => (h i).2⟩, fun ⟨m, h⟩ => ⟨fun i => ⟨h.1 i, h.2 i⟩, ?_⟩⟩
    obtain ⟨c, l⟩ := mem_iUnion.1 m
    exact up (fun i => le_min (l i) (c.2.2 i).2) c.2.1
  rw [e]
  refine le_antisymm (le_of_tendsto' ((continuous_rk.tendsto _).comp (Flag.tendsto_lub _)) fun s => (fin s).trans_le ?_) ?_
  · exact div_le_div_of_nonneg_right (measureReal_mono (iUnion₂_subset_iUnion ..) (measure_ne_top μ _)) (by positivity)
  have null : μ (frontier W) = 0 := Measure.absolutelyContinuous_restrict (isUpperSet_iUnion fun c : C => isUpperSet_Ici c.1).null_frontier
  rw [div_le_iff₀ (by positivity), Measure.real, ← measure_interior_of_null_frontier null, isOpen_interior.measure_eq_iSup_isCompact]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (rk_nonneg _) (by positivity)) (iSup₂_le fun K sub => iSup_le fun k => ?_)
  obtain ⟨s, h⟩ := k.elim_finite_subcover (fun c : C => univ.pi fun i => Ioi (c.1 i)) (fun _ => isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi) fun q m => by
    have t : Tendsto (fun (t : ℝ) i => q i - t) (𝓝[>] 0) (𝓝 q) := (Continuous.tendsto' (by fun_prop) 0 q (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, m, p⟩ := ((t.eventually_mem (mem_interior_iff_mem_nhds.1 (sub m))).and eventually_mem_nhdsWithin).exists
    exact mem_iUnion.2 ((mem_iUnion.1 m).imp fun c l i _ => (l i).trans_lt (sub_lt_self _ p))
  rw [← ofReal_measureReal]; refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).1 ?_)
  refine le_trans ?_ ((fin s).symm.trans_le (rk_mono (Finset.sup_le fun c _ => Flag.le_lub (fun c : C => Finset.univ.inf fun i => y i (c.1 i)) c)))
  exact div_le_div_of_nonneg_right (measureReal_mono (h.trans (iUnion₂_mono fun c _ q m i => le_of_lt (m i trivial))) (measure_ne_top μ _)) (by positivity)

end GaussianFoundations.Moduli.Germ.Tree
