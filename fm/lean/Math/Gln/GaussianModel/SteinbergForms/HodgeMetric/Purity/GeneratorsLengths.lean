import Gln.GaussianModel.SteinbergForms.HodgeMetric.Purity.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Minimisers

noncomputable section

namespace SteinbergForms.Pure

open GaussianFoundations RankTwoForms ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {X Y M N T E : K.Mod ι} {A Z : K.Sub ι} {S : Set Site} {t : ℝ}

@[fun_prop] theorem bdd_gens {P : Type} (X Y : P → K.Mod ι) : Bdd fun y => gens (X y) (Y y) :=
  .of_mem fun _ => ⟨gens_nonneg .., (gens_le_rk ..).trans (rk_mono le_top)⟩

theorem gens_inf_le (Y M N : K.Mod ι) (w : Y ≲ ball 0 := by within) : gens Y (M ⊓ N) ≤ gens Y M + gens Y N := by
  grw [gens_triangle Y (Y ⊓ M), gens_inf, ← gens_inf (Y ⊓ M), ← inf_assoc, inf_right_idem, gens_inf]
  gcongr; exact inf_le_left

theorem generators_le_excess₂ (Y : K.Mod ι) (A : K.Sub ι) (w : Y ≲ ball 0 := by within) : gens Y (sub A) ≤ exc (span Y) A :=
  le_of_tendsto (tendsto_gens ..) <| eventually_mem_nhdsWithin.mono fun t (p : 0 < t) => by
    have := len_twist_eq_fibreRank (Y ⊔ sub A) p.le
    rw [← len_sup_sup_twist _ _ p.le, sup_of_le_right (a := sub A) (by simp), this, fibreRank_sup_sub .., mul_div_cancel_left₀ _ p.ne']

theorem gens_sup_sub (Y M : K.Mod ι) (A Z : K.Sub ι) (w : Y ⊔ M ≲ ball 0 := by within) : gens Y (M ⊔ sub A) ≤ gens Y (M ⊔ sub Z) + exc Z A := by
  have : Y ⊓ (M ⊔ sub Z) ≤ sub Z ⊓ (Y ⊔ M) ⊔ (M ⊔ sub A) :=
    (le_inf inf_le_right (inf_le_left.trans le_sup_left)).trans <| (sup_inf_assoc_of_le (sub Z) (le_sup_right (a := Y))).le.trans
      (sup_le (le_sup_of_le_right le_sup_left) le_sup_left)
  grw [gens_triangle Y (Y ⊓ (M ⊔ sub Z)), gens_inf, gens_mono this le_rfl, gens_sup, gens_anti (sub Z ⊓ _) (le_sup_right (a := M)), generators_le_excess₂ _ A]
  gcongr; exact span_le_iff.2 inf_le_left

theorem len_sup_sub (pt : 0 < t) (Y : K.Mod ι) (A : K.Sub ι) (w : Y ≲ ball 0 := by within) : len Y (twist t Y ⊔ sub A) = t * exc (span Y) A := by
  rw [← fibreRank_sup_sub .., ← len_twist_eq_fibreRank _ pt.le, Hom.map_sup, twist_sub, len_sup_of_le le_sup_right]

theorem gens_smul (J : K.Mod Unit) (Y M : K.Mod ι) (a : Apart J Y := by sites) (b : Apart J M := by sites) :
    gens (J • Y) (J • M) = frk J * gens Y M :=
  tendsto_nhds_unique (tendsto_gens ..) <| ((tendsto_gens Y M).const_mul _).congr fun t => by
    rw [← smul_twist, ← smul_sup_eq, len_smul_right .., mul_div_assoc]

theorem exists_quotient (pt : 0 < t) (c : S.Countable) (l : N ≤ T ⊔ sub Z) (z : Z ≤ span T) (w : T ≲ ball 0 := by within) (n : Lies Sᶜ N := by sites)
    (oT : Lies Sᶜ T := by sites) (o : On Sᶜ Z := by sites) :
    ∃ A, On Sᶜ A ∧ Z ≤ A ∧ A ≤ span T ∧ twist t T ≤ N ⊔ sub A ∧ len N (twist t T ⊔ sub Z) ≤ t * exc (span T) A := by
  obtain ⟨X, a, b, r⟩ := exists_generators (twist t T) (N ⊔ sub Z)
  obtain ⟨V, s, v, h⟩ := Lies.exists_countable (S := Sᶜ) (X := (N ⊔ sub Z).prod T) (by sites)
  obtain ⟨U, u, dU, k⟩ := exists_lies_union V X
  obtain ⟨g, f, d⟩ := exists_copy v u c dU
  obtain ⟨h, h'⟩ := Lies.summands h
  replace a := (move g).mono a
  replace b := (move g).mono b
  rw [move_twist, Lies.fixed h' f] at a b
  rw [Hom.map_sup, Lies.fixed h f] at b
  have := Lies.copy k f
  refine ⟨Z ⊔ span (move g X), by sites, le_sup_left, sup_le z (by simpa using span.mono a),
    b.trans (by rw [Hom.map_sup, ← sup_assoc]; gcongr; exact span_le_iff.1 le_rfl), ?_⟩
  have h₁ := le_len_sup_twist T (N ⊔ sub Z) pt.le
  have h₂ := len_eq_of_le_left l (twist t T ⊔ sub Z)
  have h₃ : exc (span T) Z ≤ exc (span T) (Z ⊔ span (move g X)) + rk (span X) := by
    grw [excess_triangle₄ _ (Z ⊔ span (move g X)), excess_sup_le₂ Z, excess_le_rk₂ (span (move g X))]; simp
  rw [len_sup_of_le le_sup_right, len_sup_sub pt T, sup_comm (twist t T), ← sup_assoc, sup_comm (sub Z),
    len_sup_of_le (le_sup_of_le_left le_sup_right)] at h₂
  nlinarith

theorem le_len_smul {L J : K.Mod Unit} (pt : 0 < t) (c : S.Countable) (l : N ≤ T) (z : sub Z ≤ T) (v : T ≲ ball 0 ⊔ sub Z) (o : On Sᶜ Z) (w : L ≲ J)
    (a : Lies S L := by sites) (b : Lies S J := by sites)
    (n : Lies Sᶜ N := by sites) (oT : Lies Sᶜ T := by sites) : len (twist t L) J * len N (twist t T) ≤ t * len (L • N) (J • T) := by
  obtain ⟨s, e⟩ : ∃ s, T ⊓ ball s ⊔ sub Z = T := by
    obtain ⟨s, -, k⟩ := v.exists_pos
    exact ⟨-s, by rw [inf_sup_assoc_of_le _ z]; simpa using (twist (-s)).mono k⟩
  obtain ⟨A, _, k, -, onto, r⟩ := exists_quotient pt c (l.trans e.ge) (by simpa using span.mono z)
  have f : frk (T ⊔ sub A) = exc (span (T ⊓ ball s)) A := by
    rw [← fibreRank_sup_sub .., ← sup_of_le_right (sub_le_sub_iff_le.2 k), ← sup_assoc (T ⊓ _), e, sup_of_le_right (sub_le_sub_iff_le.2 k)]
  rw [← twist_sub t, ← Hom.map_sup, e, ← f] at r
  replace onto : twist t (T ⊔ sub A) ≤ N ⊔ sub A := by
    rw [← e, Hom.map_sup, Hom.map_sup, twist_sub, twist_sub]
    exact sup_le (sup_le onto (le_sup_of_le_right (sub_le_sub_iff_le.2 k))) le_sup_right
  have h : L • sub A ≤ J • (T ⊔ sub A) := by
    rw [smul_sup_eq, smul_sub_eq, smul_sub_eq]; exact le_sup_of_le_right (by grw [w.span_le])
  have : L • N ≲ J • T := w.smul l.within
  have le : J • T ≤ J • (T ⊔ sub A) := smul_le_right le_sup_left
  grw [r, mul_left_comm, ← len_smul_left .., twist_smul, ← smul_twist,
    len_mono_left ((smul_le_right (I := L) onto).trans_eq smul_sup_eq) _ ((this.trans_le le).sup h.within), len_sup_of_le h, len_mono_right _ le]
  exact len_nonneg _ _

theorem onto_step (pt : 0 < t) (w : X ≲ E ⊔ sub A) (h : twist t E ≤ E ⊓ sub A ⊔ sub Z) (v : E ≲ ball 0 := by within) :
    X ⊓ (E ⊔ sub Z) ≲ E ⊔ sub (A ⊓ Z) ∧ len (X ⊓ (E ⊔ sub Z)) (E ⊔ sub (A ⊓ Z)) ≤ len X (E ⊔ sub A) + t * exc (span E) Z := by
  set Y := sub A ⊓ (E ⊔ sub Z)
  have e : (E ⊔ sub A) ⊓ (E ⊔ sub Z) = E ⊔ Y := sup_inf_assoc_of_le _ le_sup_left
  have k : sub A ⊓ (twist t E ⊔ sub Z) ≤ E ⊔ sub (A ⊓ Z) := by
    grw [h, sup_right_idem, inf_comm, sup_inf_assoc_of_le _ inf_le_right, Hom.map_inf, inf_comm (sub Z), inf_le_left (a := E)]
  have y : Y ≲ E ⊔ sub (A ⊓ Z) := (within_twist t Y).trans_le (by simpa [Y] using k)
  have y' : X ⊓ (E ⊔ sub Z) ≲ E ⊔ sub (A ⊓ Z) := (w.inf_inf .rfl).trans (e ▸ le_sup_left.within.sup y)
  refine ⟨y', ?_⟩
  rw [len_eq_of_le_right (Y := E ⊔ sub A) _ (by gcongr; exact inf_le_left) y']
  refine add_le_add (len_mono_left inf_le_left _ w) ?_
  grw [len_mono_left (Y := E ⊔ Y) (e ▸ le_inf inf_le_right (inf_le_left.trans inf_le_right)) _ (le_sup_left.within.sup y), sup_comm E Y,
    len_sup_of_le le_sup_left, len_mono_right Y k (by simp only [Y]; within), inf_comm, len_inf_of_le inf_le_left, len_mono_left (inf_le_right : Y ≤ _) (twist t E ⊔ sub Z),
    len_sup_of_le le_sup_right, len_sup_sub pt E]

theorem rk_inf_eq_rk_sub_excess {Q : K.Sub ι} (l : A ≤ Q) (h : Q ≤ A ⊔ Z) : rk (A ⊓ Z) = rk A - exc Q Z := by
  have : Q ⊔ Z = A ⊔ Z := (sup_le h le_sup_right).antisymm (by gcongr)
  rw [exc, this]; linarith [rk_sup_add_inf A Z]

theorem excess_eq_sub (l : Z ≤ A) : exc A Z = rk A - rk Z := by rw [exc, sup_of_le_left l]

theorem mean_le_of {P : Type} {w : Weight P} [w.IsMean] {f : P → ℝ} {s : Set P} {a b e : ℝ} (p : w.prob sᶜ ≤ e) (h : ∀ y ∈ s, f y ≤ a) (z : 0 ≤ a)
    (k : ∀ y, f y ∈ Set.Icc 0 b) (z' : 0 ≤ b) : w f ≤ a + b * e := by
  refine (w.mono (g := fun y => a + b * sᶜ.indicator (fun _ => 1) y) (fun y => ?_) (.of_mem k)).trans ?_
  · by_cases m : y ∈ s
    · simp [m, h]
    · simp [m]; linarith [(k y).2]
  · simpa [Weight.prob] using mul_le_mul_of_nonneg_left p z'

theorem exists_best {P : Type} (w : Weight P) [w.IsMean] {N : P → K.Mod ι} (pt : 0 < t) (v : T ≲ E) (l : ∀ y, E ≤ N y) (b : T ≲ ball 0) {p : ℝ} (z : 0 ≤ p)
    (c : S.Countable) (oT : Lies S T) (o : ∀ y, Lies S (N y)) : ∃ M ≤ T, T ≲ M ∧ Lies S M ∧
      p * (w fun y => gens (twist t M) (N y)) ≤ rk (span T) ∧ ∀ B ≤ T, len B M ≤ p * w fun y => len B (N y ⊔ M) := by
  obtain ⟨s, ps, k⟩ := v.exists_pos
  have wN (y) : T ≲ N y := v.trans_le (l y)
  have bdd {M} (h : M ≤ T) {N' : P → _} (n : ∀ y, N y ≤ N' y) : Bdd fun y => len M (N' y) :=
    .of_mem fun y => ⟨len_nonneg _ _, len_mono h ((l y).trans (n y)) v⟩
  have split {M X} (h : M ⊔ X ≤ T) : (w fun y => len (M ⊔ X) (N y)) = (w fun y => len M (N y ⊔ X)) + w fun y => len X (N y) := by
    rw [← w.map_add]; congr! 2 with y; rw [len_sup_eq _ _ _ (h.trans_within (wN y)), sup_comm]
  have sm : Submodular (.Icc (twist s T) T) fun M => len T M + p * w fun y => len M (N y) := by
    refine .of_len (twist_le _ ps.le) (1 + p) (fun M m X x => ?_) fun M X m h x => ?_
    · have := w.mono (fun y => len_submodular_left M X _ ((sup_le m.2 x.2).trans_within (wN y)))
        ((bdd (sup_le m.2 x.2) fun _ => le_rfl).add (bdd (inf_le_left.trans m.2) fun _ => le_rfl)) ((bdd m.2 fun _ => le_rfl).add (bdd x.2 fun _ => le_rfl))
      rw [w.map_add, w.map_add] at this
      nlinarith [len_submodular_right T M X]
    have h₁ := split (sup_le x (h.trans x))
    have h₂ := len_eq_of_le_right T h
    have h₃ := w.nonneg (fun y => len_nonneg X (N y ⊔ M)) (bdd x fun _ => le_sup_left)
    have h₄ := w.mono (fun y => len_mono_right X (le_sup_right (a := N y) (b := M))) (bdd x fun _ => le_sup_left)
    rw [sup_of_le_left h] at h₁
    rw [inf_of_le_right x] at h₂
    simp only [Weight.const, Weight.IsMean.mass_eq, one_mul] at h₄
    rw [abs_le, h₁, h₂]; constructor <;> nlinarith
  have lies := sm.lies_leastMin c fun g f X m => ⟨⟨by simpa [Lies.fixed oT f] using (move g).mono m.1, by simpa [Lies.fixed oT f] using (move g).mono m.2⟩, by
    have e {A B : K.Mod ι} (w : A ≲ B) : len (move g A) (move g B) = len A B := len_move ..
    have h (y) : len (move g X) (N y) = len X (N y) := by rw [← e (m.2.trans_within (wN y)), Lies.fixed (o y) f]
    simp only [← e (show T ≲ X by within), h, Lies.fixed oT f, le_rfl]⟩
  obtain ⟨m, best⟩ := sm.least
  generalize leastMin (.Icc (twist s T) T) _ = M at *
  refine ⟨M, m.2, by within, lies, ?_, fun B h => ?_⟩
  · have le := twist_le M pt.le
    have h₁ := best (Y := twist t M ⊔ twist s T) ⟨le_sup_right, (sup_le le m.1).trans m.2⟩
    have h₂ := split (sup_le m.2 (le.trans m.2))
    have h₃ := len_triangle T M (twist t M ⊔ twist s T)
    grw [len_mono_right M (le_sup_left (a := twist t M)), len_twist_self M pt.le, span.mono m.2] at h₃
    simp only [fun y => len_sup_of_le (Y := twist t M) (k.trans (l y)), sup_of_le_left le] at h₁ h₂
    have := w.mono (fun y => le_len_sup_twist M (N y) pt.le) (by fun_prop) (bdd m.2 fun _ => le_sup_left)
    rw [w.const_mul] at this
    nlinarith
  have h₁ := best (Y := B ⊔ M) ⟨le_sup_of_le_right m.1, sup_le h m.2⟩
  simp only [split (sup_le h m.2)] at h₁
  linarith [len_eq_of_le_left h M]

end SteinbergForms.Pure
