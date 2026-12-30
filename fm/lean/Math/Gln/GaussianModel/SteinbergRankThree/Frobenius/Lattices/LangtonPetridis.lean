import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.SmallRankInclusions
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Minimisers
import Gln.GaussianModel.MaassForms.Variety.Hull.Minimiser

namespace SteinbergRankThree.Frobenius.Langton
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable {L Ω : Lin} [Tensor L] [ValuedField L] [Tensor Ω] [ValuedField Ω] {S T : Set Site} {B F G X Y : L.Mod Unit} {N N' A A' M D : L.Sub Unit} {s t : ℝ}

theorem sup_inf_sub (x : Apart X (sub M) := by sites) (y : Apart Y (sub M) := by sites) : (X ⊔ Y) ⊓ sub M = X ⊓ sub M ⊔ Y ⊓ sub M := by
  rw [← mul_lat, sup_mul_eq, mul_lat, mul_lat]

theorem len_floor (N A : L.Sub Unit) (p : 0 ≤ t) : len (lat N) (twist t (lat N) ⊔ sub A) = t * exc N A := by
  simpa [len_sup_of_le] using len_twist_eq_freeRk (lat N ⊔ sub A) p

theorem gens_mul_target (S : Set Site) (x : Lies S X) (y : Lies S Y) (a : On S A) (n' : On Sᶜ N') (a' : On Sᶜ A') :
    gens (X ⊓ sub N') (Y ⊓ sub N' ⊔ sub (A ⊔ A')) = exc N' A' * gens X (Y ⊔ sub A) := by
  refine tendsto_nhds_unique (tendsto_gens ..) (((tendsto_gens ..).const_mul _).congr fun t => ?_)
  have := len_mul_target (lat N') A' X (Y ⊔ twist t X) A
  rw [mul_comm _ X, mul_comm (lat N'), mul_lat, mul_lat, sup_inf_sub, lat_sup_sub] at this
  rw [← mul_div_assoc, sup_right_comm, ← this, sup_right_comm, sup_comm A']; simp

theorem exists_minimum {M : L.Mod Unit} (cS : S.Countable) (cT : T.Countable) (d : Disjoint S T) (l : F ≤ M) (w : M ≲ F) (hF : Lies S F) (hM : Lies S M)
    (f : L.Mod Unit → ℝ) (cont : ContinuousOn f (.Icc F M)) (nonneg : ∀ Y, 0 ≤ f Y)
    (sub : ∀ X ∈ Set.Icc F M, ∀ Y ∈ Set.Icc F M, Lies Tᶜ X → Lies Tᶜ Y → f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y)
    (inv : ∀ g : Equiv.Perm Site, (∀ s ∈ S ∪ T, g s = s) → ∀ Y, f (move g Y) = f Y) :
    ∃ B ∈ Set.Icc F M, Lies S B ∧ ∀ Y ∈ Set.Icc F M, Lies Tᶜ Y → f B ≤ f Y := by
  have h : ValuedField.Submodular {Y | Y ∈ Set.Icc F M ∧ Lies Tᶜ Y} f :=
    ⟨⟨F, ⟨le_rfl, l⟩, by sites⟩, ⟨M, F, w, fun _ h => h.1⟩, fun a b => ⟨⟨le_sup_of_le_left a.1.1, sup_le a.1.2 b.1.2⟩, Class.sup _ a.2 b.2⟩,
      fun a b => ⟨⟨le_inf a.1.1 b.1.1, inf_le_of_left_le a.1.2⟩, Class.inf _ a.2 b.2⟩, fun a b => sub _ a.1 _ b.1 a.2 b.2, fun c => by
        convert (cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := c))).inter (Lies.closed Tᶜ) using 1
        exact Set.ext fun _ => and_right_comm, 0, fun Y _ => nonneg Y⟩
  have a := h.lies_leastMin (cS.union cT) fun g k Y ⟨y, o⟩ => by
    have n (Y : L.Mod Unit) (h : Lies S Y) : move g Y = Y := Lies.fixed (Lies.inl h) k
    refine ⟨⟨⟨?_, ?_⟩, Lies.mono (Lies.image o g) ?_⟩, (inv g k Y).le⟩
    · rw [← n F hF]; exact move_le_move_iff.2 y.1
    · rw [← n M hM]; exact move_le_move_iff.2 y.2
    · rintro _ ⟨s, o, rfl⟩ m
      exact o (g.injective (k _ (.inr m)) ▸ m)
  exact ⟨_, h.least.mem.1, by sites [h.least.mem.2], fun Y y o => h.least.le ⟨y, o⟩⟩

theorem exists_stable {σ : SitedFieldEmbedding L Ω} (h : IsScalingEmbedding σ 1) {α : Type} [Fintype α] (w : α → ℝ) (Q R : α → Ω.Sub Unit) (cS : S.Countable) (cT : T.Countable)
    (d : Disjoint S T) (n : On S N) (p : 0 ≤ t) (w0 : ∀ a, 0 ≤ w a) (q : ∀ a, On T (Q a)) (r : ∀ a, On (S ∪ T) (R a)) :
    ∃ B ∈ Set.Icc (twist t (lat N)) (lat N), Lies S B ∧
      len (lat N) B + ∑ a, w a * len (h.mod B ⊓ sub (Q a)) (h.mod (twist t (lat N)) ⊓ sub (Q a) ⊔ sub (R a)) ≤ t * ∑ a, w a * exc (σ N ⊓ Q a) (R a) ∧ ∀ a Y, Lies Tᶜ Y →
      w a * gens (h.mod B ⊓ sub (Q a)) (h.mod Y ⊓ sub (Q a) ⊔ (h.mod (twist t (lat N)) ⊓ sub (Q a) ⊔ sub (R a))) ≤ gens B Y := by
  set F := twist t (lat N) with eF
  let φ (a Y) := h.mod Y ⊓ sub (Q a)
  let V (a) := φ a F ⊔ sub (R a)
  have hF : Lies S F := by simpa [F]
  have wF : lat N ≲ F := within_twist ..
  have mono (a) {X Y} (l : X ≤ Y) : φ a X ≤ φ a Y := inf_le_inf_right _ (h.mod_le_iff.2 l)
  have wi (a) {Y} (l : Y ≤ lat N) : φ a Y ≲ V a := ((h.mod_within_iff.2 (l.trans_within wF)).inf_inf .rfl).trans_le le_sup_left
  have sup (a) {X Y} (x : Lies Tᶜ X) (y : Lies Tᶜ Y) : φ a (X ⊔ Y) = φ a X ⊔ φ a Y := by
    rw [← h.lies_mod] at x y
    have := q a
    simp only [φ, Hom.map_sup]; rw [sup_inf_sub]
  obtain ⟨B, b, o, min⟩ := exists_minimum cS cT d (twist_le _ p) wF hF (lies_lat.2 n) (fun Y => len (lat N) Y + ∑ a, w a * len (φ a Y) (V a))
    (by
      have c : Continuous fun Y : L.Mod Unit => h.mod Y := Isometry.continuous fun X Y => by
        have e (X Y : L.Mod Unit) : extendedLength (h.mod X) (h.mod Y) = extendedLength X Y := by
          unfold extendedLength; by_cases w : X ≲ Y
          · rw [ite_eq_left w, ite_eq_left (h.mod_within_iff.2 w), h.len_mod X Y w, div_one]
          · rw [ite_eq_right w, ite_eq_right (mt h.mod_within_iff.1 w)]
        simp only [edist_eq_elen_add_elen, e]
      exact (continuousOn_len continuousOn_const continuousOn_id fun Y y => wF.trans_le y.1).add (continuousOn_finsetSum _ fun a _ =>
        continuousOn_const.mul (continuousOn_len (c.inf continuous_const).continuousOn continuousOn_const fun Y y => wi a y.2)))
    (fun Y => add_nonneg (len_nonneg ..) (Finset.sum_nonneg fun a _ => mul_nonneg (w0 a) (len_nonneg ..)))
    (fun X x Y y o o' => by
      rw [add_add_add_comm, add_add_add_comm (len _ X), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine add_le_add (len_submodular_right _ _ _ (wF.trans_le (le_inf x.1 y.1))) (Finset.sum_le_sum fun a _ => ?_)
      rw [← mul_add, ← mul_add, sup a o o', show φ a (X ⊓ Y) = φ a X ⊓ φ a Y by simp only [φ, Hom.map_inf]; exact inf_inf_distrib_right ..]
      exact mul_le_mul_of_nonneg_left (len_submodular_left _ _ _ ((wi a x.2).sup (wi a y.2))) (w0 a))
    (fun g k Y => by
      have e := On.fixed (On.inl n) k
      rw [← len_move g _ Y, move_lat, e]; congr! 3 with a
      rw [← len_move g (φ a Y)]; simp [φ, V, F, On.fixed (r a) k, On.fixed (On.inr (q a)) k, On.fixed (On.inl (σ.on n)) k])
  refine ⟨B, b, o, ?_, fun a Y y => ?_⟩
  · refine (min _ ⟨twist_le _ p, le_rfl⟩ (by sites)).trans_eq ?_
    rw [len_self, zero_add, Finset.mul_sum]; congr! 1 with a
    rw [mul_left_comm, ← len_floor _ _ p]; simp [φ, V, F, ← lat_inf_sub]
  refine le_of_tendsto_of_tendsto ((tendsto_gens ..).const_mul _) (tendsto_gens B Y) (eventually_mem_nhdsWithin.mono fun s (s0 : 0 < s) => ?_)
  simp only [← mul_div_assoc]; gcongr ?_ / _
  have l : Y ⊓ B ⊔ twist s B ⊔ F ≤ B := sup_le (sup_le inf_le_right (twist_le _ s0.le)) b.1
  have k := min _ ⟨le_sup_right, l.trans b.2⟩ (by sites)
  rw [← len_add l b.2 (wF.trans_le le_sup_right)] at k
  simp only [fun a => len_eq_of_le_left (mono a l) (V a) (wi a b.2), mul_add, Finset.sum_add_distrib] at k
  have one := Finset.single_le_sum (f := fun a => w a * len (φ a B) (φ a (Y ⊓ B ⊔ twist s B ⊔ F) ⊔ V a))
    (fun a _ => mul_nonneg (w0 a) (len_nonneg ..)) (Finset.mem_univ a)
  have u := len_mono_right B (le_sup_left (a := Y ⊓ B ⊔ twist s B) (b := F))
  have v : len (φ a B) (φ a Y ⊔ V a ⊔ twist s (φ a B)) ≤ len (φ a B) (φ a (Y ⊓ B ⊔ twist s B ⊔ F) ⊔ V a) := by
    refine len_mono_right _ ?_ ((wi a b.2).trans_le le_sup_right)
    rw [sup a (by sites) (by sites), sup a (by sites) (by sites), show φ a (twist s B) = twist s (φ a B) by simp [φ]]
    have := mono a (inf_le_left (a := Y) (b := B)); have : φ a F ≤ V a := le_sup_left
    order
  rw [len_inf_sup_twist _ _ s0.le] at u
  exact (mul_le_mul_of_nonneg_left v (w0 a)).trans (by linarith)

theorem floor_deep (b : B ∈ Set.Icc (twist t (lat N)) (lat N)) (p : 0 ≤ t) (l : s ≤ t) (A : L.Sub Unit) :
    (t - s) * gens (twist t (lat N)) (twist s B ⊔ sub A) + len B (twist t (lat N) ⊔ sub A) ≤ t * exc N A := by
  have a := mul_gens_le_len (lat N) (B ⊔ sub A) (sub_nonneg.2 l)
  rw [← gens_twist s, twist_twist, add_sub_cancel, Hom.map_sup, twist_sub] at a
  rw [← len_floor N A p, len_eq_of_le_left b.2 _, ← sup_assoc, sup_eq_left.2 b.1]; linarith

theorem gens_spectator {w : ℝ} (c : (S ∪ T).Countable) (d : Disjoint S T) (b : Lies S B) (l : B ≤ lat N) (m : On T M) (g : Lies (S ∪ T) G) (w0 : 0 ≤ w)
    (h : ∀ Y, Lies Tᶜ Y → w * gens (B ⊓ sub M) (Y ⊓ sub M ⊔ G) ≤ gens B Y) (n' : On (S ∪ T)ᶜ N') (o : On Tᶜ D) (le : D ≤ N') :
    w * gens (B ⊓ sub (N' ⊓ M)) (B ⊓ sub (N' ⊓ M) ⊓ sub D ⊔ G ⊓ sub N') ≤ exc (N ⊓ N') D := by
  obtain ⟨C, oC, top, dis⟩ := exists_integral_compl_off le_top c n' (by sites)
  have split (Y : L.Mod Unit) (y : Lies (S ∪ T) Y) : Y ⊓ sub N' ⊔ Y ⊓ sub C = Y := by
    rw [← mul_lat, ← mul_lat, ← mul_sup_eq, ← lat_sup (red_sup_of_disjoint' dis), top]; simp
  have bot : sub C ⊓ sub N' = ⊥ := by
    rw [← Hom.map_inf, sub_eq_bot, ← red_eq_bot]; exact bot_unique (dis (by gcongr; simp) (by gcongr; simp))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ w0) ((h (B ⊓ sub D ⊔ B ⊓ sub C) (by sites)).trans ?_)
  · rw [← lack_eq_gens (B ⊓ sub M) _]
    refine (gens_le_lack le_rfl _).trans (le_trans (lack_mono (by rw [Hom.map_inf]; order) ?_) (lack_inf_right _ _ (sub N')))
    have k : B ⊓ sub (N' ⊓ M) ⊓ sub D ⊔ G ⊓ sub N' ≤ sub N' := by rw [Hom.map_inf]; order
    refine le_trans (inf_le_inf_right _ ?_) ((sup_inf_assoc_of_le (sub C) k).trans (by rw [bot, sup_bot_eq])).le
    have := split G g; have := sub_le_sub_iff_le.2 le
    rw [sup_inf_sub, Hom.map_inf]; order
  · grw [gens_le_lack (split B (by sites)).ge, lack_sup_right, lack_mono le_rfl (inf_le_inf_right (sub D) (inf_le_left (b := sub N'))), lack_inf,
      lack_le_excess_span, l]; simp

theorem lack_deep {R J : L.Sub Unit} (d : Disjoint S T) (f : Lies S F) (w : F ≲ ball 0) (b : Lies S B) (a : On S A) (m : On T M) (j : On T J) (r : On (S ∪ T) R)
    (n' : On (S ∪ T)ᶜ N') (a' : On (S ∪ T)ᶜ A') : lack ((F ⊓ sub M ⊔ sub R) ⊓ sub N') (B ⊓ sub (N' ⊓ M) ⊔ sub (A ⊔ (A' ⊔ J))) ≤
      exc N' A' * (exc M J * gens F (B ⊔ sub A) + exc R (A ⊔ J)) := by
  rw [sup_inf_sub, mul_add]
  refine (lack_sup_le ..).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [inf_assoc, ← Hom.map_inf, inf_comm M, lack_eq_gens _ _ ((inf_le_left.trans_within w).trans_le le_sup_right),
      gens_mul_target S f b a (by sites) (by sites), Maass.excess_inf_sup_of_on_compl₂ n' a' (by sites) (by sites), mul_assoc]
  · rw [← Maass.excess_inf_sup_of_on_compl₂ n' a' (by sites) (by sites), ← lack_sub, ← Hom.map_inf, inf_comm, sup_left_comm A']
    exact lack_mono le_rfl le_sup_right

end SteinbergRankThree.Frobenius.Langton
