import Gln.GaussianModel.Foundations.Nullstellensatz.RoughLabels.Limit
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Set Filter Topology Metric MeasureTheory

set_option linter.unusedSectionVars false

variable {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Sited (K i)] {L Ω : Lin} [Sited Ω] {T U : Type*}
  {Λ : SitedUltraproduct 𝒰 K Ω} {ε δ : ℝ} {R S : Set Site} {A B : I → Set Site}

theorem Rough.exists_room (c : S.Countable) (r : R.Countable) : ∃ S' : Set Site, S'.Countable ∧ Disjoint R S' ∧
    ∀ T : Set Site, T.Countable → ∃ π : Equiv.Perm Site, (∀ s ∈ S, π s = s) ∧ π '' T ⊆ S ∪ S' := by
  classical
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ (c.union r)
  refine ⟨range u, countable_range u, by grind, fun T t => ?_⟩
  obtain ⟨e, i⟩ := countable_iff_exists_injOn.1 t
  obtain ⟨π, h⟩ := Site.exists_extend (c.union t) (f := fun s => if s ∈ S then s else u (e s)) fun a x b y => by
    have := @i a; have := @inj (e a) (e b); grind
  exact ⟨π, by grind, by grind⟩

def Rough.ofLabel [Ranked L] [MeasurableSpace T] (u : Label L T) (f : SimpleFunc T T) : Rough L T := ⟨f.range, fun t => u (f ⁻¹' {t})⟩

@[simp] theorem Rough.ofLabel_apply [Ranked L] [MeasurableSpace T] (u : Label L T) (f : SimpleFunc T T) (V) : ofLabel u f V = u (f ⁻¹' V) := by
  classical
  have k (s : Finset T) : s.sup (fun t => u (f ⁻¹' {t})) = u (f ⁻¹' s) := by
    induction s using Finset.induction with
    | empty => simp
    | insert t s _ ih => rw [Finset.sup_insert, ih, Finset.coe_insert, ← u.union (f.measurableSet_preimage _) (f.measurableSet_preimage _)]; rfl
  exact (k _).trans (congrArg _ (by ext; simp [ofLabel]))

theorem Rough.errorLe_ofLabel [Ranked L] [MeasurableSpace T] (u : Label L T) (f : SimpleFunc T T) : (ofLabel u f).ErrorLe 0 := by
  refine ⟨?_, by simp [← event_univ]⟩
  simp only [ofLabel, u.rk_eq (f.measurableSet_preimage _)]
  rw [sum_measureReal_preimage_singleton _ fun _ _ => f.measurableSet_preimage _]; simp

namespace SitedUltraproduct

variable (Λ) in
def lying (A : I → Set Site) : Class Ω :=
  Λ.image ⟨fun X => ∀ i, On (A i) (X i), fun _ => Class.top _, fun h k i => Class.inf _ (h i) (k i), fun h i => Class.map _ (h i),
    fun h i => Class.comap _ (h i)⟩

theorem lying_lim {X : ∀ i, (K i).Sub ι} (s : Families.supported K X) (h : ∀ i, On (A i) (X i)) : Λ.lying A (Λ.lim X) := ⟨X, s, h, rfl⟩

structure Lifts (Λ : SitedUltraproduct 𝒰 K Ω) (v : ∀ i, Rough (K i) T) (w : Rough Ω T) : Prop where
  values (i) : (v i).values = w.values
  supported (t) : Families.supported K fun i => (v i).part t
  lim (t) : Λ.lim (fun i => (v i).part t) = w.part t

theorem exists_lifts (w : Rough Ω T) (h : ∀ t, Λ.lying A (w.part t)) : ∃ v, Λ.Lifts v w ∧ ∀ i t, On (A i) ((v i).part t) := by
  choose X s o e using h
  exact ⟨fun i => ⟨w.values, (X · i)⟩, ⟨fun _ => rfl, s, e⟩, fun i t => o t i⟩

namespace Lifts
variable {v : ∀ i, Rough (K i) T} {w : Rough Ω T}

theorem event (h : Λ.Lifts v w) (V) : Families.supported K (v · V) ∧ Λ.lim (v · V) = w V := by
  simp only [Rough.event, h.values]
  exact ⟨Families.finsetSup _ fun t _ => h.supported t, by rw [Λ.lim_finsetSup fun t _ => h.supported t]; simp only [h.lim]⟩

theorem prod (h : Λ.Lifts v w) {v' : ∀ i, Rough (K i) U} {w'} (h' : Λ.Lifts v' w') : Λ.Lifts (fun i => (v i).prod (v' i)) (w.prod w') :=
  ⟨by simp [h.values, h'.values], fun _ => Families.inf _ (h.supported _) (h'.supported _), by simp [h.supported, h'.supported, h.lim, h'.lim]⟩

theorem copy [Λ.Termwise] (h : Λ.Lifts v w) (g) : Λ.Lifts (fun i => (v i).image (perm g)) (w.image (perm g)) :=
  ⟨h.values, fun t => Families.perm_mem _ g (h.supported t), by simp [h.supported, h.lim]⟩

theorem tendsto_rk (h : Λ.Lifts v w) (V) : Tendsto (fun i => rk (v i V)) 𝒰 (𝓝 (rk (w V))) := (h.event V).2 ▸ Λ.tendsto_rk (h.event V).1

theorem errorLe (h : Λ.Lifts v w) (e : w.ErrorLe δ) (l : δ < ε) : ∀ᶠ i in 𝒰, (v i).ErrorLe ε := by
  refine .and ?_ ?_
  · simp only [h.values]
    exact (tendsto_finsetSum _ fun t _ => Λ.tendsto_rk (h.supported t)).eventually_le_const (by simp only [h.lim]; linarith [e.1])
  · simpa only [Rough.event_univ] using (h.tendsto_rk univ).eventually_const_le (u := 1 - ε) (by rw [w.event_univ]; linarith [e.2])

end Lifts

variable [∀ i, Complete (K i)]

private theorem supported_nearestOn {X : ∀ i, (K i).Sub ι} (s : Families.supported K X) : Families.supported K fun i => nearestOn (A i) (X i) :=
  s.imp fun _ h => ⟨h.1, fun i => On.mono (nearestOn_on_inter (h.2 i) _) inter_subset_right⟩

theorem closed_lying : (Λ.lying A).Closed := fun ι _ => isClosed_of_closure_subset fun Y m => by
  obtain ⟨X, s, rfl⟩ := Λ.surjective Y
  refine ⟨_, supported_nearestOn s, fun i => nearestOn_on (A i) _, (eq_of_forall_dist_le fun ε p => ?_).symm⟩
  obtain ⟨_, ⟨Z, z, o, rfl⟩, l⟩ := Metric.mem_closure_iff.1 m ε p
  exact (le_of_tendsto_of_tendsto' (Λ.tendsto_dist s (supported_nearestOn s)) (Λ.tendsto_dist s z) fun i =>
    dist_nearestOn (on_univ _) (o i) inter_subset_left).trans l.le

theorem lying_inter {C : I → Set Site} {Y : Ω.Sub ι} (a : Λ.lying A Y) (b : Λ.lying B Y) (l : ∀ i, A i ∩ B i ⊆ C i) : Λ.lying C Y := by
  obtain ⟨X, s, o, rfl⟩ := b; obtain ⟨Z, z, o', e⟩ := a
  exact ⟨_, supported_nearestOn s, fun i => nearestOn_on (C i) _, ((Λ.lim_eq_iff s (supported_nearestOn s)).2
    (squeeze_zero (fun _ => dist_nonneg) (fun i => dist_nearestOn (o i) (o' i) (l i)) ((Λ.lim_eq_iff s z).1 e.symm))).symm⟩

theorem lying_of_on [Λ.Termwise] {Y : Ω.Sub ι} (o : On S Y) : Λ.lying (fun _ => S) Y := by
  obtain ⟨R, l, r, o⟩ := On.exists_countable o
  obtain ⟨X, s, rfl⟩ := Λ.surjective Y
  have ⟨T, c, t⟩ := s
  obtain ⟨g, f, d⟩ := exists_copy r (c.mono (sdiff_subset (t := R))) c disjoint_sdiff_right
  refine lying_inter (B := fun _ => g '' T) (lying_lim s t)
    ⟨_, Families.perm_mem _ g s, fun i => On.image (t i) g, (Λ.lim_perm g s).trans (On.fixed o f)⟩ ?_
  rintro _ _ ⟨a, x, b, rfl⟩
  have := by_contra fun n => disjoint_left.1 d a ⟨x, ⟨b, n⟩, rfl⟩
  exact (f x this).symm ▸ l this

variable (Λ) in
theorem exists_true_labels [Λ.Termwise] [Finite T] [MeasurableSpace T] [DiscreteMeasurableSpace T] (k : ∀ i (X : (K i).Sub Unit), ∃ C, IsCompl X C)
    (u : Label Ω T) (c : S.Countable) (o : u.In (On S)) (r : R.Countable) : ∃ (v : ∀ i, Label (K i) T) (S' : Set Site),
      S'.Countable ∧ Disjoint R S' ∧ (∀ i, (v i).In (On (S ∪ S'))) ∧ ∀ V, Λ.lim (v · V) = u V := by
  classical
  have := Fintype.ofFinite T
  obtain ⟨t₀⟩ := u.nonempty
  let f : SimpleFunc T T := .ofFinite id
  obtain ⟨x, lift, ox⟩ := exists_lifts (Λ := Λ) (Rough.ofLabel u f) fun _ => lying_of_on (o _)
  obtain ⟨S', c', d, room⟩ := Rough.exists_room c r
  have val i : (x i).values = .univ := (lift.values i).trans (Finset.eq_univ_of_forall f.mem_range_self)
  have key i : ∃ v : Label (K i) T, v.In (On (S ∪ S')) ∧ ∀ V, exc (v V) (x i V) ≤ 1 - rk (x i univ) := by
    have direct (s : Finset T) : ∃ Y ≤ (x i).part, s.sup Y = s.sup (x i).part ∧ ∑ t ∈ s, rk (Y t) = rk (s.sup Y) := by
      induction s using Finset.induction with
      | empty => exact ⟨_, le_rfl, by simp [rk_bot]⟩
      | insert t s n ih =>
        obtain ⟨Y, l, a, b⟩ := ih
        obtain ⟨C, h⟩ := k i ((x i).part t ⊓ s.sup Y)
        have e a (m : a ∈ s) : Function.update Y t (C ⊓ (x i).part t) a = Y a := Function.update_of_ne (by grind) ..
        refine ⟨Function.update Y t (C ⊓ (x i).part t), update_le_iff.2 ⟨inf_le_right, fun a _ => l a⟩, ?_⟩
        simp only [Finset.sup_insert, Finset.sum_insert n, Finset.sup_congr rfl e, Function.update_self, ← a]
        rw [Finset.sum_congr rfl fun a m => congrArg rk (e a m), b, ← rk_sup_add_inf, inf_assoc, h.symm.inf_eq_bot]
        refine ⟨le_antisymm (sup_le_sup_right inf_le_right _) (sup_le ?_ le_sup_right), by simp⟩
        have := sup_inf_assoc_of_le C (inf_le_left (a := (x i).part t) (b := s.sup Y))
        rw [h.sup_eq_top, top_inf_eq] at this
        exact this.le.trans (sup_le (le_sup_of_le_right inf_le_right) le_sup_left)
    obtain ⟨Y, l, a, b⟩ := direct .univ
    obtain ⟨C, h⟩ := k i (Finset.univ.sup Y)
    have rC := rk_sup_add_inf (Finset.univ.sup Y) C
    simp only [h.sup_eq_top, h.inf_eq_bot, rk_top, Nat.card_unique, rk_bot, Nat.cast_one, add_zero] at rC
    obtain ⟨v, e⟩ := Label.exists_of_finite (Y ⊔ fun t => if t = t₀ then C else ⊥)
      (by rw [Finset.sup_sup, ← top_le_iff, ← h.sup_eq_top]; gcongr; exact Finset.le_sup_of_le (Finset.mem_univ t₀) (by simp)) (by
        rw [rC, ← b, ← Fintype.sum_ite_eq' t₀ fun _ => rk C, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t m => ?_
        have := rk_sup_add_inf (Y t) C
        rw [(h.disjoint.mono_left (Finset.le_sup m)).eq_bot, rk_bot] at this
        by_cases e : t = t₀ <;> simp_all)
    obtain ⟨B, n, ov⟩ := v.exists_on
    obtain ⟨π, fix, sub⟩ := room B n
    refine ⟨v.image (perm π), (ov.copy π).subset sub, fun V => ?_⟩
    have : v V ≤ x i V ⊔ C := by
      refine V.toFinite.induction_on_subset (motive := fun W _ => v W ≤ x i V ⊔ C) V (by simp) fun {t W} m _ _ ih => ?_
      rw [insert_eq, v.union .of_discrete .of_discrete, e]
      exact sup_le (sup_le_sup ((l t).trans ((x i).le (by simp [val]) m)) (by dsimp only; split <;> simp)) ih
    rw [← On.fixed ((x i).mem (fun t _ => ox i t) V) fix, Label.image_apply, Emb.excess_hom_eq, Rough.event_univ, val, ← a]
    linarith [excess_mono₃ this (le_refl (x i V)), excess_sup_le₂ (x i V) C (x i V), excess_self₃ (x i V), excess_le_rk₂ C (x i V)]
  choose v ov near using key
  have s V : Families.supported K (v · V) := ⟨_, c.union c', (ov · V)⟩
  have le V : Λ.lim (v · V) ≤ u V := ((Λ.lim_le_iff (s V) (lift.event V).1).2 (squeeze_zero (by simp) (near · V)
    (by simpa using (lift.tendsto_rk univ).const_sub 1))).trans ((lift.event V).2.trans (Rough.ofLabel_apply ..)).le
  refine ⟨v, S', c', d, ov, fun V => eq_of_le_of_inf_le_of_le_sup (z := u Vᶜ) (le V) (by simp [(u.isCompl (V := V) .of_discrete).inf_eq_bot])
    (le_trans ?_ (sup_le_sup_left (le _) _))⟩
  simp [← Λ.lim_sup (s _) (s _), (Label.isCompl (V := V) _ .of_discrete).sup_eq_top]

variable [MetricSpace T] [MeasurableSpace T] [BorelSpace T] [CompactSpace T] {u : Label Ω T}

theorem Lifts.tends {v f} (h : Λ.Lifts v (Rough.ofLabel u f)) : Λ.Tends (v ·) (u.map f f.measurable) :=
  ⟨fun V => (h.event V).1, fun _ => Rough.unions _, by simp [(h.event _).2], fun c => by simp [(h.event _).2, c.measurableSet]⟩

variable [Unbounded (𝒰 : Filter I)]

theorem exists_rough_with (m : u.In (Λ.lying A)) (c : (⋃ i, A i).Countable) (p : ℝ → ∀ i, Rough (K i) T → Prop)
    (mono : ∀ {δ ε i v}, p δ i v → δ ≤ ε → p ε i v) (h : ∀ δ > 0, ∃ η > 0, ∀ f : SimpleFunc T T, (∀ t, dist (f t) t ≤ η) →
      ∀ v, Λ.Lifts v (.ofLabel u f) → (∀ i t, On (A i) ((v i).part t)) → ∀ᶠ i in 𝒰, p δ i (v i)) :
    ∃ v : ∀ i, Rough (K i) T, Λ.Tends (v ·) u ∧ (∀ i t, On (A i) ((v i).part t)) ∧ ∀ δ > 0, ∀ᶠ i in 𝒰, p δ i (v i) := by
  have := u.nonempty
  have pos (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  choose f near using fun n => exists_rounding T (pos n)
  choose v l o using fun n => exists_lifts (Λ := Λ) (Rough.ofLabel u (f n)) fun _ => m _
  have w n := within_round u (f n).measurable (near n)
  have (i : I) : Nonempty {a : Rough (K i) T // ∀ t, On (A i) (a.part t)} := ⟨_, o 0 i⟩
  obtain ⟨a, k⟩ := exists_diagonal (l := (𝒰 : Filter I)) (A := fun i => {a : Rough (K i) T // ∀ t, On (A i) (a.part t)})
    (p := fun (n : ℕ) i a => Within (2 * (1 / (n + 1))) a.1 (v n i) ∧ p (1 / (n + 1)) i a) fun s => by
      have k n : ∀ᶠ m in atTop, ∀ᶠ i in 𝒰, Within (2 * (1 / ((n : ℕ) + 1))) (v m i) (v n i) ∧ p (1 / (n + 1)) i (v m i) := by
        obtain ⟨η, q, h⟩ := h _ (pos n)
        filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const q,
          tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (pos n)] with m a b
        exact ((l m).tends.eventually_within (l n).tends ((w m).trans (w n).symm (unions_label _) (unions_label _)) (by linarith)).and
          (h _ (fun t => (near m t).trans a) _ (l m) (o m))
      obtain ⟨m, k⟩ := (s.eventually_all.2 fun n _ => k n).exists
      exact (s.eventually_all.2 k).mono fun i k => ⟨⟨_, o m i⟩, k⟩
  refine ⟨(a ·), .of_approx (fun V => ⟨_, c, fun i => Rough.mem _ (fun t _ => On.mono ((a i).2 t) (subset_iUnion A i)) V⟩) (fun _ => Rough.unions _)
    fun ε q => ?_, fun i => (a i).2, fun δ q => let ⟨n, l⟩ := exists_nat_one_div_lt q; (k n).mono fun _ k => mono k.2 l.le⟩
  obtain ⟨n, lt⟩ := exists_nat_one_div_lt (half_pos q)
  exact ⟨_, _, (l n).tends, (w n).mono (unions_label _) (unions_label _) (by linarith),
    (k n).mono fun i k => k.1.mono (Rough.unions _) (Rough.unions _) (by linarith)⟩

theorem exists_rough (m : u.In (Λ.lying A)) (c : (⋃ i, A i).Countable) :
    ∃ v : ∀ i, Rough (K i) T, Λ.Tends (v ·) u ∧ (∀ i t, On (A i) ((v i).part t)) ∧ ∀ δ > 0, ∀ᶠ i in 𝒰, (v i).ErrorLe δ :=
  exists_rough_with m c (fun δ _ v => v.ErrorLe δ) .mono fun _ p => ⟨1, one_pos, fun _ _ _ l _ => l.errorLe (Rough.errorLe_ofLabel ..) p⟩

end SitedUltraproduct
end GaussianFoundations.Nullstellensatz
