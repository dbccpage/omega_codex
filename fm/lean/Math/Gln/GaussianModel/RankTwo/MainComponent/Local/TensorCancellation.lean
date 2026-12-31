import Gln.GaussianModel.RankTwo.MainComponent.Local.Main
import Gln.GaussianModel.RankTwo.MainComponent.Basic.Multiplication
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.AuxiliaryLattice

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Scale Run

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {N : Fam K P I} {a b k : ℝ}

theorem exists_cancel {S : Set Site} {E : K.Sub Unit} {D Y : K.Mod Unit} (p : 0 < rk E) (c : S.Countable) (e : On Sᶜ E) (d : Lies S D) (l : Y ≤ lat E * D) :
    ∃ Y' ≤ D, ∃ T : Set Site, T.Countable ∧ ∀ (U : Set Site) (Z), U.Countable → Disjoint U T → Lies (S ∪ U) Z → D ≲ Z → len Y Z = rk E * len Y' Z := by
  obtain ⟨T, t, y⟩ := exists_lies (Y.prod (sub E))
  have := lies_sub.1 (Lies.summands y).2
  obtain ⟨x, i, n⟩ := Site.exists_new ℕ (c.union t)
  have c' := Set.countable_range x
  replace n : Disjoint (Set.range x) (S ∪ T) := Set.disjoint_left.2 (Set.forall_mem_range.2 n)
  obtain ⟨s⟩ := nonempty_spectator (Z := lat E) (by rw [← lat_bot, Ne, lat_inj]; rintro rfl; simp at p) (c.union c') ((c.union c').union t)
  obtain ⟨T', n', t', y'⟩ := Lies.exists_countable (s.off (X := Y) Set.subset_union_right (by sites))
  refine ⟨_, (s.mono l).trans (s.cancel (Lies.inl d)).le, _, (c.union t).union t', fun U Z u m z v => ?_⟩
  obtain ⟨h, j⟩ := Set.countable_iff_exists_injOn.1 u
  obtain ⟨h, j⟩ := Site.exists_extend u (i.comp_injOn j)
  replace j : h '' U ⊆ .range x := Set.image_subset_iff.2 fun s m => ⟨_, (j s m).symm⟩
  obtain ⟨g, f, k⟩ := Site.exists_glue₂ ((c.union t).union t') u 1 h m.symm (.mono_right j (by rw [Equiv.Perm.coe_one, Set.image_id]; sites))
  have z' : Lies (S ∪ .range x) (move g Z) := Lies.mono (Lies.copy z fun x m => f x (.inl (.inl m))) (by rw [Set.image_congr k]; gcongr)
  have v' : lat E * D ≲ lat E * move g Z := Within.mul .rfl (Lies.fixed (X := D) (by sites) f ▸ v.move g)
  have l' : Y ≤ sub E := l.trans (by rw [lat_mul]; exact inf_le_left)
  rw [← len_move g, ← len_move g (s.down Y), Lies.fixed (X := Y) (by sites) f, Lies.fixed (X := s.down Y) (by sites) f]
  have := s.len_down (X := Y) (Y := lat E • move g Z) (by sites) (by sites) (by simpa using l') (l.trans_within v')
  rw [s.cancel z', ← mul_eq_smul, lat_mul, inf_comm, len_inf_of_le l', span_lat] at this; exact this.symm

theorem Fam.IsSupportedOn.ker {S} (o : N.IsSupportedOn S) (i z) : GaussianFoundations.On (S i) (N.ker i z) := Class.inf _ (o.source i) (o.kernel i z)

theorem Fam.IsSupportedOn.lies_van {S Ω} (o : N.IsSupportedOn S) (i) (C : Grid K P Ω) (ω s t Θ) : Lies (S i ∪ C.sites) (C.van (N.ker i) ω s t Θ) := by
  have := (C.cone ω).on_ker; have := o.ker i; simp only [Grid.van, Cone.van]; sites

variable {S : I → Set Site} {E : I → K.Sub Unit} (p : ∀ i, 0 < rk (E i)) (o : N.IsSupportedOn S) (v : ∀ i, GaussianFoundations.On (S i)ᶜ (E i))
include o v

theorem Grids.van_times {w : Weight P} (G : Grids K w) (i) : ∀ᶠ C in G.filter, ∀ ω s t Θ, Apart (sub (E i)) (C.van (N.ker i) ω s t Θ) ∧
    sub (E i) ⊓ C.van ((N.times E).ker i) ω s t Θ = sub (E i) ⊓ C.van (N.ker i) ω s t Θ := by
  filter_upwards [G.eventually_lies (sub (E i))] with C e ω s t Θ
  have := v i; have := (C.cone ω).on_ker; have := o.ker i; have := o.lies_van i C ω s t Θ; have := lies_sub.1 e
  have q (z) : (N.times E).ker i z = E i ⊓ N.ker i z := by simp only [Fam.ker, Fam.times]; ac_rfl
  refine ⟨by sites, le_antisymm ?_ ?_⟩ <;> refine le_inf inf_le_left (C.le_van_iff.2 fun r m c m' => ?_) <;> grw [C.van_le m m', q]
  · exact inf_le_of_right_le (by gcongr; exact inf_le_right)
  · rw [← lat_mul, Hom.map_sup, mul_sup_eq, mul_sup_eq, Hom.map_sup]; gcongr ?_ ⊔ (?_ ⊔ ?_) <;> simp [twist_lat]

theorem Fam.IsSupportedOn.lat_times (i) : (N.times E).lat i = ValuedField.lat (E i) * N.lat i := by
  have := v i; have := o.source i; rw [Fam.lat, Fam.lat, lat_mul_lat, inf_comm]; rfl

theorem Grids.len_times {w : Weight P} (G : Grids K w) (i) : ∀ᶠ C in G.filter, ∀ ω s t Θ,
    len ((N.times E).lat i) (C.van ((N.times E).ker i) ω s t Θ) = rk (E i) * len (N.lat i) (C.van (N.ker i) ω s t Θ) := by
  filter_upwards [G.van_times o v i] with C h ω s t Θ
  obtain ⟨a, h⟩ := h ω s t Θ
  have := v i; have := o.lies i
  rw [← len_inf_of_le (Y := (N.times E).lat i) (W := sub (E i)) (lat_le_sub_iff.2 inf_le_right), inf_comm, h, ← lat_mul, o.lat_times v,
    len_mul_right _ (N.lat i) _ (C.within_van (lat_within_ball ..)), fibreRank_lat]

include p

theorem Grids.Degree.times {G : Grids K 𝓢.w} (h : G.Degree 𝒰 N b) : G.Degree 𝒰 (N.times E) b := fun Θ t ε e => (h Θ t ε e).mono fun i h => by
  filter_upwards [h, G.len_times o v i] with C h k r
  have := mul_le_mul_of_nonneg_left (h r) (p i).le
  unfold Grid.rowLen Grid.len at this ⊢; simp only [k, Surface.rank_times p o v, Weight.const_mul] at this ⊢; linarith

theorem Grids.Plain.times {G : Grids K 𝓢.w} (h : G.Plain 𝒰 N a b) : G.Plain 𝒰 (N.times E) a b :=
  ⟨h.fst_nonneg, h.snd_nonneg, fun i => Surface.rank_times (𝓢 := 𝓢) p o v i ▸ mul_pos (p i) (h.rank_pos i), h.rows.times p o v, h.columns.times p o v,
    fun ε e => (h.fills ε e).mono fun i h => by
      filter_upwards [h, G.len_times o v i] with C h k s t m m'
      simp only [k, Surface.rank_times p o v, Weight.const_mul]; linarith [mul_le_mul_of_nonneg_left (h s t m m') (p i).le]⟩

theorem Surface.Rect.seen_times {Y} (h : 𝓢.Rect 𝒰 N.familySample a b) (y : 𝓢.Has 𝒰 (N.times E) Y 0 k) (k₀ : 0 ≤ k) : 𝓢.grids.Seen 𝒰 (N.times E) Y k := by
  obtain ⟨S', c, o', -⟩ := N.exists_on ⊥
  have O : N.IsSupportedOn (S ⊓ S') := ⟨fun i => On.inter (o.source i) (o'.source i), fun i z => On.inter (o.kernel i z) (o'.kernel i z)⟩
  choose Y' l T t H using fun i => exists_cancel (S := (S ⊓ S') i) (p i) ((c i).mono Set.inter_subset_right) (On.mono (v i) (by simp)) (O.lies i)
    ((y.le i).trans_eq (o.lat_times v i))
  obtain ⟨-, c, s⟩ := h.seen (Y := Y') (.of_gaussShare l <| (h.gaussShare_eq_zero_iff l).2 fun ε e =>
    (((h.toEven.times p o v).gaussShare_eq_zero_iff y.le).1 y.gauss ε e).mono fun i h => by
      rw [Surface.rank_times p o v, mul_left_comm] at h
      refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ ((𝓢.g.lenShare_mono (fun _ => vanish_mono (lat_mono inf_le_left) (fun _ => le_rfl) fun _ => le_rfl) le_rfl
        (Fam.withinAll _ i (y.le i) _)).trans h)) (p i)
      have := O.source i; have := O.kernel i
      rw [Weight.lenShare, ← Weight.const_mul]
      exact congrArg _ (funext fun z => (H i ∅ _ (by simp) (by simp) (by unfold vanish Fam.lat; sites) (by unfold vanish; within)).symm)) k₀
  refine ⟨y.le, c, fun R r Θ θ ε e => ?_⟩
  filter_upwards [s R r Θ θ ε e, R.eventually (.of_forall fun i => (𝓢.grids.van_times o v i).and (𝓢.grids.off (t i)))] with j ⟨_, s⟩ ⟨q, d⟩
  refine ⟨withinEach (of_mono y.le) le_sup_right j, le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left s (p (R.i j)).le).trans_eq ?_)⟩
  · rw [← Weight.const_mul]; congr 1; ext ω
    obtain ⟨a, q⟩ := q ω {r j} univ Θ
    change len (Y (R.i j)) (twist k _ ⊔ Grid.van _ _ ω {r j} univ Θ) = _ * len (Y' (R.i j)) (twist k _ ⊔ Grid.van _ _ ω {r j} univ Θ)
    dsimp only [Run.of]
    generalize R.i j = i at a q d ⊢
    have n := O.lies i; have := v i; have := o.lies i; have := O.lies_van i (R.C j) ω {r j} univ Θ
    have m : (N.times E).lat i ≤ sub (E i) := lat_le_sub_iff.2 inf_le_right
    rw [← H i _ _ (R.C j).countable d (by sites) (by within), ← len_inf_of_le ((y.le i).trans m),
      sup_inf_assoc_of_le _ (twist_le_sub.2 m), inf_comm, q, ← lat_mul, o.lat_times v, ← mul_twist, ← mul_sup_eq, lat_mul, inf_comm, len_inf_of_le ((y.le i).trans m)]
  · simp only [Surface.rank_times p o v]; ring

end RankTwoForms.Component
