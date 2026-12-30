import Gln.GaussianModel.RationalPoints.Construction.Transport.FlatSheafStages
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.BoundedChains

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter Finset SlopeInstability Plane
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N}

theorem eventually_integral (q : ℚ) : ∀ᶠ n : ℕ in atTop, ∃ a : ℤ, (a : ℝ) = n.factorial * q := (eventually_ge_atTop q.den).mono fun n l => by
  obtain ⟨b, e⟩ := Nat.dvd_factorial q.pos l
  exact ⟨b * q.num, by rw [e, Rat.cast_def]; push_cast; field_simp⟩

structure Lies (v : View k e) (S : Set Site) : Prop where
  subset : v.ω.vars.sites ⊆ S
  chain (j) : (On S : Class L).fam _ (v.chain j).1
  split (j) : (On S : Class L).fam _ (v.ω.split j).1
  summand (j) : (On S : Class L).fam _ (summand v.ω.toSheaf j).1
  const (a) : On S (v.ω.R.C a)

theorem exists_sites {α : Type*} [Countable α] {P : α → Set Site → Prop} (h : ∀ a, ∃ S : Set Site, S.Countable ∧ ∀ T ⊇ S, P a T) :
    ∃ S : Set Site, S.Countable ∧ ∀ T ⊇ S, ∀ a, P a T := by
  choose S c h using h
  exact ⟨⋃ a, S a, Set.countable_iUnion c, fun T l a => h a T (Set.iUnion_subset_iff.1 l a)⟩

theorem exists_lies (v : View k e) : ∃ S : Set Site, S.Countable ∧ ∀ T ⊇ S, Lies v T := by
  have on {ι : Type} [Finite ι] (Y : (Fam (v.ω.I → M k) L).Sub ι) : ∃ S : Set Site, S.Countable ∧ ∀ T ⊇ S, (On T : Class L).fam _ Y :=
    (Fam.exists_on Y).imp fun _ h => ⟨h.1, fun _ l => Filter.Eventually.mono h.2 fun _ o => On.mono o l⟩
  obtain ⟨A, a, ha⟩ := exists_sites fun j => on (v.chain j).1
  obtain ⟨B, b, hb⟩ := exists_sites fun j => on (v.ω.split j).1
  obtain ⟨C, c, hc⟩ := exists_sites fun j => on (summand v.ω.toSheaf j).1
  obtain ⟨D, d, hd⟩ := exists_sites fun a => on (Fam.const _ (v.ω.R.C a))
  refine ⟨_, v.ω.vars.countable.union (a.union (b.union (c.union d))), fun T l => ?_⟩
  simp only [Set.union_subset_iff] at l
  exact ⟨l.1, ha T l.2.1, hb T l.2.2.1, hc T l.2.2.2.1, fun a => Class.fam_const.1 (hd T l.2.2.2.2 a)⟩

theorem exists_packedEnsembleMember_splits (G : ∀ X : Setting k e, (X.S.I → M k) → Prop) (g : ∀ X, ∀ᶠ p in general _, G X p) {v : View k e} {S} (o : Lies v S) (countable : S.Countable)
    {u : ℕ+} (integral : ∀ i j, ∃ a : ℤ, (a : ℝ) = u * v.L i j)
    (good : ∀ {σ : Type} [Fintype σ] (P : Peel.Mixture c σ), (∀ i, P.v i ∈ Set.range v.ω.probe) → ∀ j, (v.ω.vars.fibreDeg k P).Good (v.chain j).1) :
    ∃ (s : PackedEnsembleMember k e u S) (h : s.Splits), s.toView = v ∧ G s.setting s.point ∧ G h.seat.setting s.point := by
  choose A eq using integral
  obtain ⟨Φ, packing, const, off⟩ := c.square.ample.exists_packing (offsets k (u * u) × v.ω.ι) countable
  obtain ⟨p, chosen, fair⟩ := (((g ⟨v.ω.toSheaf, v.chain, v.finite, A, S, o.chain, good⟩).and (g ⟨v.ω.toSheaf, v.ω.split, v.ω.finite_split, A, S, o.split, v.ω.good_split⟩)).and <|
    general_place A <| (eventually_generalFibre_condition (S := v.ω.toSheaf) (chain := v.chain) o.chain).and <| (general_typical v).and <| (eventually_generalFibre_condition o.split).and <|
      (general_typical v.split).and <| eventually_all.2 fun j => general_parted _ j (o.summand j)).exists
  have h (w : offsets k (u * u)) := fair w (offset_mem w)
  exact ⟨⟨v, good, o.subset, o.chain, o.const, A, eq, p, fun w => (h w).1, fun w => (h w).2.1, Φ, packing, const, off⟩,
    ⟨v.ω.good_split, o.split, fun w => (h w).2.2.1, fun w => (h w).2.2.2.1, fun j w => (h w).2.2.2.2 j⟩, rfl, chosen⟩

theorem exists_scene_of_sheafLayout {D} {T : ℕ → Type} [∀ n, Fintype (T n)] (w : ∀ n, T n → NNReal) {u : ℕ → ℕ+} {S} (s : ∀ n, T n → PackedEnsembleMember k e (u n) S)
    (splits : ∀ n m, (s n m).Splits) (countable : S.Countable) (dvd : ∀ q, ∀ᶠ n in hyperfilter ℕ, q ∣ u n)
    (flat : IsFlat (fun n => ∑ m, w n m • Mixture.dirac (s n m).toView) D) (split : IsFlat (fun n => ∑ m, w n m • Mixture.dirac (s n m).toView.split) 0)
    (P : ∀ {u S} (s : PackedEnsembleMember k e u S), s.Splits → Prop) (p : ∀ n m, P (s n m) (splits n m)) : ∃ (S : Scene k e D) (h : S.Splits), ∀ n m, P (S.seat n m) (h.seat n m) := by
  choose B small fixed using fun n v => Sited.exists_fixed (s n v).Φ
  exact ⟨⟨T, w, u, dvd, S, S ∪ ⋃ (n) (v), B n v, Set.subset_union_left, countable.union (Set.countable_iUnion fun n => Set.countable_iUnion (small n)), s,
    fun n v => ⟨B n v, Set.subset_union_of_subset_right (Set.subset_iUnion₂ n v) _, small n v, fixed n v⟩, flat⟩, ⟨splits, split⟩, p⟩

theorem exists_list {α : Type*} (P : Mixture α) : ∃ (n : ℕ) (w : Fin n → NNReal) (v : Fin n → α), (∀ m, v m ∈ P.support) ∧ P = ∑ m, w m • Mixture.dirac (v m) :=
  let l := (Fintype.equivFin P.support).symm
  ⟨_, fun m => P (l m), fun m => l m, fun m => (l m).2, by
    simpa only [Mixture.dirac, Finsupp.smul_single_one] using ((l.sum_comp _).trans ((sum_coe_sort _ fun v => Finsupp.single v (P v)).trans P.sum_single)).symm⟩

theorem good_of_mem (W : GaussianMixingBounds.Flats k e) {n} {v : View k e} (m : v ∈ (W.W n).support) {σ : Type} [Fintype σ] (P : Peel.Mixture c σ)
    (p : ∀ i, P.v i ∈ Set.range v.ω.probe) (j) : (v.ω.vars.fibreDeg k P).Good (v.chain j).1 := by
  obtain ⟨Q, pos, b⟩ := W.bounded n v m
  exact v.ω.toSheaf.good (Q := Q) (X := v.chain j) pos (v.chain.isChain.mem j) (b j) P p

theorem exists_unit {T : Type} [Finite T] {I : T → Type} [∀ m, Finite (I m)] (A : ∀ m, Matrix (I m) (Fin 2) ℝ) (h : ∀ m i j, ∃ q : ℚ, A m i j = q) (n : ℕ) :
    ∃ u : ℕ+, (∀ q : ℕ+, q ≤ n → q ∣ u) ∧ ∀ m i j, ∃ a : ℤ, (a : ℝ) = u * A m i j := by
  choose q h using h
  obtain ⟨r, big, a⟩ := ((eventually_ge_atTop n).and
    (eventually_all.2 fun m => eventually_all.2 fun i => eventually_all.2 fun j => eventually_integral (q m i j))).exists
  exact ⟨⟨_, r.factorial_pos⟩, fun q l => PNat.dvd_iff.2 (Nat.dvd_factorial q.2 (l.trans big)), fun m i j => h m i j ▸ a m i j⟩

theorem exists_scene (W : GaussianMixingBounds.Flats k e) (G : ∀ X : Setting k e, ℕ+ → (X.S.I → M k) → Prop) (g : ∀ X u, ∀ᶠ p in general _, G X u p) :
    ∃ (S : Scene k e W.D) (h : S.Splits), ∀ n m, G (S.seat n m).setting (S.unit n) (S.seat n m).point ∧ G (h.seat n m).seat.setting (S.unit n) (S.seat n m).point := by
  choose r w v mem sum using fun n => exists_list (W.W n)
  obtain ⟨S, countable, lies⟩ := exists_sites fun n => exists_sites fun m => exists_lies (v n m)
  choose u dvd integral using fun n => exists_unit (fun m => (v n m).L) (fun m => W.rational n _ (mem n m)) n
  have seat n m := exists_packedEnsembleMember_splits (G · (u n)) (g · (u n)) (lies S le_rfl n m) countable (integral n m) (good_of_mem W (mem n m))
  choose s splits view chosen using seat
  have flat : IsFlat (fun n => ∑ m, w n m • Mixture.dirac (s n m).toView) W.D := by simpa only [view, ← sum] using W.flat
  have split : IsFlat (fun n => ∑ m, w n m • Mixture.dirac (s n m).toView.split) 0 := by
    simpa only [view, sum, map_sum, map_smul, Mixture.map_dirac] using W.split
  have := exists_scene_of_sheafLayout w s splits countable (fun q => Nat.hyperfilter_le_atTop ((eventually_ge_atTop q.1).mono (dvd · q))) flat split
    (fun {u _} s h => G s.setting u s.point ∧ G h.seat.setting u s.point) chosen
  exact this

end GaussianFoundations.Points.Construction.Transport
