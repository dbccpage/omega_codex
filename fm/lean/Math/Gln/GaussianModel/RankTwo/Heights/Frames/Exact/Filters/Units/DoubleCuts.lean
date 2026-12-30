import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Units.SubsystemMultiples
import Gln.GaussianModel.RankTwo.Foundations.Cuts.NewtonInequality
import Gln.GaussianModel.RankTwo.Foundations.Cuts.FromRelations

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Space

variable {K : Lin} [Tensor K] {P : Type} {w : Weight P} {V : Fin 2 → Samp K P × ℝ} {c c' : Fin 2 → ℝ} {H ε ε' ζ κ d : ℝ}

variable (V c c') in
structure Knives where
  M : Fin 2 → Space K P
  g : Fin 2 → ℕ → Equiv.Perm Site
  n : Fin 2 → ℕ
  U : Fin 2 → Set Site
  sites : Set Site
  valid (i) : (M i).Valid
  sample_eq (i) : (M i).toSample₂ = (V i).1
  source_eq (i) : (M i).source = ⊤
  pos (i) : 0 < (V i).2
  nonneg (i) : 0 ≤ c i
  width (i) : n i * ((M i).rank * (V i).2) ∈ Set.Icc (c i) (c' i)
  countable : sites.Countable
  spare (i) : Spare (U i) (M i).sites (g i)
  subset (i k) : U i ∪ (M i).sites ∪ g i k '' (M i).sites ⊆ sites
  zero : U 0 = ∅
  one (k) : g 0 k '' (M 0).sites ⊆ U 1

theorem exists_cuttingBlockFilter {v : Fin 2 → ℝ} {S : Set Site} (s : S.Countable) (rank : ∀ i z, (V i).1.rank z = v i) (size : ∀ i, (V i).1.size = 1) (p : ∀ i, 0 < v i)
    (q : ∀ i, 0 < (V i).2) (o : ∀ i, 0 ≤ c i) (fine : ∀ i, c i + v i * (V i).2 ≤ c' i) : ∃ 𝒦 : Knives V c c', Disjoint S 𝒦.sites := by
  have step (i) {S : Set Site} (s : S.Countable) : ∃ (M : Space K P) (g : ℕ → _) (T : Set Site), (M.Valid ∧ M.toSample₂ = (V i).1 ∧ M.rank = v i) ∧ Spare S M.sites g ∧
      T.Countable ∧ Disjoint S T ∧ ∀ k, M.sites ∪ g k '' M.sites ⊆ T := by
    obtain ⟨M, m, d, r, e⟩ := Space.exists_off (rank i) (p i) s
    obtain ⟨g, h, k⟩ := exists_spare ℕ s m.countable s d
    exact ⟨M, g, ⋃ k, M.sites ∪ g k '' M.sites, ⟨m, e, r⟩, h, Set.countable_iUnion fun _ => m.countable.union (m.countable.image _),
      Set.disjoint_iUnion_right.2 fun a => d.union_right (k a), Set.subset_iUnion fun k => M.sites ∪ g k '' M.sites⟩
  obtain ⟨M, g, T, m, h, t, d, i⟩ := step 0 s
  obtain ⟨M', g', T', m', h', t', d', i'⟩ := step 1 (s.union t)
  have m : ∀ i, (![M, M'] i).Valid ∧ (![M, M'] i).toSample₂ = (V i).1 ∧ (![M, M'] i).rank = v i := Fin.forall_fin_two.2 ⟨m, m'⟩
  refine ⟨⟨![M, M'], ![g, g'], fun i => ⌈c i / (v i * (V i).2)⌉₊, ![∅, T], T ∪ T', fun i => (m i).1, fun i => (m i).2.1, fun i => ?_, q, o, fun i => ?_, t.union t',
    Fin.forall_fin_two.2 ⟨h.of_disjoint (by simp) (by simp), h'.of_disjoint (h'.disjoint.mono_left Set.subset_union_right) fun a => (h'.shared a).mono_left Set.subset_union_right⟩,
    Fin.forall_fin_two.2 ⟨fun k => ?_, fun k => ?_⟩, rfl, fun k => Set.subset_union_right.trans (i k)⟩, d.union_right (d'.mono_left Set.subset_union_left)⟩
  · have := (m i).1.hasLim
    exact eq_of_le_of_rk_le le_top (by simpa [← (m i).2.1, Space.toSample₂] using (size i).ge)
  · have u := mul_pos (p i) (q i)
    rw [(m i).2.2]
    refine ⟨(div_le_iff₀ u).1 (Nat.le_ceil _), le_trans ?_ (fine i)⟩
    grw [(Nat.ceil_lt_add_one (div_nonneg (o i) u.le)).le, add_mul, div_mul_cancel₀ _ u.ne', one_mul]
  · exact (Set.union_assoc ..).trans_subset (Set.union_subset (Set.empty_subset _) ((i k).trans Set.subset_union_left))
  · exact (Set.union_assoc ..).trans_subset (Set.union_subset_union_right _ (i' k))

namespace Knives
variable (𝒦 : Knives V c c') {N N' T : Space K P} {J J' : Fin 2 → K.Sub Unit} {Y Y' Z : K.Sub Unit}

def cut (i : Fin 2) (J : Fin 2 → K.Sub Unit) (Y : K.Sub Unit) : K.Sub Unit := RankTwoForms.cut (𝒦.g i) (J i) (.range (𝒦.n i)) Y

abbrev double (J : Fin 2 → K.Sub Unit) (N : Space K P) : K.Sub Unit := 𝒦.cut 1 J (𝒦.cut 0 J N.source)

theorem double_le : 𝒦.double J N ≤ N.source := cut_le.trans cut_le

theorem spare_union {S} (d : Disjoint S 𝒦.sites) (i) : Spare (S ∪ 𝒦.U i) (𝒦.M i).sites (𝒦.g i) :=
  (𝒦.spare i).of_disjoint (by sites [𝒦.subset i 0, (𝒦.spare i).disjoint]) fun k => by sites [𝒦.subset i k, (𝒦.spare i).shared k]

theorem cut_inf_le {i} (z : On 𝒦.sitesᶜ Z) (j : J i ⊓ Z ≤ J' i) (y : Y ⊓ Z ≤ Y') : 𝒦.cut i J Y ⊓ Z ≤ 𝒦.cut i J' Y' :=
  le_cut_iff.2 ⟨(inf_le_inf_right _ cut_le).trans y, fun k m => (inf_le_inf_right _ (cut_le_act m)).trans <| by
    simpa [On.fixed z fun s h => (𝒦.spare_union disjoint_compl_left i).fix k s (.inl h)] using (perm (𝒦.g i k)).mono j⟩

variable (w ε N J) in
structure IsRel : Prop where
  valid : N.Valid
  disjoint : Disjoint N.sites 𝒦.sites
  on_sites (i) : On (N.sites ∪ 𝒦.U i ∪ (𝒦.M i).sites) (J i)
  share (i) : w.share (N * 𝒦.M i).kernel (J i) ≤ ε * (N * 𝒦.M i).rank

namespace IsRel
variable {𝒦} (r : 𝒦.IsRel w ε N J)
include r

theorem on_cut : On (N.sites ∪ 𝒦.U 1) (𝒦.cut 0 J N.source) :=
  supp_cut (𝒦.spare_union r.disjoint 0).toCopies (r.on_sites 0) (On.inl r.valid.source_on) (by simp [𝒦.zero]) fun k _ => (𝒦.one k).trans Set.subset_union_right

theorem on_double : On (N.sites ∪ 𝒦.sites) (𝒦.double J N) :=
  supp_cut (𝒦.spare_union r.disjoint 1).toCopies (r.on_sites 1) (On.mono r.on_cut (by sites [𝒦.subset 1 0])) (by sites [𝒦.subset 1 0]) fun k _ => by sites [𝒦.subset 1 k]

theorem mul_right (t : T.Valid) (d : Disjoint (N.sites ∪ 𝒦.sites) T.sites) : 𝒦.IsRel w ε (N * T) (J · ⊓ T.source) := by
  refine ⟨r.valid.mul t (by sites), by rw [mul_sites]; sites [r.disjoint], fun i => by rw [mul_sites]; sites [r.on_sites i, t.source_on], fun i => ?_⟩
  rw [mul_right_comm N, mul_rank _ T, ← mul_assoc ε]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (r.share i) t.rank_pos.le)
  rw [Weight.share, Weight.share, ← w.mul_const]
  refine w.congr fun z => ?_
  have := 𝒦.subset i 0
  rw [← t.rank_eq z]
  exact excess_inf_sup_of_on_compl₂ (S := T.sitesᶜ) (by sites [r.on_sites i]) (by rw [mul_kernel]; sites [r.valid.kernel_on z, (𝒦.valid i).kernel_on z]) (by sites [t.source_on])
    (by sites [t.kernel_on z])

protected theorem mul (r' : 𝒦.IsRel w ε' N' J') (d : Disjoint N.sites N'.sites) : 𝒦.IsRel w (ε + ε') (N * N') fun i => J i ⊓ N'.source ⊔ J' i ⊓ N.source :=
  have a := r.mul_right r'.valid (d.union_left r'.disjoint.symm)
  have b := mul_comm N' N ▸ r'.mul_right r.valid (d.symm.union_left r.disjoint.symm)
  ⟨a.valid, a.disjoint, fun i => Class.sup _ (a.on_sites i) (b.on_sites i), fun i => (w.share_sup_le ..).trans (by linarith [a.share i, b.share i])⟩

theorem cutsTo (i) (y : On (N.sites ∪ 𝒦.U i) Y) :
    (RankTwoForms.sampledSystem₂ Y N.kernel).CutsTo w (V i).1 (c i / ((𝒦.M i).rank * (V i).2)) (ε * N.rank * (𝒦.M i).rank) (RankTwoForms.sampledSystem₂ (𝒦.cut i J Y) N.kernel) 1 := by
  have m := 𝒦.valid i
  have := r.valid.hasLim; have := m.hasLim
  have e : rk (𝒦.M i).source = 1 := by simp [𝒦.source_eq]
  have h := Samp.cutsTo_cut (𝒦.spare_union r.disjoint i).toCopies y (fun z => On.inl (r.valid.kernel_on z)) m.source_on m.kernel_on (r.on_sites i)
    (𝒦.source_eq i ▸ le_top) (e ▸ one_pos) (.range (𝒦.n i)) w
  rw [e, one_pow, div_one, Finset.card_range] at h
  rw [← 𝒦.sample_eq, mul_assoc]
  exact h.mono ((div_le_iff₀ (mul_pos m.rank_pos (𝒦.pos i))).2 (𝒦.width i).1) ((w.share_le_share _ inf_le_right).trans (r.share i))

end IsRel

variable [ValuedField K] [w.IsMean]

variable (w H ε N J) in
structure IsCut : Prop extends 𝒦.IsRel w ε N J where
  generates : (1 - ε) * H ≤ N.share w (fun _ => H) (ValuedField.lat (𝒦.double J N))

theorem hull_le {W Y Z T V V' : Samp K P} {v v' A A' z τ c c' : ℝ} (h : W.CutsTo w V (c / (v * A)) (ε * (z * τ) * v) Y 1) (i : (Z * T).IsSub Y)
    (k : Z.HasCut w V' (c' / (v' * A')) z ε) (r : V.HasRank w v ∧ 0 < v ∧ 0 < A) (r' : V'.HasRank w v' ∧ 0 < v' ∧ 0 < A') (t : T.HasRank w τ)
    (b : (T * V).BalancedAt w 1 ε (A * ζ * κ)) (b' : (T * V * V').BalancedAt w 1 ε (A * A' * κ)) (p : 0 ≤ τ ∧ 0 ≤ c ∧ 0 ≤ c' ∧ 0 ≤ ζ ∧ 0 ≤ κ)
    (u : ∀ Λ ≥ 0, W.hull w Λ ≤ (d * κ + ε * Λ) * (z * τ)) : ∀ Λ ≥ 0, Y.hull w Λ ≤ ((d - (1 - 5 * ε) * (c * (c' + ζ))) * κ + ε * Λ) * (z * τ) := by
  obtain ⟨⟨r, _, _⟩, ⟨r', _, _⟩, _, _, _, _, _⟩ := And.intro r (And.intro r' p)
  have := k.generates.pos; have := k.generates.nonneg
  intro Λ l
  have h := h.newton r.le Λ (A * (c' + ζ) * κ)
  have k := k.newton r'.le (t.mul r).le (A * ζ * κ) (A * A' * κ)
  have b := b.trans (Samp.hullAt_le_hull ..); have b' := b'.trans (Samp.hullAt_le_hull ..)
  rw [(t.mul r).mean_eq] at b
  rw [((t.mul r).mul r').mean_eq] at b'
  rw [show A * ζ * κ + c' / (v' * A') * v' * (A * A' * κ) = A * (c' + ζ) * κ by field_simp; ring, ← mul_assoc Z] at k
  grw [← b, ← b', (i.mul_right V).hull_le (w := w) (Λ := A * (c' + ζ) * κ)] at k
  have key : (1 - 3 * ε) * (A * (c' + ζ) * κ * (z * τ * v)) ≤ (Y * V).hull w (A * (c' + ζ) * κ) := by
    obtain ⟨s, rfl⟩ : ∃ s, c' = s * (v' * A') := ⟨c' / (v' * A'), by field_simp⟩
    rw [mul_div_cancel_right₀ _ (by positivity), Weight.IsMean.mass_eq] at k
    linarith [show 0 ≤ ε * (A * ζ * κ * (z * τ * v)) by positivity]
  grw [← key, u _ (by positivity)] at h
  obtain ⟨s, rfl⟩ : ∃ s, c = s * (v * A) := ⟨c / (v * A), by field_simp⟩
  rw [mul_div_cancel_right₀ _ (by positivity)] at h
  linarith

variable (w V ε ζ κ) in
structure IsBase (T : Samp K P) : Prop where
  degree : 0 < ζ
  pos : 0 < κ
  one (i) : (T * (V i).1).BalancedAt w 1 ε ((V i).2 * ζ * κ)
  two : (T * (V 0).1 * (V 1).1).BalancedAt w 1 ε ((V 0).2 * (V 1).2 * κ)

variable {𝒦}

theorem IsCut.hasCut (r : 𝒦.IsCut w H ε N J) (p : 0 < H) (e : 0 ≤ ε) :
    (RankTwoForms.sampledSystem₂ (𝒦.cut 0 J N.source) N.kernel).HasCut w (V 1).1 (c 1 / ((𝒦.M 1).rank * (V 1).2)) N.rank ε :=
  have := r.valid.hasLim
  ⟨(r.valid.hasRank w).le.sub (Samp.isSub_sampled_of_le cut_le), _, 1, by simpa [← 𝒦.sample_eq, (𝒦.valid 1).rank_toSample] using r.cutsTo 1 r.on_cut,
    by simpa using r.valid.generates 𝒦.double_le r.generates p e⟩

theorem IsCut.exists_common (r : 𝒦.IsCut w H ε N J) (r' : 𝒦.IsCut w H ε' N' J') (p : 0 < H) (e : 0 ≤ ε) (e' : 0 ≤ ε') (t : T.Valid) (o : Disjoint N.sites N'.sites)
    (o' : Disjoint (N.sites ∪ N'.sites ∪ 𝒦.sites) T.sites) (b : IsBase w V (ε + ε') ζ κ T.toSample₂)
    (u : ∀ Λ ≥ 0, (N * N' * T).toSample₂.hull w Λ ≤ (d * κ + (ε + ε') * Λ) * (N * N' * T).rank) :
    ∃ C ≤ (N * N' * T).source, 𝒦.double J N ⊓ (N' * T).source ≤ C ∧ 𝒦.double J' N' ⊓ (N * T).source ≤ C ∧ ∀ Λ ≥ 0, w.hull Λ C (N * N' * T).kernel ≤
      ((d - (1 - 5 * (ε + ε')) * (3 * c 0 * c 1 + ζ * (c 0 + c 1))) * κ + (ε + ε') * Λ) * (N * N' * T).rank := by
  have R := (r.mul r'.toIsRel o).mul_right t o'
  set L := fun i => (J i ⊓ N'.source ⊔ J' i ⊓ N.source) ⊓ T.source
  have := R.valid.hasLim; have := r.valid.hasLim; have := r.disjoint; have := r'.disjoint
  have z := r'.valid.mul t (by sites)
  have s : On 𝒦.sitesᶜ (N' * T).source := by rw [mul_source]; sites [r'.valid.source_on, t.source_on]
  have s' : On 𝒦.sitesᶜ (N * T).source := by rw [mul_source]; sites [r.valid.source_on, t.source_on]
  have j (i) : J i ⊓ (N' * T).source ≤ L i := by simp only [L, mul_source]; order
  have j' (i) : J' i ⊓ (N * T).source ≤ L i := by simp only [L, mul_source]; order
  have i₀ := 𝒦.cut_inf_le (Y := N.source) (Y' := (N * N' * T).source) s (j 0) (inf_assoc ..).ge
  have i₁ := 𝒦.cut_inf_le s (j 1) i₀
  refine ⟨_, 𝒦.double_le, i₁, 𝒦.cut_inf_le s' (j' 1) (𝒦.cut_inf_le s' (j' 0) (by simp only [mul_source]; order)), fun Λ l => ?_⟩
  have sub {Y C} (y : On (N.sites ∪ 𝒦.sites) Y) (i : Y ⊓ (N' * T).source ≤ C) : (RankTwoForms.sampledSystem₂ Y N.kernel * N'.toSample₂ * T.toSample₂).IsSub (RankTwoForms.sampledSystem₂ C (N * N' * T).kernel) := by
    have := z.hasLim
    have d : Disjoint (N.sites ∪ 𝒦.sites) (N' * T).sites := by rw [mul_sites]; sites
    rw [mul_assoc, mul_assoc N, ← Space.toSample_mul r'.valid t (by sites), Space.toSample₂, RankTwoForms.sampledSystem_mul y (fun z => On.inl (r.valid.kernel_on z)) (On.compl z.source_on d)
      fun x => On.compl (z.kernel_on x) d]
    exact Samp.isSub_sampled_of_le i
  have v (i) : (V i).1.HasRank w (𝒦.M i).rank ∧ 0 < (𝒦.M i).rank ∧ 0 < (V i).2 := ⟨𝒦.sample_eq i ▸ (𝒦.valid i).hasRank w, (𝒦.valid i).rank_pos, 𝒦.pos i⟩
  have k : N'.toSample₂.HasDoubleCut w (V 0).1 (V 1).1 (c 0 / ((𝒦.M 0).rank * (V 0).2)) (c 1 / ((𝒦.M 1).rank * (V 1).2)) N'.rank ε' :=
    ⟨(r'.valid.hasRank w).le, _, 1, by rw [(v 0).1.mean_eq, Weight.IsMean.mass_eq, one_mul]; exact r'.cutsTo 0 (On.inl r'.valid.source_on), by simpa using r'.hasCut p e'⟩
  have h₀ := hull_le (c' := c 1 + c 1) (R.cutsTo 0 (On.inl R.valid.source_on)) (sub (On.mono r.on_cut (by sites [𝒦.subset 1 0])) i₀)
    (add_div (c 1) .. ▸ (r.hasCut p e).mul k.right) (v 0) (v 1) (t.hasRank w) (b.one 0) b.two
    ⟨t.rank_pos.le, 𝒦.nonneg 0, add_nonneg (𝒦.nonneg 1) (𝒦.nonneg 1), b.degree.le, b.pos.le⟩ u
  have h₁ := hull_le (c' := c 0) (R.cutsTo 1 R.on_cut) (sub r.on_double i₁)
    (zero_add (c 0 / _) ▸ ((r.valid.generates 𝒦.double_le r.generates p e).hasCut k.left.size_pos).mul k.left) (v 1) (v 0) (t.hasRank w) (b.one 1)
    (by rw [mul_right_comm T.toSample₂, mul_comm (V 1).2]; exact b.two) ⟨t.rank_pos.le, 𝒦.nonneg 1, 𝒦.nonneg 0, b.degree.le, b.pos.le⟩ h₀ Λ l
  rw [Samp.hull_sampled ..] at h₁
  exact h₁.trans_eq (by rw [mul_rank _ T]; ring)

end Knives
end RankTwoForms.Heights.ExactFrameFilter
