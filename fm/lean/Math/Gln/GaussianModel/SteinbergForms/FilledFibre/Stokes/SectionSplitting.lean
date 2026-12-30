import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.FittingLemma

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {D : Divisor (m + 1)} {N Z : Set G} {φ ψ χ : Pt (m + 1) → ℝ}

theorem exists_near_null (h : volume N = 0) (S : L.Fun) (θ) {ε} (p : 0 < ε) : ∃ x : Bop K, Shrinks x ε ∧ ∃ Z ∈ 𝓝ˢ N, (op x • S).IsBoundedByPow Z univ fun _ => pw θ := by
  have := L.topGroup; have := L.locallyCompact; have := L.second; have := L.borel; have := L.haar; have := L.t2
  obtain ⟨s, l⟩ := L.eventually_level.exists
  induction mem_span_univ S l using AddSubgroup.closure_induction generalizing ε with
  | zero => exact ⟨1, Shrinks.one.mono p.le, _, univ_mem, by simpa using .zero⟩
  | neg S _ k => exact let ⟨x, s, Z, n, k⟩ := k p; ⟨x, s, Z, n, by simpa using k.neg⟩
  | add S T _ _ a b =>
    obtain ⟨x, s, _, n, a⟩ := a (half_pos p)
    obtain ⟨y, t, _, o, b⟩ := b (half_pos p)
    obtain ⟨u, v, c, d, e⟩ := s.exists_mul_eq t
    refine ⟨_, add_halves ε ▸ s.mul c, _, inter_mem n o, ?_⟩
    simpa [smul_smul, ← op_mul, e] using (((Stable.le ..).smul a c.norm_le).onto le_rfl inter_subset_left).add (((Stable.le ..).smul b d).onto le_rfl inter_subset_right)
  | mem S k =>
    obtain ⟨f, y, -, -, n, rfl⟩ := k
    obtain ⟨M, le⟩ := (L.ofRow s f).exists_le
    obtain ⟨t, small⟩ := exists_nat_negPower_le (c := pw θ / (M + 1)) (div_pos (negPower_pos _) (by positivity))
    obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt p (t * L.unit / ℓ ^ (s.2 * (m + 1) ^ 2))
    obtain ⟨Z, sub, o, vol⟩ := N.exists_isOpen_lt_of_lt (μ := volume) (.ofReal δ) (by simpa [h])
    obtain ⟨x, sx, d⟩ := exists_shrinks_deep (L.cut s.2 Z * y) t
    refine ⟨x, sx.mono ?_, Z, o.mem_nhdsSet.2 sub, univ_inter Z ▸ (Fun.le_only o.measurableSet).1 ?_⟩
    · have := L.unit_pos
      grw [(Bop.small_of_rank (Bop.rank_mul_le_left ..)).len_le ((deep_zero_iff.2 norm_cut).mul (deep_zero_iff.2 n) (add_zero 0).ge) t.cast_nonneg,
        sub_zero, rank_cut o.measurableSet l, show volume.real (Z ∩ L.window) ≤ δ from ENNReal.toReal_le_of_le_ofReal δ0.le ((measure_mono inter_subset_left).trans vol.le), ← lt]
      apply le_of_eq; ring
    · rw [map_smul, map_smul, only_ofRow o.measurableSet, smul_smul, smul_smul, mul_assoc]
      exact (le.smul (L.cut s.2 Z * y * x)).weaken fun _ _ => by grw [deep_iff_nnnorm_le_power.1 d, ← (le_div_iff₀ (by positivity)).1 small, ← le_self_add]

variable (L) in
theorem eventually_side (h : N ∈ 𝓝ˢ (frontier Z)) : ∀ᶠ U in (𝓝 (1 : G)).smallSets, ∀ g ∈ L.window, g ∈ Z → g • U ⊆ Z ∪ N := by
  have := L.topGroup
  obtain ⟨U, u, l⟩ := compact_open_separated_mul_right (L.isCompact_window.inter_right (isClosed_closure (s := Z))) (isOpen_interior.union isOpen_interior)
    (inter_subset_right.trans ((closure_eq_interior_union_frontier Z).le.trans (union_subset_union_right _ (subset_interior_iff_mem_nhdsSet.2 h))))
  exact eventually_smallSets.2 ⟨U, u, fun _ k _ w z => (smul_set_mono k).trans ((smul_set_subset_mul (mem_inter (subset_closure w) (subset_closure z))).trans
    (l.trans (union_subset_union interior_subset interior_subset)))⟩

variable (A) in
structure Nef (φ : Pt (m + 1) → ℝ) : Prop extends Mild A (coords m) φ where
  period {μ c} : 0 ≤ μ → 0 < c → IsPeriod (A.zone μ (coords m) c) (pw <| φ ·)
  above {c} : 0 < c → ∃ C, ∀ z ∈ A.zone 0 (coords m) c, φ z ≤ C
  below : ∀ᶠ B : ℝ in atTop, ∀ c > 0, ∀ z ∈ A.zone 0 (coords m) c, low z (B • border m) - B ≤ φ z

variable (L A) in
structure Labels (lab : Pt (m + 1) → Set G) (φ : Pt (m + 1) → ℝ) : Prop where
  inv (γ) {z : Pt (m + 1)} : Roots.log z.base ≠ 0 → lab (L.toSL γ • z) = L.toG γ • lab z
  patch {Y : Set _} {η : ℝ} : Interior A (coords m) Y → 0 < η →
    ∀ᶠ V in Potential.fine Y, ∃ Z, MeasurableSet Z ∧ volume (frontier Z) = 0 ∧ ((∀ z ∈ V, -η ≤ φ z) ∨ ∀ z ∈ V, lab z = Z)

variable [m.AtLeastTwo]

variable (L) in
theorem exists_spanning [Fence W] (d : D ∈ poles W) (n : 0 ≤ D.deg) (B) (q : Request A W) : ∃ (r : Request A W) (k : ℕ), ∀ C : L.Fun → Prop, (∀ S, C S → Good r D B S) →
    ∃ (F : ℕ → L.Fun) (j : ℕ), j < k ∧ (∀ i < j, C (F i)) ∧ ∀ S, C S → ∃ (x : Bop K) (u : ℕ → Bop K), Shrinks x q.err ∧ (∀ i, Deep 0 (u i)) ∧
      (op x • S - ∑ i ∈ .range j, op (u i) • F i).IsBoundedByPow univ q.set fun _ => pw q.depth := by
  obtain ⟨r, k, rep⟩ := exists_repeat L d n B q
  let P (F : ℕ → L.Fun) j S := ∃ (x : Bop K) (u : ℕ → Bop K), Shrinks x q.err ∧ (∀ i, Deep 0 (u i)) ∧
    (op x • S - ∑ i ∈ .range j, op (u i) • F i).IsBoundedByPow univ q.set fun _ => pw q.depth
  refine ⟨r, k, fun C good => show ∃ F j, _ ∧ _ ∧ ∀ S, C S → P F j S from ?_⟩
  by_contra! bad
  suffices ∀ j ≤ k, ∃ F : ℕ → L.Fun, ∀ i < j, C (F i) ∧ ¬P F i (F i) from
    let ⟨F, h⟩ := this k le_rfl; let ⟨j, l, p⟩ := rep F fun j l => good _ (h j l).1; (h j l).2 p
  refine Nat.rec (fun _ => ⟨0, by simp⟩) fun j h l => ?_
  obtain ⟨F, h⟩ := h (by omega)
  obtain ⟨S, s⟩ := bad F j l fun i l => (h i l).1
  refine ⟨fun i => if i < j then F i else S, fun i l => ?_⟩
  have e (u : ℕ → Bop K) : ∑ a ∈ .range i, op (u a) • (if a < j then F a else S) = ∑ a ∈ .range i, op (u a) • F a := Finset.sum_congr rfl (by grind)
  simp only [P, e]; split
  exacts [h i ‹_›, (show j = i by omega) ▸ s]

variable (L) in
theorem exists_shrinks_smul_le [Fence W] (d : D ∈ poles W) (n : 0 ≤ D.deg) (B) (q : Request A W) (h : volume N = 0) : ∃ r : Request A W, ∃ Z ∈ 𝓝ˢ N,
    ∀ S : L.Fun, Good r D B S → ∃ x : Bop K, Shrinks x q.err ∧ (op x • S).IsBoundedByPow Z q.set fun _ => pw q.depth := by
  obtain ⟨r, k, span⟩ := exists_spanning L d n B q.half
  obtain ⟨F, j, -, -, span⟩ := span _ fun _ => id
  have := q.pos
  choose y sy Z near small using fun i => exists_near_null h (F i) q.depth (ε := q.err / 2 / (j + 1)) (by positivity)
  refine ⟨r, ⋂ i ∈ Finset.range j, Z i, (biInter_finset_mem _).2 fun i _ => near i, fun S g => ?_⟩
  obtain ⟨x, u, sx, du, le⟩ := span S g
  obtain ⟨w, sw, H⟩ := shrinks_all (.range j) (P := fun i w => (op w • op (u i) • F i).IsBoundedByPow (Z i) univ fun _ => pw q.depth)
    (fun _ _ _ h l => by simpa [mul_smul] using (Stable.le ..).smul h l) fun i _ =>
      let ⟨a, b, s, l, e⟩ := (sy i).exists_ore (deep_zero_iff.1 (du i)); ⟨a, s, by simpa [smul_smul, ← op_mul, e] using (Stable.le ..).smul (small i) l⟩
  refine ⟨_, (sx.mul sw).mono (by simp; field_simp; linarith), ?_⟩
  simpa [mul_smul, smul_sub, Finset.smul_sum] using (((Stable.le ..).smul le sw.norm_le).onto le_rfl (subset_univ (⋂ i ∈ Finset.range j, Z i))).add
    (.sum fun i m => (H i m).onto (subset_univ _) (iInter₂_subset i m))

open Classical in
theorem exists_split {lab} (h : Labels L A lab (ψ - χ)) (u : Mild A (coords m) ψ) (v : Nef A χ) (d : D ∈ poles (coords m)) (n : 0 ≤ D.deg) (B)
    (q : Request A (coords m)) : ∃ r : Request A (coords m), ∀ᶠ p in fine G, ∀ S : L.Fun, Good r D B S → S.IsBoundedByPow univ r.set (pw <| ψ ·) →
      ∃ (x : Bop K) (T : L.Fun), Shrinks x q.err ∧ T.IsSection q.set q.depth ∧ T.IsBoundedByPow univ q.set (fun z => pw (min (ψ z) (χ z - q.err))) ∧
        ∀ y ∈ L.window ×ˢ q.set, (if y.1 ∈ lab y.2 then op x • S - T else T).IsBoundedByPow (y.1 • p.1) (blob y.2 p.2) fun z => pw (χ z - q.err) := by
  obtain ⟨Y, near, y⟩ := q.interior.around
  obtain ⟨μ, μ0, b, c, c0, sub⟩ := id y
  obtain ⟨ν, ν0, le⟩ := exists_margin μ0
  obtain ⟨C, top⟩ := v.above (half_pos c0)
  obtain ⟨Ω, bΩ, big, zone, lift⟩ := exists_lift (L := L) (A := shrink A ν) (W := coords m) (Y := Y) (w := fun z => pw (χ z - q.err))
    (Nat.succ_le_succ Nat.AtLeastTwo.prop) (half_pos c0) (half_lt_self c0) ν0 (fun k => ⟨_, coord_mem k 0⟩)
    (by rw [zone_shrink]; exact ((v.period (by simp [ν0.le]) (half_pos c0)).mul (.const (pw (-q.err)))).congr fun _ _ => (pw_add ..).symm)
    ⟨_, negPower_pos (C - q.err), fun z i => by simpa using top z (A.zone_mono ν0.le le_rfl (by simpa using i))⟩ b (by simpa using sub.trans (A.zone_mono le le_rfl)) q.half.pos
  have int : Interior A (coords m) Ω := ⟨ν, ν0, bΩ, _, half_pos c0, by simpa using zone⟩
  obtain ⟨t, fin, patch, cover, fit⟩ := Potential.exists_cover bΩ (h.patch int q.pos)
  choose! aff Z meas null cases using patch
  have keeps (V i) : Keeps (pw <| ψ ·) (fun z => pw (χ z - q.err)) lab V (Z V) :=
    ⟨meas V i, fun z m => (cases V i).imp (fun h => negPower_anti (by linarith [show _ ≤ ψ z - χ z from h z m])) (· z m)⟩
  obtain ⟨r₁, N, nhds, few⟩ := exists_shrinks_smul_le L d n B (y.ask C _ q.half.pos) ((measure_biUnion_null_iff fin.countable).2 null)
  obtain ⟨k, l₁, l₂⟩ := (r₁.le_nth.and (int.ask C).le_nth).exists
  have deep (z) (i : z ∈ Ω) : pw C ≤ pw (χ z - q.err) := negPower_anti ((sub_le_self _ q.pos.le).trans (top z (A.zone_mono ν0.le le_rfl (by simpa using zone i))))
  obtain ⟨M, close, fit⟩ := Potential.fine_iff.1 fit
  have side (V) (i : V ∈ t) := nhdsSet_mono (subset_biUnion_of_mem (u := fun V => frontier (Z V)) i) nhds
  refine ⟨.nth k, ((fin.eventually_all.2 fun V i => (eventually_side L (side V i)).and (eventually_side L (frontier_compl (Z V) ▸ side V i))).prod_mk
    (((eventually_blob near).and (eventually_blob close)).filter_mono nhdsWithin_le_nhds)).mono fun p ⟨side, near', close⟩ S g obeys => ?_⟩
  obtain ⟨x₁, s₁, edge⟩ := few S (g.mono l₁)
  replace g := (Good.stable.smul (g.mono l₂) s₁.norm_le).1
  replace obeys := (Stable.le ..).smul (obeys.onto l₂.1 le_rfl) s₁.norm_le
  obtain ⟨φ, inv, an, same⟩ := exists_cut (Ω := Ω) (t := fin.toFinset) (by simpa using Potential.subset_of_around cover)
    (fun V i => have i := fin.mem_toFinset.1 i; ⟨aff V i, _, keeps V i⟩) (fun γ z i => by simp [u.inv, v.inv, h.inv, bΩ.log_ne i]) obeys (g.invariant.mono le_rfl deep)
    fun V l a => (g.near V l a).mono le_rfl fun z i => deep z (l i)
  obtain ⟨x₂, T, s₂, sec, le⟩ := lift φ inv an q.depth
  have inside := Potential.subset_of_around near
  replace same (V) (i : V ∈ t) : (T - L.only (Z V) (op x₂ • op x₁ • S)).IsBoundedByPow univ (Y ∩ V) fun z => pw (χ z - q.err) := by
    simpa [smul_sub] using (le.onto inter_subset_left le_rfl).add ((Stable.le ..).smul (same (Y ∩ V) (inter_subset_left.trans big) _ ((keeps V i).subset inter_subset_right)) s₂.norm_le)
  replace obeys := ((Stable.le ..).smul obeys s₂.norm_le).onto big le_rfl
  replace edge := ((Stable.le ..).smul edge s₂.norm_le).weaken fun z i => deep z (big i)
  refine ⟨x₁ * x₂, T, by simpa using s₁.mul s₂, sec.mono inside le_rfl, .onto (le_of_cover (Ω := Y) (t := fin.toFinset)
    (by simpa using big.trans (Potential.subset_of_around cover)) fun V i => ?_) inside le_rfl, fun z m => ?_⟩
  · rw [fin.mem_toFinset] at i
    exact sub_add_cancel T _ ▸ ((same V i).weaken (by simp)).add (((obeys.only (meas V i)).onto inter_subset_left).weaken (by simp))
  obtain ⟨V, i, j⟩ := fit _ (big (inside m.2)) _ (close _ (big (inside m.2)))
  rw [op_mul, mul_smul]
  generalize op x₂ • op x₁ • S = S at same obeys edge ⊢
  replace same := (same V i).onto (subset_inter (near' _ m.2) j) (subset_univ (z.1 • p.1))
  have part (X) (x : z.1 • p.1 ∩ X ⊆ N ∨ ∀ z ∈ V, -q.err ≤ ψ z - χ z) (o : MeasurableSet X) : (L.only X S).IsBoundedByPow (z.1 • p.1) (blob z.2 p.2) fun z => pw (χ z - q.err) :=
    (Fun.le_only o).2 (x.elim (edge.onto (near' _ m.2) ·) fun h => (obeys.onto (near' _ m.2)).weaken fun z k => negPower_anti (by linarith [h z (j k)]))
  have e : L.only (Z V) S + L.only (Z V)ᶜ S = S := by rw [← LinearMap.add_apply, ← only_union (meas V i) (meas V i).compl disjoint_compl_right]; simp
  obtain o | o := lt_or_ge p.2 0
  · exact Fun.IsBoundedByPow.empty.onto (fun _ h => o.not_ge ((norm_nonneg _).trans h)) le_rfl
  have self := j (show z.2 ∈ blob z.2 p.2 by simpa [blob])
  split
  · simpa [eq_sub_of_add_eq' e] using (part (Z V)ᶜ ((cases V i).symm.imp_left fun h _ k =>
      ((side V i).1 _ m.1 (by rwa [← h _ self]) k.1).resolve_left k.2) (meas V i).compl).sub same
  · simpa using same.add (part (Z V) ((cases V i).symm.imp_left fun h _ k => ((side V i).2 _ m.1 (by rwa [← h _ self]) k.1).resolve_left (· k.2)) (meas V i))

end SteinbergForms.Filling.Stokes
