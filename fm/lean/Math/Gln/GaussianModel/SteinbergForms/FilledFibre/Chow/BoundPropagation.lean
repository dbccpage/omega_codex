import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.Frame

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory MulOpposite Stokes Stokes.Make SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (Deep IsProj)
open SteinbergRankThree (Bop AdicField)
open SteinbergForms.Leaf (Pt Setting Rim Roots Shrinks)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {c : Rim} {μ ε : ℝ}
  {Q : Problem K (m + 1) G} {𝒟 : Set (Pt (m + 1))} {α κ N : ℝ} {U : Set (Roots ℂ_[ℓ])}

theorem pair_le_pair {e a a' u u' : Bop K} {Λ : K.Mod Unit} {θ t t' : ℝ} (big : ball 0 ≤ Λ) (h : a.lattice ≤ a'.lattice) (k : twist t u.lattice ≤ twist t' u'.lattice ⊔ ball θ) :
    pair e Λ θ t a u ≤ pair e Λ θ t' a' u' := by
  have w (x : Bop K) := x.lattice_within
  refine (len_mono_left (Y := ((1 - e) * a').lattice ⊔ twist t' u'.lattice ⊔ ball θ) (by grw [Bop.lattice_mul, Bop.lattice_mul, h, k, sup_assoc]) _).trans ((len_sup_le ..).trans ?_)
  rw [len_of_le (Y := ball θ) (by simpa using (twist θ).mono big), add_zero]; rfl

set_option maxHeartbeats 800000 in
theorem Uniform.exists_spread {𝒬} (h : Uniform L.toG L.toSL 𝒟 𝒬) (dom : ∀ z : Pt (m + 1), z.base ∈ A.set 0 → z ∈ 𝒟) (b : Stage.Back L) (pμ : 0 < μ) (holds : A.Holds μ c)
    (gen : U ∈ generic c) (Φ) {τ : ℝ} (s0 : 0 < τ) (k0 : 0 ≤ κ) (N0 : 0 < N) (j : ℕ) : ∃ Z ⊆ {z ∈ A.zone μ (coords m) 1 | z.base ∈ U}, Leaf.Bounded Z ∧ ∃ C F,
      ∀ {Q : Problem K (m + 1) G} {α}, Q.Member 𝒬 𝒟 Φ τ α κ →
      ∀ {θ M w β β₁ u u₁}, 0 < θ → 0 ≤ M → 0 ≤ w → 0 ≤ β c → (∀ r ≠ c, β r ≠ 0 → A.Misses r) → (∀ r, β₁ r < 0 → A.Misses r) →
      (∀ z : Pt (m + 1), level w β u z ≤ level w β₁ u₁ z ∧ (z.base ∉ A.set μ → level w β u z + θ ≤ level w β₁ u₁ z)) → HoldsForStageData b A Q fun t => ∀ S, Solution t Q (level w β₁ u₁) S →
        JetColengthLeCost t Q (level w β u) S Z C N θ (κ * ((N + 1) * θ) + M) → JetColengthLeCost t Q (level w β u) S (region A (coords m) j) j N θ (κ * ((N + 1) * θ) + M + F) := by
  classical
  obtain ⟨ν, ν0, bK, cK, pK, zK⟩ := interior_region (A := A) (W := coords m) j
  obtain ⟨γ, g0, lγ⟩ := exists_margin (lt_min ν0 (half_pos pμ))
  obtain ⟨l₁, l₂⟩ := le_min_iff.1 lγ
  replace zK : region A (coords m) j ⊆ (shrink A (γ + γ)).zone 0 (coords m) cK := by simpa using zK.trans (A.zone_mono l₁ le_rfl)
  have sets : (shrink A (γ + γ)).set (-γ) = A.set γ := by simp
  have sub := sets.le.trans (set_anti A g0.le)
  obtain ⟨B₂, sub₂, bd, maxim⟩ := maximum (shrink A (γ + γ)) (cocompact L) bK (μ := μ - (γ + γ)) (by linarith)
  obtain ⟨a⟩ := h.nonempty_atlas (fun z i => dom z (sub i)) (neg_lt_zero.2 g0) b.isOpen ⟨_, b.mem_baseRegion 1⟩ (region_subset_window b) bd
  obtain ⟨C, ctl, lC, C0, lj⟩ := ((a.controls _ a.bounded).and ((eventually_ge_atTop a.const).and ((eventually_ge_atTop 0).and (eventually_ge_atTop (j : ℝ))))).exists
  obtain ⟨⟨D, D0, maxim⟩, F, F0, old⟩ := And.intro (maxim _ a.fine) (exists_ge_ge 0 (Φ (a.hull ∩ 𝒟) C))
  obtain ⟨P, prim, piece⟩ := Schwarz.exists_piece _ (inter_mem (generic_zone (m := m) holds) (tendsto_generic c gen))
  refine ⟨a.hull ∩ _, inter_subset_right, a.bounded.subset inter_subset_left, C, F + D * (τ * C + 5 * τ) + τ, fun {Q α} member θ M w β β₁ u u₁ t0 M0 w0 mass flat nef steep => ?_⟩
  replace old := member.old a.bounded old
  obtain ⟨q, rfl, -⟩ := member
  obtain ⟨r, ⟨r0, lK⟩, maxim⟩ := maxim ((N + 1) * θ) cK pK (Q.scale * C + 5 * Q.scale) (by positivity)
  have fin := a.finite r; have plain := a.plain r r0; have hull := sUnion_subset fun U u => (plain U u).2.2
  obtain ⟨bY, e, e0, zone⟩ := inner_sUnion fin fun U u => (plain U u).2.1
  have int : Interior A (coords m) (⋃₀ a.charts r) := ⟨γ, g0, bY, e, e0, fun _ i => ⟨sets.le (zone i).1, (zone i).2⟩⟩
  have wt (U) (u : U ∈ a.charts r) := (plain U u).1.isWeight (b := β) (plain U u).2.1 w0 fun x l y i => flat x (fun e => (e ▸ l).not_ge mass) l.ne y (sub i)
  obtain ⟨B, bound, B0⟩ := ((fin.eventually_all.2 fun U u => let ⟨B, h⟩ := (wt U u).bdd; (eventually_ge_atTop B).mono fun _ l z i => (h z i).trans l).and (eventually_gt_atTop 0)).exists
  have depth : (N + 1) * θ ∈ Ioc 0 ((N + 1) * θ) := ⟨by positivity, le_rfl⟩
  refine ⟨1, one_pos, int.eventually.mono fun _ big Y l _ R _ _ dZ => ?_⟩
  filter_upwards [eventually_fraction (Ψ := (weight w β · - u)) (B := B + |u|) fin (fun U u => ⟨(plain U u).1, (wt U u).add (.const _)⟩) int (big.trans l)
    (fun z ⟨U, u, i⟩ => by grw [abs_sub, bound U u z i]) (by positivity) depth.1.le s0, eventually_region int 0,
    of_radius (fin.eventually_all.2 fun U u => ((plain U u).1.isWeight (b := β₁) (plain U u).2.1 w0 fun x l y i => nef x l y (sub i)).eventually (plain U u).1.affinoid)]
    with T frac ⟨reg, _⟩ same S sol costs x home iK Λ inst
  have eqn {z b u} (i : z ∈ ⋃₀ a.charts r) := level_eq (w := w) (b := b) (a := u) (bY.log_ne i)
  obtain ⟨X, rank, eq, reads⟩ := frac Q dZ (sol.off.mono (by sites)) sol.cut sol.isSection ((sol.le.onto reg).weaken fun z i => Leaf.negPower_anti (eqn i ▸ (steep z).1))
  replace reads := reads _ _ le_rfl le_rfl
  have Nθ := mul_pos N0 t0; have κθ := mul_nonneg k0 depth.1.le; have lu := le_abs_self u
  have mem := a.covers r r0 (Schwarz.zone_subset sub₂ lK ⟨iK, zK iK⟩)
  have fill := X.fill (t := weight w β x.2.1 - u - -(N * θ)) home mem (Q.ball_le inst) le_rfl
  have top := X.le_sup (γ := 1) (z := x.2.1) (y := -(N * θ)) le_rfl depth (by linarith) home (by simpa using mem) (by simpa using Q.mono lj inst)
  have shift {z} (i : z ∈ ⋃₀ a.charts r) : N * θ - level w β u z = weight w β z - u - -(N * θ) := by rw [eqn i]; ring
  rw [map_one, one_smul, Fraction.cost, div_le_iff₀' X.pos] at top
  rw [← rank, ← (eq x home mem).1, ← (eq x home mem).2, shift mem]
  grw [fill, top, mul_comm Q.scale X.rank, ← mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_of_le_sub_right ((maxim (V := {c}) (b := β) (w := w) (t := X.rank⁻¹) (F := fun _ => P) (f := X.sup (⋃₀ a.charts r) C ((N + 1) * θ) (-(N * θ)))
    (L := κ * ((N + 1) * θ) + M + F) ⟨.inl ⟨rfl, rfl⟩, by simp, by simpa using ⟨holds_shrink holds (by simp), mass⟩, fun x i => or_iff_not_imp_left.2 fun n =>
      .inl fun y k => flat x (by simpa using n) (by simpa using i) y (sub (set_anti _ (by simp [g0.le]) k))⟩ (fun _ _ => prim)
    (forall_mem_range.2 fun γ _ => X.sup_smul γ) (fun W i zone => ?_) (fun z => (Real.sSup_le (X.le_of_mem_leafColengthSetCost le_rfl depth (by linarith)) depth.1.le).trans (by linarith))
    (fun z i => Or.rec (fun n => ?_) fun ⟨c, j, k⟩ => ?_) _ ⟨iK, zK iK⟩).trans (by linarith))) X.pos.le
  · exact ((X.rough le_rfl depth (ctl Q q r r0 _ hull) le_rfl (by simp [weight_smul]) C0 s0 (H := (weight w β · + (N * θ - u))) le_rfl lC (fun U u => ⟨(wt U u).add (.const _),
      fun z i => by linarith [neg_le_of_abs_le (bound U u z i)]⟩) (by simp [weight_smul]) (fun _ _ => by linarith) (a.reach r r0 W i zone)).add
      (.const (-(X.rank⁻¹ * (N * θ - u)))) (by linarith)).congr fun z _ => by rw [show weight w β z - u - (weight w β z + (N * θ - u)) = -(N * θ) by ring]; ring
  · refine (reads.sup_le (t := θ) dZ le_rfl (add_nonneg κθ F0) (fun z i g => old z ⟨hull i, dom z (sub (zone i).1)⟩ g _ depth.1) (by linarith) (by linarith) fun δ j g i => ?_).trans (by linarith)
    obtain ⟨W, o, k⟩ := id j
    have := (steep (L.toSL δ • z)).2 (by simpa using n)
    rw [← one_mul (X.b ..)]; refine (reads g i _ j).2 1 _ .one ?_
    rw [Setting.left_one]; rw [eqn j, eqn j] at this
    exact sol.le.mono (subset_univ _) (fun y d => reg ⟨W, o, (same W o _ k y d).1⟩) fun y d => by rw [eqn ⟨W, o, (same W o _ k y d).1⟩, (same W o _ k y d).2]; exact Leaf.negPower_anti (by linarith)
  refine Real.sSup_le ?_ (by linarith)
  rintro _ ⟨δ, mem, g, home, Λ, inst, rfl⟩
  have := costs (g, ⟨_, l (big mem)⟩) home ⟨hull mem, piece (by simpa [Finset.mem_singleton.1 j] using k)⟩ Λ inst
  rw [← rank, ← (eq _ home mem).1, ← (eq _ home mem).2, shift mem] at this
  exact ((div_le_iff₀' X.pos).2 ((pair_le_pair (Q.ball_le inst) (X.le home mem).1 le_sup_left).trans this)).trans (by linarith)

theorem Solution.exists_copy {R Y ψ} {t : AffinoidFractionData b R A Y} {S} (h : Solution t Q ψ S) (d : Disjoint Q.sites (R.all ∪ R.far)) (T : L.Fun)
    {V : Set Site} (v : V.Countable) (l : V ⊆ (Q.free ∪ R.far)ᶜ) :
    ∃ g k, (∀ s ∈ R.all ∪ V, g s = s) ∧ (L.copy g k).map S = S ∧ ((L.copy g k).map T).On (Q.free ∪ R.far)ᶜ := by
  obtain ⟨⟨Z, z, o⟩, W, w, k⟩ := And.intro S.exists_on T.exists_on
  have := R.isSwap.disjoint; have := Q.subset
  obtain ⟨g, fix, far⟩ := exists_away ((R.isSwap.left.union v).union (z.mono (inter_subset_left (t := (Q.free ∪ R.far)ᶜ)))) w
    ((Q.countable.mono this).union R.isSwap.right) (by sites)
  have f (s) (i : s ∈ L.sites) := fix s (.inl (.inl (R.subset (R.sites i))))
  exact ⟨g, f, fun s i => fix s (.inl i), (o.inter h.off).copy_eq f fun s i => fix s (.inr i), ((L.copy g f).on_iff.2 k).mono (far.trans subset_union_left)⟩

end SteinbergForms.Filling.Chow
