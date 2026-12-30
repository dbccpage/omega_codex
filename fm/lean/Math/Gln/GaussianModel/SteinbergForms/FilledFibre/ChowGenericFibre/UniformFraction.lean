import Gln.GaussianModel.SteinbergForms.FilledFibre.ChowGenericFibre.SolutionToFraction
import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.Product
import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.Quotient

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory MulOpposite Stokes Stokes.Make
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt Setting Rim Roots)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {Y : Set (Pt (m + 1))} {Q : Problem K (m + 1) G} {c : Rim}
  {α β κ θ δ ε η μ w N : ℝ}
open Limit (Common Outline Level)

theorem vertex_gauss (P : Outline) : P.vertex (m := m) (1, 0) = gauss m := by
  simp only [Outline.vertex, gauss, Leaf.Vertex.mk.injEq, and_true]; constructor <;> ext : 2 <;> simp [P.round_zero]

theorem product_level {D F Y n B f} {C : Common L} {P : Outline} (h : OnDiscs L A (coords m) D F n Y B f) (i : P.area.centre ∈ A.set (1 / (n + 1)))
    (d : D ∈ poles (coords m)) {g : Equiv.Perm Site} (fix : ∀ s ∈ L.sites, g s = s) (o : ∀ x, (g • f.1 x).On (C.room 4)ᶜ) :
    Level.Eventually C P fun N => Product (coords m) F P N.depth n (C.room 4) N.cut (N.integral (1, 0) D) Y B (g • f.1, f.2) := by
  refine (h P i).mono fun q ⟨V, θ, δ, p, inn, h⟩ => .of_forall fun X => ?_
  filter_upwards [P.eventually_zone ((fence_wallsOf (coords m)).symm ▸ inn), tendsto_natCast_atTop_atTop.eventually_ge_atTop θ,
    ((tendsto_const_div_atTop_nhds_zero_nat C.unit⁻¹).comp (tendsto_add_atTop_nat ⌈C.unit⁻¹⌉₊)).eventually_le_const p] with Q sub big small x y
  let N : Level C P := ⟨q, X, Q, x, y⟩
  obtain ⟨a, b, r⟩ := N.exists_cut.choose_spec
  have s := N.sharp (1, 0) (support_wallsOf.2 d)
  exact h fix o (C.sites_subset 1) (C.room.mono (by simp)) (C.countable 4) ((C.infinite 1).mono (sdiff_subset_sdiff_left (C.room.mono (by simp)))) a b
    (r.symm ▸ (⟨div_pos (inv_pos.2 C.unit_pos) N.copies_pos, small⟩ : C.unit⁻¹ / N.copies ∈ Ioc 0 δ) : N.exists_cut.choose.rank ∈ _)
    ⟨N.on_integral _, s.cut, s.isSection.mono sub (by simpa), s.le.mono (subset_univ _) sub fun z j => by simp [P.weight_gauss (inn.1.log_ne j), ordAt_eq_low, N]⟩

variable (A c μ) in
def plate : Set (Roots ℂ_[ℓ]) := {y ∈ A.set μ | ‖y - c.centre‖₊ ≤ Leaf.pw c.depth}

theorem plate_mem (h : A.Holds μ c) : plate A c μ ∈ generic c := inter_mem (generic_holds h) ((generic_mem c c.centre).mono fun _ e => e.trans_le (by simp [Rim.size]))

theorem eventually_plate (h : Leaf.Bounded Y) : ∀ᶠ r in 𝓝[>] 0, ∀ z ∈ Y, ∀ y, Cells.apart z y ≤ r → (y.base ∈ plate A c μ ↔ z.base ∈ plate A c μ) := by
  obtain ⟨r, a, p, l⟩ := ((eventually_disc A μ).and (Ioc_mem_nhdsGT (NNReal.coe_pos.2 (Leaf.negPower_pos c.depth)))).exists
  have k {x y} (e : ‖y - x‖ ≤ r) (i : x ∈ plate A c μ) : y ∈ plate A c μ := ⟨a x i.1 y e, NNReal.coe_le_coe.1 (by simpa using Local.add_le (e.trans l) (NNReal.coe_le_coe.2 i.2))⟩
  exact (Cells.base_near h.tame p).mono fun _ h z i y e => ⟨k ((norm_sub_rev ..).trans_le (h z i y e)), k (h z i y e)⟩

theorem exists_around (p : 0 < μ) (h : A.Holds μ c) (pβ : 0 < β) (pw : 0 < w) : ∃ (B : Leaf.Annulus) (γ : ℝ), 0 < γ ∧ B.set 0 ⊆ A.set γ ∧ plate A c μ ⊆ B.set γ ∧
    ∀ y ∈ B.set 0, -w ≤ baseWeightValuation y (.single c β) + -(β * c.depth) := by
  classical
  obtain ⟨γ, pγ, l⟩ := exists_rat_btwn (lt_min (half_pos p) (lt_min (div_pos pw pβ) (Rat.cast_pos.2 c.pos)))
  simp only [lt_min_iff, lt_div_iff₀ pβ] at l
  obtain ⟨B, s, x, y, z⟩ := Stage.Making.exists_inside A c.centre (d := c.depth - γ) (A.holes.image fun h => (h.1, h.2 - γ)) (by rify; linarith) (fun y u v =>
    ⟨sub_sub_sub_cancel_right y A.centre c.centre ▸ Leaf.nn_sub_le (r := Leaf.pw (A.depth + γ))
      (u.trans (Leaf.negPower_anti (by push_cast; linarith [Leaf.negPower_le_negPower.1 (le_sup_right.trans h.1)]))) ((le_sup_left.trans h.1).trans (Leaf.negPower_anti (by linarith))),
      fun k i => by simpa using v _ (Finset.mem_image_of_mem _ i)⟩) pγ
  refine ⟨B, γ, pγ, s, ?_⟩
  simp only [Leaf.Annulus.set, x, y, z]
  refine ⟨fun _ i => ⟨by simpa using i.2, Finset.forall_mem_image.2 fun k j => le_trans (Leaf.negPower_anti (by push_cast; linarith)) (i.1.2 k j)⟩, fun y i => ?_⟩
  have := Leaf.Potential.log_le_log₂ (size_pos c y) (max_le i.1 (Leaf.negPower_anti (by push_cast; linarith)))
  simp at this ⊢; nlinarith

theorem low_pole (p : 0 ≤ w) {z : Pt (m + 1)} (o : Roots.log z.base ≠ 0) : low z (w • border m) ≤ low z (pole m w) ∧ low z (pole m w) ≤ 0 := by
  have h (k i) := mul_nonpos_of_nonneg_of_nonpos p (Leaf.Potential.log_nonpos_of_le_one ((Finset.le_sup (f := fun i => z.wall k (Pi.single i 1)) (Finset.mem_univ i)).trans (Leaf.Shtuka.sup_wall o k).le))
  simp only [border, pole, Finset.smul_sum, map_sum, Finsupp.smul_single, smul_eq_mul, mul_one, low, Finsupp.linearCombination_single]
  exact ⟨Finset.sum_le_sum fun k _ => (Fin.sum_univ_succ _).trans_le (add_le_of_nonpos_right (Finset.sum_nonpos fun _ _ => h k _)), Finset.sum_nonpos fun k _ => h k 0⟩

variable (b A Q c α κ ε w N) in
structure Round (C : Common L) (T : Set Site) (U : Set (Roots ℂ_[ℓ])) (F : ℕ → ℝ) (𝒟 : Finset (Divisor (m + 1))) (n : ℕ) (a : G × Pt (m + 1) → Bop K) (p : Set G × ℝ) : Prop where
  pos : p.1 ∈ 𝓝 1 ∧ 0 < p.2
  «on» (x) : (a x).On (Q.sites \ Q.free ∪ T)
  new (x) : Q.new * a x = a x
  deep (x) : Deep (low x.2 (pole m w) - 1 / (n + 1)) (a x)
  near (x y γ) : x.2 ∈ region A (coords m) n → y.2 ∈ region A (coords m) n → (L.toG γ * x.1)⁻¹ * y.1 ∈ p.1 → Cells.apart y.2 (L.toSL γ • x.2) ≤ p.2 →
    Small n (1 / (n + 1)) (a y - a x)
  acts : ∀ D ∈ 𝒟, ∀ P : Outline, P.area.centre ∈ U → Level.Eventually C P fun N =>
    Product (coords m) (D + w • border m) P N.depth n (C.room 4) N.cut (N.integral (1, 0) D) (b.home ×ˢ region A (coords m) n) (w + 4) (a, p)
  affords : ∀ j ≤ n, ∀ θ ∈ Ioc (0 : ℝ) n, ∀ x ∈ b.home ×ˢ region A (coords m) j, x.2.base ∈ U →
    Q.Affords j N θ (((N + 1) * κ + ε) * θ + F j) (low x.2 (pole m w)) x (a x)
  long : Long b {z ∈ region A (coords m) n | z.base ∈ U} c 1 (α - ε) a

theorem product_mono {W : Walls m} {F P q n k T e Y Y' B f} {S : L.Fun} (h : Product W F P q k T e S Y B f) (l : n ≤ k) (s : Y' ⊆ Y) : Product W F P q n T e S Y' B f :=
  fun V θ i => let ⟨S, y, a, b, r, h⟩ := h V θ i
  ⟨S, y, a, b, r.trans (by have := e.rank_nonneg; gcongr), fun x j => (h x (s j)).imp fun _ h =>
    ⟨⟨h.1.1, h.1.2, h.1.3.trans (by gcongr)⟩, h.2.of_le .rfl .rfl (mod_cast l)⟩⟩

theorem low_empty {φ : L.Fun} {Z t} (h : ∀ z, z ∉ Y) : Cells.Low φ Z Y t := (φ.exists_le.choose_spec).mono (subset_univ _) (subset_univ _) fun z i => (h z i).elim

theorem eventually_modulus {ψ} : ∀ᶠ f in fractions A b ψ, f.2.1 ∈ 𝓝 1 ∧ 0 < f.2.2 :=
  fractions_iff.2 (.of_forall fun _ _ _ _ _ _ _ => .of_forall fun t _ _ => ⟨t.leaves_mem, t.modulus_pos⟩)

theorem eventually_stocked_neBot (s : Stock L b.home) (p : 0 < μ) (h : A.Holds μ c) : HoldsForStageData b A Q fun {_ Y} _ => (stocked Y s c).NeBot :=
  ⟨1, one_pos, (stocked_neBot s p h).mono fun _ h Y l _ _ _ _ _ => .of_forall fun _ => h Y l⟩

theorem eventually_exists_deep_fraction {ψ} (h : Mild A (coords m) ψ) (n) (p : 0 < η) : HoldsForStageData b A Q fun {_ Y} t => region A (coords m) n ⊆ Y ∧ t.err ∈ Ioo 0 η ∧ t.loss ∈ Ioo 0 η ∧
    ∀ {S v}, Ripe A (coords m) t.quality ψ S → Deep 0 v → ∀ x, Deep (ψ x.2 - 2 * η) (t.fractionData.frac v x S) := by
  refine ⟨1, one_pos, (eventually_ge_atTop n).mono fun k l Y sub int _ _ _ _ => ?_⟩
  filter_upwards [eventually_err p, eventually_read int h p] with t e read
  refine ⟨(region_mono l).trans sub, e.1, ⟨e.2.1.1, e.2.2⟩, fun {S v} r d x => ?_⟩
  by_cases i : x.2 ∈ Y
  exacts [t.fractionData.frac_eq i v S ▸ t.fractionData.fractionConstruction.deep_frac _ d (read r _) (by dsimp only; linarith [e.2.2]), t.fractionData.frac_of_not i v S ▸ .zero]

set_option maxHeartbeats 600000 in
theorem Uniform.exists_round {𝒬} (h : Uniform L.toG L.toSL univ 𝒬) (C : Common L) (s : Stock L b.home) {ν : ℚ≥0} (pν : (0 : ℝ) < ν) (pμ : 0 < μ)
    (holds : (shrink A ν).Holds μ c) (pε : 0 < ε) : ∃ U ∈ generic c, ∃ N ≥ 1, N = overshoot m (ε / 2) ∧ ∃ w₀ > 0, ∀ Q ∈ 𝒬, ∀ {α κ T}, Q.Fills univ α κ → 0 ≤ κ → Disjoint Q.sites (C.room 4) →
      T.Infinite → Disjoint (C.room 4 ∪ Q.sites) T → ∃ F, ∀ (𝒟 : Finset _) n, (∀ D ∈ 𝒟, D ∈ poles (coords m) ∧ D.Ample) →
        ∃ a p, Round b (shrink A ν) Q c α κ ε (w₀ * Q.scale) N C T U F 𝒟 n a p := by
  classical
  obtain ⟨U, mU, N, pN, eN, w₀, pw, H⟩ := h.exists_fibre C.two (fun _ _ => trivial) s pμ holds (half_pos pε)
  refine ⟨_, inter_mem mU (plate_mem holds), N, pN, eN, w₀, pw, fun Q q α κ T fills pκ dj iT dT => ?_⟩; clear eN
  replace pw := mul_pos pw Q.scale_pos; replace pN : 0 < N := one_pos.trans_le pN
  obtain ⟨F, H⟩ := H Q q fills pκ le_rfl
  generalize w₀ * Q.scale = w at *
  refine ⟨(F · + 3), fun 𝒟 n h𝒟 => ?_⟩
  obtain ⟨β, pβ, H⟩ := H n
  obtain ⟨B, γ, pγ, sub, sup, hilly⟩ := exists_around pμ holds pβ pw
  have e : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  have bd := (interior_region (A := shrink A ν) (W := coords m) n).choose_spec.2.1
  have int : Interior B (coords m) {z ∈ region (shrink A ν) (coords m) n | z.base ∈ plate (shrink A ν) c μ} :=
    ⟨γ, pγ, bd.subset (sep_subset ..), 1 / (n + 1), by positivity, fun _ i => ⟨sup i.2, i.1.1.2⟩⟩
  have flat {z : Pt (m + 1)} (i : z.base ∈ plate (shrink A ν) c μ) : level w (.single c β) (-(β * c.depth)) z = low z (pole m w) := by simp [level, Rim.size, i.2]
  obtain ⟨k, lk, big, margin⟩ := ((eventually_ge_atTop n).and (int.eventually.and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pγ))).exists
  have freq := HoldsForStageData.frequently (b := b) (Q := Q) (χ := (low · (w • border m) - w)) (p := fun a => (∀ x, (Q.new * a x = a x ∧ (a x).On Q.freeᶜ) ∧
      Deep (level w (.single c β) (-(β * c.depth)) x.2 - 1 / (n + 1)) (a x)) ∧ Long b (region (shrink A ν) (coords m) n) c 1 (α - ε) a ∧
      ∀ j ≤ n, ∀ θ ∈ Ioc (0 : ℝ) n, ∀ x ∈ b.home ×ˢ region (shrink A ν) (coords m) j, x.2.base ∈ U ∩ plate (shrink A ν) c μ →
        Q.Affords j N θ (((N + 1) * κ + ε) * θ + (F j + 3)) (low x.2 (pole m w)) x (a x)) C.two pν (by
    refine ((H.and (eventually_long C.two s pμ holds (w := w) (generic_single c β) one_pos (half_pos pε))).and
      (eventually_exists_deep_fraction (mild_level w (.single c β) (-(β * c.depth))) n (lt_min (half_pos e) (div_pos (half_pos pε) (add_pos pN one_pos))))).and
      (eventually_stocked_neBot s pμ holds) |>.mono fun t dj ⟨⟨⟨H, long⟩, sub, err, loss, deep⟩, _⟩ => ?_
    obtain ⟨X, ⟨S, sol, mean, costs⟩, long⟩ := (H.and long).exists
    obtain ⟨v, ov, dv, long⟩ := long S sol
    obtain ⟨makes, new⟩ := sol.frac dj ov dv
    have l₁ := min_le_left (1 / (n + 1 : ℝ) / 2) (ε / 2 / (N + 1)); have l₂ := (lt_div_iff₀ (add_pos pN one_pos)).1 (lt_min_iff.1 err.2).2
    refine ⟨_, ⟨_, fun z i => ?_, makes⟩, fun x => ⟨new x, (deep sol.toRipe dv x).mono⟩, long.mono sub (by linarith) fun _ _ => rfl, fun j l θ k x i u Λ inst => ?_⟩
    · rw [level]; linarith [hilly _ i, (low_pole pw.le (log_ne_of_mem i le_rfl)).1]
    have i' := region_mono l i.2
    have := (costs j l θ k).affords sol dj dv pN.le k.1.le ⟨i.1, sub i', i.2, u.1⟩ Λ inst
    rw [flat u.2, max_eq_right (low_pole pw.le (bd.log_ne i')).2] at this
    have one : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    linarith [loss.2, mul_lt_mul_of_pos_left l₂ k.1, show t.loss * t.err ≤ 1 from (mul_le_of_le_one_left err.1.le (by linarith [loss.2])).trans (by linarith [err.2])])
    (dj.mono_right (C.sites_subset 4)) pγ sub int
  obtain ⟨f, ⟨a, ⟨ha, long, aff⟩, V, sV, eq⟩, ⟨⟨S, sS, cS, oS⟩, pos⟩, near, acts⟩ := (freq.and_eventually <| (eventually_sites.and eventually_modulus).and <|
    (eventually_near (fun _ => mild_low (Submodule.smul_mem _ w border_mem) w) ⟨_, int, n, _, e⟩).and <| (𝒟.eventually_all
      (p := fun D => OnDiscs L B (coords m) D (D + w • border m) k (b.home ×ˢ region B (coords m) k) (w + 4))).2 fun D i =>
      (eventually_onDiscs B C.two b (h𝒟 D i).1 (h𝒟 D i).2 pw.le k).elim fun _ h => h.2.mono fun _ h => h _ D (h𝒟 D i).1 rfl fun _ i => ⟨i, rfl⟩).exists
  clear freq H
  obtain ⟨g, fix, into⟩ := Limit.exists_perm_into (T := T) (L.countable.union Q.countable) (cS.mono (sdiff_subset (t := Q.free)))
    (by rwa [(dT.mono_left (union_subset_union_left _ (C.sites_subset 4))).symm.sdiff_eq_left])
  have all {p : Bop K → Prop} (x) (z : p 0) (h : p (a x)) : p (f.1 x) := by rw [eq, indicator]; split <;> assumption
  have same {x} (i : x.2 ∈ region (shrink A ν) (coords m) n) (j : x.2.base ∈ plate (shrink A ν) c μ) : f.1 x = a x := eq ▸ indicator_of_mem (mem_preimage.2 (sV ⟨i, j⟩)) _
  have on (x) : (g • f.1 x).On (Q.sites \ Q.free ∪ T) :=
    (((oS x).inter (all (p := Bop.On _) x .zero (ha x).1.2)).perm g).mono (into.trans (union_subset_union_left _ fun _ i => ⟨i.2.resolve_left (sS i.1.1), i.1.2⟩))
  obtain ⟨r, close, pr⟩ := ((eventually_plate (A := shrink A ν) (c := c) (μ := μ) bd).and (Ioc_mem_nhdsGT pos.2)).exists
  refine ⟨fun x => if x.2.base ∈ plate (shrink A ν) c μ then g • f.1 x else 0, (f.2.1, r), ⟨pos.1, pr.1⟩, fun x => by split; exacts [on x, .zero], fun x => ?_, fun x => ?_,
    fun x y γ i j u v => ?_, fun D i P cen => ?_, fun j l θ k x i u => ?_, long.mono (sep_subset ..) le_rfl fun x i => by simp [i.2.2.2, same i.2.1 i.2.2.2]⟩
  · split; swap; simp
    simpa [Q.on_new.fixed fun s i => fix s (.inr i.1)] using congr(g • $(all (p := fun z => Q.new * z = z) x (mul_zero _) (ha x).1.1))
  · split; swap; exact .zero
    exact (all (p := Deep _) x .zero (flat ‹_› ▸ (ha x).2)).perm g
  · have k := close _ j _ v; rw [base_move] at k
    by_cases z : y.2.base ∈ plate (shrink A ν) c μ
    exacts [by simpa [k, z, smul_sub] using (near x y γ ⟨i, k.2 z⟩ ⟨j, z⟩ u (v.trans pr.2)).perm g, by simpa [k, z] using Deep.zero.small (K := K) e.le]
  · obtain ⟨ρ, disc, pρ, lρ⟩ := ((eventually_disc (shrink A ν) μ).and (Ioc_mem_nhdsGT (NNReal.coe_pos.2 (Leaf.negPower_pos c.depth)))).exists
    filter_upwards [product_level (C := C) (acts D i) (set_anti _ margin (sup cen.2)) (h𝒟 D i).1 (fun s i => fix s (.inl i))
      fun x => (on x).mono (union_subset (sdiff_subset.trans dj.subset_compl_right) (dT.mono_left subset_union_left).subset_compl_left),
      P.tendsto_pw_rim_depth.eventually (Ioc_mem_nhdsGT pρ)] with q h small
    refine h.mono fun _ h => h.mono fun _ h x y V θ inn => ?_
    obtain ⟨S, y, u, v, rank, h⟩ := product_mono (h x y) lk (prod_mono_right big) V θ inn
    refine ⟨S, y, u, v, rank, fun x i => ?_⟩
    by_cases j : x.2.base ∈ plate (shrink A ν) c μ
    · simp only [j, ↓reduceIte]; exact (h x ⟨i.1, i.2, j⟩).imp fun _ => .imp_right (·.of_le .rfl (fun _ => .imp_left (le_trans · pr.2)) le_rfl)
    refine ⟨1, ⟨.one, .one, by simpa using e.le⟩, low_empty fun z k => j ((close _ i.2 z k.1).1 ?_)⟩
    have d := (P.mem_disc.1 k.2).trans small.2
    exact ⟨disc _ cen.2.1 _ d, NNReal.coe_le_coe.1 (by simpa using Local.add_le (d.trans lρ) (NNReal.coe_le_coe.2 cen.2.2))⟩
  · simpa only [u.2, ↓reduceIte, same (region_mono l i.2) u.2] using (aff j l θ k x i u).perm fun s i => fix s (.inr i)

end SteinbergForms.Filling.Chow
