import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.SuperharmonicLimits
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.ThreeCircles

noncomputable section
namespace SteinbergForms.Atom
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt)
open SteinbergForms.Leaf.Potential (fine around)
open Filling.Cells (apart)
open scoped MatrixGroups NNReal
set_option linter.unusedSectionVars false
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I}
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} (Y : Filled Γ V out b)
open Filling.Cells (shell)
variable {Y} [IsScaled V] [Unbounded (𝒰 : Filter I)] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G]

theorem Between.le {P Q : Set (Pt n)} {s c θ Θ α ε : ℝ} {x} {f : ℝ → Pt n → ℝ} (h : Between P Q s c x) (c0 : 0 < c) (θ0 : 0 < θ) (Θ0 : 0 ≤ Θ) (e : 0 < ε)
    (le : θ * c ≤ Θ * s) (zero : ∀ z, f 0 z = 0) (anti : ∀ t ≥ θ, θ * f t x ≤ t * f θ x) (deep : ∀ z ∈ P ∩ Q, Θ * α ≤ f Θ z + ε)
    (sub : ∀ U ⊆ P, Leaf.Affinoid U → ∀ w ∈ Schwarz.logs U, (∀ z ∈ U, w z ∈ Icc 0 Θ) → NearSub U ε fun z => -f (w z) z) : θ * α ≤ f θ x + 4 * ε := by
  obtain ⟨U, l, -, w, logs, low, bd, H⟩ := h
  obtain ⟨k, k0, rfl⟩ : ∃ k ≥ 0, k * c = Θ := ⟨Θ / c, by positivity, by field_simp⟩
  replace logs : (k * w ·) ∈ _ := Submodule.smul_mem _ k logs
  obtain ⟨z, m, edge, top⟩ := H _ ε e fun a =>
    (sub U l a _ logs fun z m => ⟨mul_nonneg k0 (bd z m).1, by grw [(bd z m).2]⟩).add_logs (g := fun z => α * (k * w z)) (Submodule.smul_mem _ α logs)
  replace top : k * w x * α ≤ f (k * w x) x + 4 * ε := by
    obtain h | ⟨h, q⟩ := edge <;> simp only [h, mul_zero, zero] at top
    exacts [by linarith, by linarith [deep z ⟨l m, q⟩]]
  have big : θ ≤ k * w x := le_of_mul_le_mul_right (by grw [le, low, mul_right_comm]) c0
  exact le_of_mul_le_mul_left (by linear_combination θ * top + anti _ big + 4 * ε * big) (θ0.trans_le big)

theorem Potentials.circles (P : Potentials Y) (S : Y.Stationary) (Z : Sized Y) : Circles Y := by
  obtain ⟨⟨𝒜, ch⟩, R, R1, ae⟩ := And.intro P.exists_charts (Z.ae_tidy S)
  obtain ⟨B, bd, inB⟩ := Z.exists_bounded R1
  obtain ⟨r, gauss, fine, r0, r1⟩ := ((Z.eventually_gaussian R1).and ((eventually_fine (ch.mem B bd)).and (Ioo_mem_nhdsGT one_pos))).exists
  filter_upwards [Atom.circles bd, Cells.shell_small bd.tame r0] with a H small
  obtain ⟨C, H⟩ := H.exists
  refine ⟨C, fun g int => (ae g int).mono fun y ⟨ty, entry⟩ U v hv d hd α θ Θ s c θ0 ⟨s0, sc⟩ le h => ?_⟩
  have c0 := s0.trans_le sc; have Θ0 := pos_of_mul_pos_left ((mul_pos θ0 c0).trans_le le) s0.le
  replace inB : ∀ᶠ i in 𝒰, (Y.pt y i).2 ∈ B := by filter_upwards [inB, entry, ty.base] with i h using h _
  have calm (t) : HasGaussianSequences Y fun i => {z ∈ shell a (Y.pt y i).2 t | z.base ∈ Y.disc i} := ⟨⟨_, max_lt r1 R1, by
    filter_upwards [inB, entry] with i m e z k
    simpa only [sub_add_cancel] using (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max (small _ m t z k.1) e)⟩,
    fun z k => gauss _ z ty.toGaussian (by filter_upwards [inB, entry, k] with i m e k using ⟨e, small _ m t _ k.1, k.2⟩)⟩
  have core {v} (test : IsTestFunctionOnLargeSet Y 𝒜 v) (h : ∀ᶠ x in Y.large, Tidy Y x → Meets Y U a c y x → Θ * α ≤ v Θ x) {L : Set G} (cL : IsCompact L) {ε : ℝ} (e : 0 < ε) :
      ∀ᶠ x in Y.large, Tidy Y x → (∀ᶠ i in 𝒰, (Y.pt x i).1 ∈ L) → Meets Y U a (s + C) y x → θ * α ≤ v θ x + 4 * ε := by
    obtain ⟨f, u, test, eq⟩ := test
    let A (i) : Set (G × Pt n) := {z | z.1 ∈ L ∧ (z.2 ∈ shell a (Y.pt y i).2 c ∧ z.2.base ∈ Y.disc i) ∧ (Y.pt y i).1⁻¹ * z.1 ∈ U ∧ f Θ i z + ε ≤ Θ * α}
    have tidy (x) (k : ∀ᶠ i in 𝒰, Y.pt x i ∈ A i) : Tidy Y x := ⟨(calm c).gaussian _ (k.mono fun _ h => h.2.1), L, cL, k.mono fun _ => And.left⟩
    obtain ⟨f', u', test', zero, huge⟩ := ch.saturate S tidy Θ0 (by
      filter_upwards [h, eq] with x h eq
      refine Ultrafilter.eventually_not.2 fun k => ?_
      linarith [h (tidy x k) (k.mono fun _ h => ⟨h.2.2.1, h.2.1.1⟩), eq (tidy x k) Θ Θ0.le,
        le_of_tendsto ((test.tendsto Θ (tidy x k)).add_const ε) (k.mono fun _ h => h.2.2.2)]) (Θ * α)
    have both := test.add test'
    filter_upwards [eq, zero] with x eq zero tx leaf meets
    rw [← eq tx θ θ0.le, ← add_zero (u θ x), ← zero tx θ θ0.le]
    obtain ⟨ρ, H, ρ0⟩ := ((H c (mod_cast c0)).and self_mem_nhdsWithin).exists
    refine ge_of_tendsto ((both.tendsto θ tx).add_const _) ?_
    filter_upwards [both.sub Θ (calm 0) cL ε e, huge, leaf, meets, inB, tx.base, ty.base, Y.disc_subset fun _ => ρ0] with i sub huge leaf meets m dx dy tiny
    obtain ⟨o, q, disc⟩ := P.disc i
    have base {z : Pt n} (h : ‖z.base - (Y.pt x i).2.base‖ ≤ Leaf.pw q) : z.base ∈ Y.disc i := by
      rw [disc] at dx ⊢; simpa using Leaf.nn_add_le (r := Leaf.pw q) h dx
    refine (H _ m s ⟨s0.le, sc⟩ _ meets.2 ((dist_eq_norm ..).ge.trans ((dist_triangle_max ..).trans (max_le (le_of_lt (tiny dx)) (Metric.mem_ball'.1 (tiny dy)).le)))
      (Leaf.pw q) (Leaf.negPower_pos _)).le (f := fun t z => (f + f') t i ((Y.pt x i).1, z)) c0 θ0 Θ0.le e le (fun _ => both.at_zero ..) (fun _ => both.anti _ _ θ0.le)
      (fun z k => ?_) fun W l aff => sub W (fine _ m W fun z k => small _ m 0 z (l k).1) aff (fun z k => (l k).imp_right base) _ leaf
    simp only [Pi.add_apply]; by_contra! lt
    linarith [test.nonneg Θ0.le i ((Y.pt x i).1, z),
      huge (_, z) ⟨leaf, ⟨k.2, base k.1.2⟩, meets.1, by linarith [test'.nonneg Θ0.le i ((Y.pt x i).1, z)]⟩]
  obtain ⟨w, test, lim⟩ := ch.defect S hd
  let L := CompactExhaustion.choice G
  filter_upwards [lim, large_proper countable_empty, eventually_countable_forall.2 fun k : ℕ × ℕ =>
    core ((ch.isTestFunctionOnLargeSet_of_mem S hv).add ((test.scale k.2.cast_add_one_pos).const_mul (inv_nonneg.2 k.2.cast_add_one_pos.le))) (by
      filter_upwards [h, lim] with x h lim t m
      grw [Pi.add_apply, Pi.add_apply, ← h m, ← (lim t).1 _ (by positivity)]; apply le_of_eq; field_simp; ring) (L.isCompact k.1) (Nat.one_div_pos_of_nat (n := k.2))]
    with x lim ⟨p, _⟩ H m
  have tx : Tidy Y x := ⟨(calm _).gaussian _ ((m.mono fun _ => And.right).and p.base), p.compact⟩
  obtain ⟨_, c, leaf⟩ := p.compact
  obtain ⟨k, l⟩ := L.exists_superset_of_isCompact c
  have T := (lim tx).2.comp ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const θ0)
  have := ge_of_tendsto' (((T.const_mul θ).const_add (v θ x)).add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 4)) fun j =>
    (H (k, j) tx (leaf.mono fun _ h => l h) m).trans_eq (by simp only [Pi.add_apply, Function.comp]; field_simp)
  linarith

end SteinbergForms.Atom
