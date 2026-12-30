import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.AbsoluteError
import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.Generators

noncomputable section
namespace SteinbergForms.Filling.Stokes.Make
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small IsProj)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Filling.Stage (Back SectionFractionData Blocks mix)
open Cells (apart above)
open SteinbergForms.Leaf.Potential (lg)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {Y : Set (Pt (m + 1))}
  {V : Finset Rim} {A₀ : Leaf.Annulus} {b : Back L} {D E F : Divisor (m + 1)} {μ ν ε δ h : ℝ} {Y₁ : Set (Pt (m + 1))} {β : Rim →₀ ℝ} {ψ ψ₁ : Pt (m + 1) → ℝ}

def Carried (O : Set G) (Y : Set (Pt (m + 1))) (F : Divisor (m + 1)) (θ : ℝ) (a : G × Pt (m + 1) → Bop K) (p : Set G × ℝ) (ε : ℝ) (S : L.Fun) : Prop :=
  ∃ (x : Bop K) (S₀ S' : L.Fun), Shrinks x ε ∧ Cells.Low (op x • S - S₀) univ Y θ ∧ S'.IsSection Y θ ∧ (S'.IsBoundedByPow univ Y fun z => Leaf.pw (low z F)) ∧
    ∀ y ∈ O ×ˢ Y, Weak (y.1 • p.1) (blob y.2 p.2) ε (Leaf.pw θ) (L.left (a y) S₀ - S')

namespace Carried
variable {O : Set G} {θ : ℝ} {a : G × Pt (m + 1) → Bop K} {p : Set G × ℝ} {S T : L.Fun} {x : Bop K}

protected theorem zero : Carried O Y F θ a p 0 (0 : L.Fun) := ⟨1, 0, 0, .one, by simpa using .zero, .zero, .zero, fun _ _ => .of_le (by simpa using .zero) le_rfl⟩

theorem mono (l : ε ≤ δ) : Carried O Y F θ a p ε S → Carried O Y F θ a p δ S
  | ⟨_, _, _, s, a, c, d, w⟩ => ⟨_, _, _, s.mono l, a, c, d, fun y i => (w y i).mono l le_rfl⟩

theorem of_near (h : Shrinks x δ) (l : Cells.Low (op x • S - T) univ Y θ) : Carried O Y F θ a p ε T → Carried O Y F θ a p (δ + ε) S
  | ⟨_, _, _, s, a, c, d, w⟩ => ⟨_, _, _, h.mul s, by simpa [mul_smul, smul_sub] using ((Stable.le ..).smul l s.1).add a, c, d,
    fun y i => (w y i).mono (by linarith [h.nonneg]) le_rfl⟩

theorem add_smul (o : ‖x‖ ≤ 1) : Carried O Y F θ a p ε S → Carried O Y F θ a p δ T → Carried O Y F θ a p (ε + δ) (S + op x • T) := by
  rintro ⟨u, S₀, S', s, a, c, d, w⟩ ⟨v, T₀, T', t, a', c', d', w'⟩
  obtain ⟨y, z, k, n, e⟩ := t.exists_ore ((norm_mul_le_of_le o s.1).trans_eq (mul_one 1))
  refine ⟨_, op y • S₀ + op z • T₀, _, s.mul k, ?_, ((Stable.isSection ..).smul c k.1).add ((Stable.isSection ..).smul c' n),
    ((Stable.le ..).smul d k.1).add ((Stable.le ..).smul d' n), fun q i =>
      ((((w q i).smul (Bop.deep_zero_iff.2 k.1)).add ((w' q i).smul (Bop.deep_zero_iff.2 n)))).cast (by simp only [map_add, map_smul, smul_sub]; abel)⟩
  convert ((Stable.le ..).smul a k.1).add ((Stable.le ..).smul a' n) using 1
  simp only [smul_add, smul_sub, smul_smul, ← op_mul, ← e, mul_assoc]; abel

protected theorem sum {α : Type} (s : Finset α) {S : α → L.Fun} {y : α → Bop K} (o : ∀ j, ‖y j‖ ≤ 1) (h : ∀ j, Carried O Y F θ a p ε (S j)) :
    Carried O Y F θ a p (s.card * ε) (∑ j ∈ s, op (y j) • S j) := by
  induction s using Finset.cons_induction with
  | empty => simpa using .zero
  | cons j s n i => rw [Finset.sum_cons, add_comm]; exact (i.add_smul (o j) (h j)).mono (by rw [Finset.card_cons]; push_cast; linarith)

end Carried

theorem Rack.exists_join {X : L.Listing (gauss m) V} {d T c θ} (J : Rack X d T c) (n : T.Countable) (o : c.On L.sitesᶜ) {α : Type} [Fintype α] {S : α → L.Fun}
    (h : ∀ j, Source T c Y θ ψ (S j)) : ∃ P, Source T c Y θ ψ P ∧ ∀ j τ, (J.read (S j)).count τ ≤ (J.read P).count τ := by
  obtain ⟨y, d, l⟩ := exists_sum .univ fun j => J.read (S j)
  obtain ⟨U, cU, oU⟩ := (∑ j, op (y j) • S j).exists_on
  obtain ⟨g, fix, into⟩ := Cells.exists_perm_into cU J.subset.2 n J.spare
  have f (x) (k : x ∈ L.sites) := fix x (J.subset.1 k)
  refine ⟨_, ⟨((L.copy g f).on_iff.2 oU).mono (into.trans subset_union_left), by rw [← J.on_cut.fixed fix, ← (L.copy g f).left _ o]; simp [(h _).cut],
    (isSection_copy f).2 (.sum fun j _ => (Stable.isSection ..).smul (h j).isSection (Bop.deep_zero_iff.1 (d j))),
    (le_copy f).2 (.sum fun j _ => (Stable.le ..).smul (h j).le (Bop.deep_zero_iff.1 (d j)))⟩, fun j τ => ?_⟩
  rw [J.read_apply ((L.copy g f).map _)]
  simp only [fun j φ => (J.jets j).read_copy f φ fix, ← Finset.smul_sum, ← J.read_apply]
  simpa using Bop.count_le_of_lattice (l j (by simp)) τ

theorem eventually_makes {R : Room L} (h : Interior A (coords m) Y) (k : Mild A (coords m) ψ) (p : 0 < ε) :
    ∀ᶠ t in affinoidFractionFilter b R A Y, ∀ {a}, t.Makes ψ a → ∀ x, Deep (ψ x.2 - ε) (a x) := by
  filter_upwards [eventually_read h k (half_pos p), eventually_err (half_pos p)] with t H err
  rintro _ ⟨φ, v, r, -, -, -, d, rfl⟩ x
  by_cases i : x.2 ∈ Y <;> beta_reduce
  exacts [t.fractionData.frac_eq i v φ ▸ t.fractionData.fractionConstruction.deep_frac _ d (H r _) (by linarith [err.2.2]), t.fractionData.frac_of_not i v φ ▸ .zero]

set_option maxHeartbeats 800000 in
theorem IsEdgeSlopeWeight.eventually_carried [Fence W] (two : 2 ≤ m) (C : IsEdgeSlopeWeight A₀ μ V β h) (pμ : 0 < μ) (hF : F ∈ poles W) (ample : F.Ample) (s : Stock L b.home)
    (reach : s.reach V ∩ A₀.zone μ W 1 ⊆ Y₁) (h₁ : Interior A W Y₁) (flat : ∀ z, (∀ D ∈ poles W, low z D = 0) → 1 ≤ ψ z ∧ 0 ≤ ψ₁ z) (θ : ℝ) (pε : 0 < ε) :
    ∃ ν > 0, ∀ {R A Y}, Placed W A₀ F μ A Y Y₁ ψ ψ₁ → Mild A (coords m) ψ → ∀ᶠ t in affinoidFractionFilter b R A Y, ∀ {T a} {S : L.Fun}, L.sites ⊆ T → T ⊆ R.all → (R.all \ T).Infinite →
      t.Makes ψ a → Source T 1 {z ∈ region A W t.quality | z.base ∈ A₀.set ν} t.quality ψ₁ S → Carried b.home Y₁ F θ a (t.leaves, t.modulus) ε S := by
  obtain ⟨M, hM⟩ := exists_abs_le h₁.bounded (h₁.slow_low (add_mem hF border_mem))
  obtain ⟨τ, pτ, lτ⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (θ + M))).exists
  have pκ := s.pos; have pρ : 0 < density V F μ := by have := ample 0; have := ample 1; have := C.nonempty.card_pos; unfold density; positivity
  obtain ⟨N, pN, lN⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat ((τ + 1) * (3 * s.unit * density V F μ) * (τ + 1))).eventually_le_const (half_pos pε))).exists
  have pΔ : 0 < (τ + 1) / N := by positivity
  have eΔ := mul_div_cancel₀ (τ + 1) (show (N : ℝ) ≠ 0 by positivity)
  rw [mul_div_assoc] at lN; generalize (τ + 1) / N = Δ at lN pΔ eΔ
  have pd := girth_pos ample pμ (add_pos pτ one_pos) zero_le_one
  have thick {x : ℝ} (l : x ≤ τ + 1) (k) : girth F μ x 0 k < girth F μ (τ + 1) 1 k := add_lt_add_of_le_of_lt (by cases k <;> dsimp <;> gcongr) one_pos
  have lk (k : Fin N) : k * Δ ≤ τ + 1 := eΔ ▸ by gcongr; exact k.2.le
  obtain ⟨ν, hν, det, few⟩ := (Eventually.and (Ioc_mem_nhdsGT pμ) <|
    (C.eventually_detects b (Y₁ := Y₁) (ψ := ψ) (ψ₁ := ψ₁) two pμ hF ample pτ (lt_add_one τ) pd (thick (by simp))).and <| eventually_all.2 fun k : Fin N =>
      C.eventually_count_elementaryDivisors_le b (Y₁ := Y₁) (ψ := ψ) (ψ₁ := ψ₁) (d := girth F μ (τ + 1) 1) (τ := (k + 1) * Δ) (r := density V F μ * ((k + 2) * Δ)) two pμ hF ample
        (by positivity) (by gcongr; simp) pκ).exists
  refine ⟨ν, hν.1, fun {R A Y} P mild => ?_⟩
  have small (r : ℝ) : ∀ᶠ n : ℕ in atTop, s.unit * (n : ℝ)⁻¹ * r ≤ 1 := ((tendsto_inv_atTop_nhds_zero_nat.const_mul _).mul_const _).eventually_le_const (by simp)
  obtain ⟨n, pn, fit, fit'⟩ := ((eventually_gt_atTop 0).and <| (small (∑ c ∈ V, c.volume m (girth F μ (τ + 1) 1))).and <|
    eventually_all.2 fun k : Fin N => small (density V F μ * ((k + 2) * Δ))).exists
  obtain ⟨M', hM'⟩ := exists_abs_le h₁.bounded (P.mild'.slow P.interior')
  obtain ⟨η, pη, lη⟩ := exists_pos_mul_lt (half_pos pε) (n * (|θ + M'| + 4 * (τ + 1) + 3))
  filter_upwards [det P, eventually_all.2 (few · P), eventually_err pη, eventually_region P.interior' θ, eventually_makes P.interior mild one_pos]
    with t det few err reg deep T a S s₁ s₂ s₃ makes hS
  have inner : A₀.Inner ν W {z ∈ region A W t.quality | z.base ∈ A₀.set ν} :=
    ⟨(interior_region _).bounded.subset (sep_subset ..), _, by positivity, fun z i => ⟨i.2, i.1.1.2⟩⟩
  obtain ⟨X, ⟨unit, mem⟩, det, few, rack, zone, count⟩ := ((s.out C.apart).and_eventually <| det.and <| (eventually_all.2 few).and <| (eventually_rack pd pκ).and <|
    (eventually_zone (W := W) (C.holds · · |>.1)).and <| eventually_all.2 fun k : Fin N => C.eventually_count (r := density V F μ * ((k - 1) * Δ)) two pμ hF ample
      hν.1 hν.2 (by positivity) (thick (lk k) · |>.le) (by gcongr; simp)).exists
  replace mem (j) : X.leaves j ⊆ b.home ∧ X.piece j ⊆ Y₁ := ⟨(mem j).1, fun z i => reach ⟨(mem j).2 i, (zone j z i).1⟩⟩
  have sub : Y₁ ⊆ {z ∈ region A W t.quality | z.base ∈ A₀.set ν} := fun z i => ⟨reg.1 i, set_anti A₀ hν.2 (P.base z i)⟩
  obtain ⟨U, u₁, u₂, i, u₃⟩ := exists_middle s₂ s₃
  obtain ⟨c, hc, one, rc⟩ := Limit.exists_blocks (K := K) (m := fun _ : Fin n => (n : ℝ)⁻¹) i (by simp) (by simp [pn.ne'])
  have oc (j) := (hc.on j).mono (sdiff_subset_sdiff_right s₁)
  have pe := err.1.1
  suffices ∀ j, Carried b.home Y₁ F θ a (t.leaves, t.modulus)
      ((τ + 1) * (3 * s.unit * density V F μ) * Δ / n + (|θ + M'| + 4 * (τ + 1) + 3) * t.err) (op (c j) • S) by
    have := Carried.sum .univ (fun j => Bop.deep_zero_iff.1 (hc.proj j).deep) this
    simp only [smul_smul, ← op_mul, (hc.proj _).idem, ← Finset.sum_smul, ← Finset.op_sum, one, op_one, one_smul] at this
    refine this.mono ?_
    grw [Finset.card_univ, Fintype.card_fin, mul_add, mul_div_cancel₀ _ (by positivity), err.1.2]; linarith only [lN, lη]
  intro j
  have int := Bop.deep_zero_iff.1 (hc.proj j).deep
  replace hS : Source R.all (c j) _ t.quality ψ₁ (op (c j) • S) :=
    ⟨(hS.on.mono (s₂.trans le_sup_left)).smul ((oc j).mono ((sdiff_subset.trans u₂).trans le_sup_left)), by
      rw [map_smul, hS.on.left_eq ((hc.on j).mono fun _ k => by simpa [union_eq_left.2 s₁] using k.2), smul_smul, ← op_mul, (hc.proj j).idem],
      (Stable.isSection ..).smul hS.isSection int, (Stable.le ..).smul hS.le int⟩
  generalize op (c j) • S = S at hS
  obtain ⟨J⟩ := rack unit U _ _ (s₁.trans u₁) u₂ R.isSwap.left u₃ (hc.proj j) (oc j) (by rwa [rc])
  choose Q hQ many using fun k => count k J t.quality (by rw [unit, rc]; positivity) R.isSwap.left inner fun j => (mem j).2.trans sub
  obtain ⟨Q, hQ, join⟩ := J.exists_join R.isSwap.left ((oc j).mono fun _ => And.right) hQ
  obtain ⟨u, w, su, dw, sol⟩ := exists_solution (ε := 3 * s.unit * density V F μ * Δ / n + 4 * t.err) (N := N) pΔ.le
    ((J.blocks.deep fun j => (deep makes (X.point j)).mono (sub_nonneg.2 (flat _ (zone j _ (X.point_mem j).2).2).1)).mul
      (J.deep_read hS.le fun j z i => ⟨sub ((mem j).2 i), (flat _ (zone j z i).2).2⟩) (add_zero _).ge)
    (J.deep_read hQ.le fun j z i => ⟨sub ((mem j).2 i), ((zone j z i).2 _ hF).ge⟩) fun u w du dw k l => by
      have x := few ⟨k, l⟩ unit mem J (s₁.trans u₁) u₂ u₃ (hc.proj j) (oc j) (by rw [rc]; exact fit' _) makes hS hQ du dw
      have y := (many ⟨k, l⟩).trans (join ..)
      rw [rc] at x y; rw [unit] at y; rw [div_eq_mul_inv]; linarith only [x, y]
  rw [eΔ] at su sol
  have du := Bop.deep_zero_iff.2 su.1
  obtain ⟨k, dk, rk, H⟩ := det mem J makes hS hQ du dw (sol.small le_rfl)
  obtain ⟨x, sx, dx⟩ := exists_shrinks_deep (1 - k) |θ + M'|
  have ix := Bop.deep_zero_iff.2 sx.1
  have iy := Bop.deep_zero_iff.1 ((dw.mul dk le_rfl).mul ix (by simp))
  refine ⟨u * x, op (u * k * x) • S, op (w * k * x) • Q, (su.mul sx).mono ?_, ?_,
    ((Stable.isSection ..).smul hQ.isSection iy).mono sub (by linarith only [reg.2, t.plan.depth_pos]), ((Stable.le ..).smul hQ.le iy).onto sub, fun y i => ?_⟩
  · have := (Bop.small_of_rank rk).len_le (Deep.one.sub dk) (abs_nonneg (θ + M'))
    simp only [div_eq_mul_inv]; linarith only [this, pe]
  · rw [← sub_smul, ← op_sub, show u * x - u * k * x = u * ((1 - k) * x) by noncomm_ring]
    refine ((hS.le.onto sub).smul _).weaken fun z i => ?_
    grw [deep_iff_nnnorm_le_power.1 (du.mul dx le_rfl), ← Leaf.pw_add, Leaf.negPower_le_negPower]; linarith only [le_abs_self (θ + M'), (abs_le.1 (hM' z i)).1]
  obtain ⟨e, he, l⟩ := H y i
  refine ⟨e, ⟨he.off.mono (compl_subset_compl.2 (s₁.trans s₂)), he.deep, he.rank.trans (le_add_of_nonneg_of_le (by positivity) (by gcongr; simp; positivity))⟩, ?_⟩
  simpa only [op_mul _ x, mul_smul, map_sub, map_smul, smul_sub] using (l.mul_deep ix).of_le (t := θ) .rfl .rfl (by linarith only [lτ, (abs_le.1 (hM _ i.2)).1])

variable (A b) in
def fractions (ψ : Pt (m + 1) → ℝ) : Filter ((G × Pt (m + 1) → Bop K) × Set G × ℝ) :=
  (atTop : Filter ℕ).bind fun n => ⨆ (ν : ℚ≥0) (Y) (_ : ν ≤ 1 / (n + 1 : ℝ) ∧ region A (coords m) n ⊆ Y ∧ Interior (shrink A ν) (coords m) Y) (R : Room L),
    (affinoidFractionFilter b R (shrink A ν) Y).bind fun t => 𝓟 ({a | t.Makes ψ a} ×ˢ {(t.leaves, t.modulus)})

theorem fractions_iff {p : (G × Pt (m + 1) → Bop K) × Set G × ℝ → Prop} : (∀ᶠ f in fractions A b ψ, p f) ↔ ∀ᶠ n : ℕ in atTop, ∀ (ν : ℚ≥0) Y, ν ≤ 1 / (n + 1 : ℝ) →
    region A (coords m) n ⊆ Y → Interior (shrink A ν) (coords m) Y → ∀ R, ∀ᶠ t in affinoidFractionFilter b R (shrink A ν) Y, ∀ a, t.Makes ψ a → p (a, t.leaves, t.modulus) := by
  simp only [fractions, eventually_bind, eventually_iSup, eventually_principal, prod_singleton, forall_mem_image, and_imp, mem_ofPred]

theorem interior_shrink {ν} (h : Interior (shrink A ν) W Y) : Interior A W Y :=
  let ⟨_, p, h⟩ := h; ⟨_, add_pos_of_pos_of_nonneg p (NNRat.cast_nonneg ν), (inner_shrink ..).1 h⟩

theorem fractions_of (h : Interior A (coords m) Y₁) (pμ : 0 < μ) {p : (G × Pt (m + 1) → Bop K) × Set G × ℝ → Prop} (H : ∀ (ν : ℚ≥0) Y, ν < μ → Y₁ ⊆ Y →
    Interior (shrink A ν) (coords m) Y → ∀ R, ∀ᶠ t in affinoidFractionFilter b R (shrink A ν) Y, ∀ a, t.Makes ψ a → p (a, t.leaves, t.modulus)) : ∀ᶠ f in fractions A b ψ, p f :=
  fractions_iff.2 <| by
    filter_upwards [h.eventually, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const pμ] with n s l ν Y a c using H ν Y (a.trans_lt l) (s.trans c)

theorem AffinoidFractionData.Makes.scale {R} {t : AffinoidFractionData b R A Y} {a} (h : t.Makes ψ a) (p : 0 ≤ δ) (l : ∀ z, ψ₁ z ≤ δ + ψ z) : t.Makes ψ₁ fun x => (Bop.power K δ).1 * a x := by
  obtain ⟨φ, v, r, o, c, e, d, rfl⟩ := h
  exact ⟨_, v, r.smul (.power δ) p l, o.smul (Bop.on_power ..), by rw [map_smul, c], e, d,
    funext fun x => by rw [t.fractionData.mul_frac (Bop.on_power ..), o.left_eq (Bop.on_power ..)]⟩

variable (b) in
theorem eventually_acts [f : Fence W] (two : 2 ≤ m) (hD : D ∈ poles W) (ample : D.Ample) {B : ℝ} (pB : 0 ≤ B) (q : Request A W) : ∃ r : Request A W,
    ∀ᶠ f in fractions A b (low · (B • border m) - B), ∀ S : L.Fun, Good r D 0 S → ∃ (x : Bop K) (S' : L.Fun), Shrinks x q.err ∧ Good q (D + B • border m) (B + 1) S' ∧
      ∀ y ∈ b.home ×ˢ q.set, Weak (y.1 • f.2.1) (blob y.2 f.2.2) q.err (Leaf.pw q.depth) (L.left (f.1 y) (op x • S) - S') := by
  obtain e | ⟨z₀, hz⟩ := q.set.eq_empty_or_nonempty
  · exact ⟨q, .of_forall fun _ _ _ => ⟨1, 0, Shrinks.one.mono q.pos.le, Good.stable.zero, by simp [e]⟩⟩
  obtain ⟨Y₀, near, h₀⟩ := q.interior.around
  obtain ⟨μ₀, p₀, inner⟩ := h₀.union q.interior
  obtain ⟨γ, pγ, lγ⟩ := exists_margin p₀
  obtain ⟨_, p, H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((eventually_isEdgeSlopeWeight (shrink A γ)).and (Ioo_mem_nhdsGT pγ))
  obtain ⟨μ, hμ⟩ := exists_rat_btwn (mem_Ioi.1 p)
  obtain ⟨H, pμ, lμ⟩ := H hμ
  replace inner := inner_mono inner (by linarith : μ + γ ≤ μ₀)
  obtain ⟨V, β, h, C⟩ := H μ rfl ⟨z₀.base, by simpa using (inner.2.choose_spec.2 (.inr hz)).1⟩
  obtain ⟨s⟩ := nonempty_stock two b
  let Y₁ := Y₀ ∪ q.set ∪ s.reach V ∩ (shrink A γ).zone μ W 1
  replace inner : A.Inner (μ + γ) W Y₁ := let ⟨a, c, p, l⟩ := inner; ⟨a.union ((s.bounded V).subset inter_subset_left), _, lt_min p one_pos,
    union_subset (l.trans (A.zone_mono le_rfl inf_le_left)) (inter_subset_right.trans (by simpa using A.zone_mono le_rfl inf_le_right))⟩
  have h₁ : Interior A W Y₁ := ⟨_, add_pos pμ pγ, inner⟩
  have hE {W : Walls m} [Fence W] : B • border m ∈ poles W := Submodule.smul_mem _ B border_mem
  obtain ⟨M, hM⟩ := exists_abs_le q.interior.bounded (q.interior.slow_low hE)
  obtain ⟨k, r, gen⟩ := exists_generators L two hD (ample · |>.le) (h₁.ask (q.depth + (B + 1) + |M|) _ q.half.pos)
  dsimp only [Interior.ask] at gen
  obtain ⟨ε, pε, lε⟩ := exists_pos_mul_lt q.half.pos k
  obtain ⟨ν, -, H⟩ := C.eventually_carried (ψ := (low · (B • border m) - -1)) (ψ₁ := (low · D - 0)) two pμ (widen_mem hD B)
    (fun k => by have := ample k; simp; positivity) s subset_union_right h₁ (fun z h => by simp [h _ hD, h _ border_mem]) (q.depth + (B + 1) + |M|) pε
  refine ⟨r, fractions_of (h₁.mono f.subset) pγ fun κ Y lκ sub hY R => ?_⟩
  filter_upwards [H (R := R) ⟨⟨γ - κ, sub_pos.2 lκ, by simp⟩, hY, ⟨μ, pμ, (inner_shrink ..).2 (inner_mono inner (by linarith))⟩, sub,
    fun z i => by simpa using (inner.2.choose_spec.2 i).1, mild_low hE _, mild_low hD _, fun z => by simp⟩ (mild_low hE _),
    eventually_makes hY (mild_low hE (-1)) one_pos, of_modulus fun _ _ => nhdsWithin_le_nhds (eventually_blob near)] with t H deep near a makes S good
  have off (y) := (makes.off y).mono (compl_subset_compl.2 (R.sites.trans R.subset))
  replace makes := makes.scale (δ := B + 1) (ψ₁ := (low · (B • border m) - -1)) (by positivity) fun _ => by linarith
  obtain ⟨T, s₁, s₂, i, s₃⟩ := exists_middle (R.sites.trans R.subset) (R.infinite.mono (sdiff_subset_sdiff_left R.subset))
  have I := interior_shrink ((interior_region (A := shrink A κ) (W := W) t.quality).subset (sep_subset _ (·.base ∈ (shrink A γ).set ν)))
  obtain ⟨P, hP, gen⟩ := gen (I.ask t.quality) T s₁ (R.isSwap.left.mono s₂) i
  obtain ⟨x, y, sx, int, le⟩ := gen S good
  obtain ⟨x, S₀, S', sx, le, sec, bd, weak⟩ := ((Carried.sum .univ int fun j => H s₁ s₂ s₃ makes
    ⟨(hP j).1, by simp, (hP j).2.1, (hP j).2.2.weaken fun z i => (I.divisorWeight_eq_powNeg_of_interior hD i 0).le⟩).of_near sx le).mono (δ := q.err) (by simp at lε ⊢; linarith)
  have less : q.set ⊆ Y₁ := fun _ i => .inl (.inr i)
  have inv := Deep.power_inv (K := K) (B + 1)
  refine ⟨x, op (Bop.power K (B + 1))⁻¹.1 • S', sx, ⟨(sec.mono less le_rfl).smul (deep_iff_nnnorm_le_power.1 (inv.mono (by linarith [abs_nonneg M]))),
    ((bd.onto less).smul _).weaken fun z i => ?_⟩, fun y i => ?_⟩
  · grw [deep_iff_nnnorm_le_power.1 inv, q.interior.divisorWeight_eq_powNeg_of_interior (widen_mem hD B) i, ← Leaf.pw_add, neg_add_eq_sub]
  have one := ((Weak.of_le (Z := y.1 • t.leaves) (le.onto fun z k => .inl (.inl (near _ i.2 z k))) le_rfl).left ((Bop.on_power ..).mul (off y)) (deep makes y)).mono
    le_rfl (r' := Leaf.pw (q.depth + (B + 1))) (by rw [← Leaf.pw_add, Leaf.negPower_le_negPower]; linarith [(abs_le.1 (hM _ i.2)).1, le_abs_self M])
  refine ((one.add ((weak y ⟨i.1, less i.2⟩).mono le_rfl (by simp))).smul inv).cast ?_ (b := by rw [← Leaf.pw_add, Leaf.negPower_le_negPower]; linarith)
  rw [map_sub, sub_add_sub_cancel, L.left_mul (Bop.on_power ..) (off y), Module.End.mul_apply, (Fun.exists_on _).choose_spec.2.left_eq (Bop.on_power ..), smul_sub,
    smul_smul, ← op_mul, Units.mul_inv, op_one, one_smul]

end SteinbergForms.Filling.Stokes.Make
