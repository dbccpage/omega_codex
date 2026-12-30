import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.MiddleFibre
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.NarrowDenominators
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.Main

noncomputable section

namespace SteinbergForms.Canonical.Model.Const
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep deep_iff)
open Filling.Divisor (std)
open PairedFactors (dep)
open Cover (Frac Rand Mapped)
open Cover.Frac (Tiny IsGauss)
open scoped SteinbergForms.Cover

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {x z : Frac Y 𝒰}
  {a b : ℕ → Y.Pt → Bop K} {D : Filling.Divisor n}
set_option linter.unusedSectionVars false

def IsSeq (x : Frac Y 𝒰) (a : ℕ → Y.Pt → Bop K) : Prop := Frac.val x = Rand.mk _ _ a

theorem exists_seq (x : Frac Y 𝒰) : ∃ a, IsSeq x a := ⟨_, (Rand.mk_out _).symm⟩
theorem isSeq_of (c : ℕ → Y.ring) : IsSeq (Frac.of 𝒰 c) (c · |>.1) := rfl

namespace IsSeq
variable (h : IsSeq x a)
include h

protected theorem mul (k : IsSeq z b) : IsSeq (x * z) (a * b) := by unfold IsSeq at *; simp only [map_mul, h, k]
protected theorem sub (k : IsSeq z b) : IsSeq (x - z) (a - b) := by unfold IsSeq at *; simp only [map_sub, h, k]

theorem tendsto_tally (t) : Tendsto (fun i => meanValuationCount Y t (a i)) 𝒰 (𝓝 (Frac.meanGaussValuationCount t x)) := by
  rw [Frac.meanGaussValuationCount, Frac.count, Frac.on_gauss, h, Rand.count_mk]; exact Cover.tendsto_joint 𝒰 _ fun p => (a p.1 p.2).count t

theorem tendsto_rank : Tendsto (fun i => Y.gauss.rank (a i)) 𝒰 (𝓝 ‖x‖) := by
  rw [Frac.norm_def, h, Rand.norm_mk]; exact Cover.tendsto_joint 𝒰 _ fun p => (a p.1 p.2).rank

theorem tendsto_dist {A} (k : (Frac.val x).HasGraph A) : Tendsto (fun i => Y.gauss.mean fun y => dist (Bop.val (a i y)).graph (A i y)) 𝒰 (𝓝 0) := by
  rw [h, Rand.hasGraph_mk] at k
  exact k.le.antisymm (Weight.nonneg _ fun _ => dist_nonneg) ▸ Cover.tendsto_joint 𝒰 _ fun p => dist (Bop.val (a p.1 p.2)).graph (A p.1 p.2)

theorem of_rank (k : ∀ ε > 0, ∀ᶠ i in 𝒰, Y.gauss.rank (b i - a i) < ε) : IsSeq x b := Eq.trans h <| .symm <| Rand.mk_eq.2 <| le_of_forall_gt_imp_ge_of_dense fun ε p =>
  le_of_tendsto (Cover.tendsto_joint 𝒰 _ fun p => ((b - a) p.1 p.2).rank) ((k ε p).mono fun _ => le_of_lt)

theorem low {t} (k : Frac.Above t x) : ∀ s < t, ∀ ε > 0, ∀ᶠ i in 𝒰, meanValuationCount Y s (a i) < ε := fun s l _ p => (h.tendsto_tally s).eventually_lt_const ((k s l).trans_lt p)

theorem seq {Γ P : Type} [Group Γ] {G : DimGroup} [MulAction G P] {X : Variety K G P} {T : Y.Toric Γ} {v : X.Var} {φ : Mapped T v} {k k₀ 𝒮 σ} {c : φ.Contains k k₀} :
    x ∈ φ.rationalOver 𝒰 k → (nearly 𝒮 c σ).Seq 𝒰 a := fun ⟨A, m, g⟩ _ p => ((h.tendsto_dist g).eventually_le_const p).mono fun i l => ⟨fun _ => A i, .of (m i), fun _ => l⟩

theorem formal (m : z ∈ Frac.S Y 𝒰 D) (flat : Y.gauss.height D = 0) (i : Frac.Above 0 z) (tiny : Tiny (x - z)) {ε} (p : 0 < ε) :
    ∀ᶠ i in 𝒰, Formal ε (D + std n fun _ => ε) (a i) := by
  have : Laurent.Nominal (Y.sites → Site) := have := Y.countable.to_subtype; ⟨fun z => ⟨_, by simp, Set.countable_range z, fun _ h => funext fun s => h _ ⟨s, rfl⟩⟩⟩
  obtain ⟨g, off⟩ := Laurent.exists_apart_copy (fun _ : Unit => z) ((↑) : Y.sites → Site)
  obtain ⟨c, f, unit, off, H⟩ := Tame.exists_unital (x := g • fun _ : Unit => z) (fun _ => Frac.smul_S g m) Y.countable (Cover.Monomials.lies_of_apart off)
  obtain ⟨d, k⟩ := Tame.exists_vanishes (p := 0) (H · |>.1) (Laurent.lies_prod.1 off).2 (fun _ => flat) fun j => (H j).2 ▸ (i.smul g).mul unit.isGauss.above (by simp)
  have eq : z * Frac.of 𝒰 (g⁻¹ • c) = Frac.of 𝒰 (g⁻¹ • f ()) := by simpa [Frac.smul_of] using congr(g⁻¹ • $((H ()).2))
  have q : 0 < ε / 4 := by positivity
  have wt t : Tame.wt n t = std n fun _ => t := by rw [show (fun _ => t) = t • (1 : Fin 2 → ℝ) by ext; simp, map_smul]; rfl
  filter_upwards [k _ q, unit _ q, ((isSeq_of (g⁻¹ • f ())).sub (h.mul (isSeq_of (g⁻¹ • c)))).low
    ((eq ▸ tiny.symm.right (unit.smul g⁻¹).isGauss.above) (ε⁻¹ + 1)) _ (lt_add_one _) ε p] with i ⟨u, _, van⟩ w near
  replace w := w.mul u
  have int := (Fibre.integral_iff.1 u.integral).above (by simp [wt])
  refine ⟨g⁻¹ • (pw (ε / 4) * ((c i).1 * (d i).1)), g⁻¹ • (pw (ε / 4) * (f () i * d i).1),
    .perm (widen (Fibre.integral_iff.1 ((w.integral.vanishes.vanishes_power_mul _).mono (by positivity)).integral) (by rw [wt, zero_add]; exact std_le fun _ => by linarith) (by simp [wt]) (by simp)) _,
    .perm (widen (Fibre.integral_iff.1 (((van ()).vanishes_power_mul _).mono (by simp)).integral) (by rw [wt, add_assoc, ← map_add]; exact add_le_add le_rfl (std_le fun _ => by simp; linarith))
      (by simp [wt, flat]) (by simp [flat])) _, ?_, near.trans_le' (Y.gauss.mean.mono_ae (Eventually.mono (((Above.pw (ε / 4)).mul int : Above Y 0 _).perm g⁻¹) fun y h => ?_))⟩
  · have := Y.gauss.length_le_add 0 1 (0 - ε / 4) (1 - ε / 4) ((c i).1 * (d i).1)
    rw [sub_sub_cancel, sub_sub_cancel, abs_of_pos q] at this; rw [Y.gauss.length_perm, Y.gauss.length_power_mul]; linarith [w.le]
  refine (h.count_mul_right _ (by simp)).trans_eq' (congrArg _ ?_)
  rw [Subring.coe_mul, ← mul_assoc (pw _), ← mul_assoc (pw _), power_comm₂ _ (f () i).1, power_comm₂ _ (c i).1]; simp [sub_mul, mul_assoc]

end IsSeq

variable {V : ValuedPow 𝒰 1 K} {v : SteinbergRankThree.Limit.Scaled V} (L : (constant Y v).Limit)

theorem exists_integral (m : z ∈ Frac.S Y 𝒰 D) (flat : Y.gauss.height D = 0) (i : Frac.Above 0 z) (tiny : Tiny (x - z)) : ∃ a, IsSeq x a ∧ ∃ f, L.Integral D f ∧ Rep L a f := by
  obtain ⟨b, h⟩ := exists_seq x
  obtain ⟨a, e, -, k, d, l⟩ := exists_trim (h.low (tiny.above i))
  obtain ⟨f, r⟩ := exists_rep (L := L) (t := -1) fun i y => (d i y).mono (by linarith [(k i).2])
  obtain ⟨e, t, k⟩ := slowly (of_pos fun _ => (h.of_rank l).formal m flat i tiny).frequently
  exact ⟨a, h.of_rank l, r.exists_form flat t k⟩

theorem exists_inverse (m : z ∈ Frac.S Y 𝒰 D) (flat : Y.gauss.height D = 0) (d : Divisor.deg D = 0) (g : IsGauss z) (tiny : Tiny (x - z)) :
    ∃ a f w, IsSeq x a ∧ Rep L a f ∧ L.Inverse D f w := by
  have k := tiny.hasVal g
  obtain ⟨a, p, f, i, r⟩ := exists_integral L m flat g.above tiny
  obtain ⟨b, q, w, j, s⟩ := exists_integral L (x := x⁻¹) (Frac.inv_S m g.unit d) (by simpa) (g.inv (q := 0)).above <| by
    simpa only [Cover.inv_mul k.unit, one_mul, mul_assoc, Cover.mul_inv g.unit, mul_one] using (tiny.symm.left k.above_inv).right g.above_inv
  have one : IsSeq (1 : Frac Y 𝒰) 1 := (map_one _).trans (map_one _).symm
  have e := ((r.mul s).eq_iff .one).2 fun t => ((p.mul q).sub one).low (t := t + 1) (by rw [Cover.mul_inv k.unit, sub_self]; exact .zero) t (lt_add_one t)
  exact ⟨a, f, w, p, r, i, j, (L.gauss.eq_zero_of_rank (sub_mem (i.mul j (add_neg_cancel D)).mem Forms.Integral.one.mem)
    ((L.gauss.mean.congr_ae (g := fun _ => 0) (e.mono fun _ h => by simp only [Pi.sub_apply, h]; simp)).trans_le (by simp))).mono fun _ => sub_eq_zero.1⟩

end SteinbergForms.Canonical.Model.Const
