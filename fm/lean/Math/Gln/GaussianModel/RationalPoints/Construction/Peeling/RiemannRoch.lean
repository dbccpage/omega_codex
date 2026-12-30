import Gln.GaussianModel.RationalPoints.Construction.Peeling.SingleFibre

noncomputable section
namespace GaussianFoundations.Points.Construction.Vars
open Lin.Sub Rules Filter Topology Peel Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {σ : Type*} [Fintype σ]
  {V : Vars c} {F : Axis c} {x v : Axis c → c.spectrum.N} {D : Axis c → Z → ℝ} {P : Peel.Mixture c σ} {A S Y Y' : L.Sub ι} {a w δ : ℝ}

theorem bounded_mix (h : ∀ v, (V.single ι v).Bounded Y) : (V.mix ι P).Bounded Y := 
  P.mix_single (ι := ι) ▸ Direction.bounded_mix _ _ (.of_forall fun _ => ⟨sh_of_fin (h 0).mem.1, (h 0).mem.2⟩) fun _ => h _

theorem exists_bounded (h : (V.mix ι P).C Y) : ∃ X : ℕ → L.Sub ι, (∀ n, (V.mix ι P).Bounded (X n)) ∧ Tendsto X atTop (𝓝 Y) ∧
    ∀ i, Tendsto (fun n => V.deg (P.v i) (X n)) atTop (𝓝 (V.deg (P.v i) Y)) := by
  obtain ⟨X, b, t⟩ := (V.mix ι P).exists_bounded rk_le_card h
  refine ⟨X, fun n => (b n).1, t, ?_⟩
  have up {E : Deg (L.Sub ι)} (l : ∀ {X}, (V.mix ι P).C X → E.C X) {r} (k : E.d Y < r) : ∀ᶠ n in atTop, E.d (X n) < r :=
    (t.eventually ((E.closed r).compl_mem_nhds fun m => k.not_ge m.2)).mono fun n m => not_le.1 fun k => m ⟨l (b n).1.mem, k⟩
  exact tendsto_of_sum P.pos (tendsto_order.2 ⟨fun _ l => .of_forall fun n => l.trans_le (b n).2, fun _ => up id⟩)
    fun i _ p => (up (·.2 i) (lt_add_of_pos_right _ p)).mono fun _ => le_of_lt

def Fits.chi (f : V.Fits D) (P : Peel.Mixture c σ) (Y : L.Sub ι) : ℝ := limUnder atTop fun a => ∑ i, P.p i * f.q Y a (P.v i) 0 - a * (V.mix ι P).d Y

variable (V x P Y) in
structure Moderate (r : ℕ → ℝ) : Prop where
  fin : V.Fin x Y
  price : (V.mix ι P).Moderate r Y
  below : Tail r fun i => V.h1 x ⊥ Y i
  above : Tail r fun i => V.h0 x Y (V.amb.pow ι) (-i)

namespace Moderate

theorem of_bounded (b : (V.mix ι P).Bounded Y) (h : V.Fin x Y) : ∀ᶠ K : ℝ in atTop, V.Moderate x P Y fun _ => K := b.eventually.mono fun _ p => by
  have m := Direction.Moderate.price_moderate_of_slopeTailBound (x := x) (P.dir_base (ι := ι) (V := V) 0 le_rfl ▸ p) (.of_forall fun _ => ⟨h, p.mem.1.2⟩)
  exact ⟨h, p.moderate, Fibres.single_h1 x (Class.bot _) p.mem.1.1 ▸ m.below, by simpa using m.above⟩

theorem of_summable (l : Y ≤ V.amb.pow ι)
    (h : ∀ u ∈ insert x (Set.range P.v), V.Fin u Y ∧ Summable fun i : ℕ => V.h1 u ⊥ Y i + V.h0 u Y (V.amb.pow ι) (-i)) :
    V.Moderate x P Y fun i => (∑ j, P.p j) * i := by
  obtain ⟨⟨f, s⟩, k⟩ := Set.forall_mem_insert.1 h
  rw [Set.forall_mem_range] at k
  have q := (V.lifts x).isFiniteDegreeSubquotient_eval ⟨Class.bot _, f, bot_le, l⟩; have r := (V.lifts x).isFiniteDegreeSubquotient_eval ⟨f, Class.pow _ finite_ambient, l, le_rfl⟩
  have T {e} (t : Tail (↑) e) : Tail (fun i => (∑ j, P.p j) * i) e := ⟨t.mono.const_mul (sum_nonneg fun j _ => (P.pos j).le),
    by simpa only [← mul_sub, mul_assoc] using t.sum.mul_left (∑ j, P.p j), by simpa [mul_assoc] using t.small.const_mul (∑ j, P.p j)⟩
  refine ⟨f, ⟨_, summable_sum (s := univ) fun j _ => (k j).2.mul_left (P.p j), fun i => ?_⟩,
    T (.of_summable (fun _ _ _ => h1_anti q (by gcongr)) (s.of_nonneg_of_le (fun _ => h1_nonneg q _) fun _ => le_add_of_nonneg_right (h0_nonneg r _))),
    T (.of_summable (fun _ _ _ => h0_mono r (by gcongr)) (s.of_nonneg_of_le (fun _ => h0_nonneg r _) fun _ => le_add_of_nonneg_left (h1_nonneg q _)))⟩
  simp only [← P.mix_single, sum_mul]
  exact Direction.price_slopeTailBound_mix _ _ (.of_forall fun _ => ⟨sh_of_fin f, l⟩) fun j => price_slopeTailBound_single (k j).1 l i.cast_nonneg le_rfl (neg_neg _).le

variable {r : ℕ → ℝ} (m : V.Moderate x P Y r) (d : V.Lifts x D)
include m

theorem dir (φ) : (P.dir ι V.axes φ).Moderate V x Y r := ⟨.of_forall fun _ => ⟨m.fin, m.price.mem.1.2⟩, by rw [P.dir_base φ le_rfl]; exact m.price,
  by rw [Fibres.single_h1 x (Class.bot _) m.price.mem.1.1]; exact m.below, by simpa using m.above⟩

theorem fin_sections (n : d.fits.wide.New F w) (o : On F.sitesᶜ Y) (i φ) :
    n.vars.Fin (Function.update (P.v i) F φ) (F.Γ (V.ev D Y) ⊓ (F.T w).pow ι) := by
  have := (m.dir fun _ => φ).finite le_rfl d w n (Fibres.on_ev d.fits (.of_forall fun _ => m.price.mem.1) n.disjoint.subset_compl_right (.of_forall fun _ => o))
  rw [P.dir_new (s := V.axes) _ n rfl, Fibres.single_sec, Fibres.single_ev] at this; exact (this.2 i).1

theorem q_probe_single_eq (i φ) (z : 0 < a) : (Direction.probe (.single ι c) V.axes (P.v i) φ).q d.fits Y a = d.fits.q Y a (P.v i) φ := by
  have := (Fibres.one ((((m.dir fun _ => φ).finite le_rfl d (a + V.ν D)).of_mix i).general rfl (Fibres.moving_ev d (m.dir 0).fin) (by linarith [ν_nonneg d.fits]))).2
  exact this.symm.trans (by rw [Fibres.single_ev]; rfl)

theorem q_dir (φ) : (fun a => (P.dir ι V.axes φ).q d.fits Y a - a * ((P.dir ι V.axes φ).D V).d Y) =ᶠ[atTop]
    fun a => ∑ i, P.p i * d.fits.q Y a (P.v i) (φ i) - a * (V.mix ι P).d Y := (eventually_gt_atTop 0).mono fun a z => by
  simp only [Direction.q_mix le_rfl d (m.dir φ).fin (fun i w => ((m.dir φ).finite le_rfl d w).of_mix i) z, m.q_probe_single_eq d _ _ z, P.dir_base φ le_rfl]

theorem tendsto_chi : Tendsto (fun a => ∑ i, P.p i * d.fits.q Y a (P.v i) 0 - a * (V.mix ι P).d Y) atTop (𝓝 (d.fits.chi P Y)) := tendsto_nhds_limUnder
  ⟨_, ((m.dir 0).tendsto_chi le_rfl d (Direction.untwisted_mix le_rfl fun _ => Direction.untwisted_probe_zero)).congr' (m.q_dir d 0)⟩

theorem tendsto_increment (i) (μ : ℝ) :
    Tendsto (fun a => d.fits.q Y a (P.v i) 0 - d.fits.q Y (a - μ) (P.v i) 0) atTop (𝓝 (μ * V.deg (P.v i) Y)) := by
  have := (m.dir 0).tendsto_increment le_rfl d ((m.tendsto_chi d).congr' (m.q_dir d 0).symm) i μ
  rw [Direction.probe_D_eq_of_axes_subset le_rfl, Fibres.singleFibre_probe_eq] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop μ] with a z l using congrArg₂ _ (m.q_probe_single_eq d _ _ z) (m.q_probe_single_eq d _ _ (sub_pos.2 l))

end Moderate

namespace Lifts
variable (d : V.Lifts x D) (b : (V.mix ι P).Bounded Y) (h : V.Fin x Y)
include d b h

theorem fin_sections (n : d.fits.wide.New F w) (o : On F.sitesᶜ Y) (i φ) :
    n.vars.Fin (Function.update (P.v i) F φ) (F.Γ (V.ev D Y) ⊓ (F.T w).pow ι) := (Moderate.of_bounded b h).exists.elim fun _ m => m.fin_sections d n o i φ

theorem tendsto_chi : Tendsto (fun a => ∑ i, P.p i * d.fits.q Y a (P.v i) 0 - a * (V.mix ι P).d Y) atTop (𝓝 (d.fits.chi P Y)) := 
  (Moderate.of_bounded b h).exists.elim fun _ m => m.tendsto_chi d

theorem tendsto_increment (i) (μ : ℝ) :
    Tendsto (fun a => d.fits.q Y a (P.v i) 0 - d.fits.q Y (a - μ) (P.v i) 0) atTop (𝓝 (μ * V.deg (P.v i) Y)) := 
  (Moderate.of_bounded b h).exists.elim fun _ m => m.tendsto_increment d i μ

end Lifts

theorem Roch.le_chi {χ} (r : V.Roch Y Y' χ) (d : V.Lifts x D) (P : Peel.Mixture c σ) : ∑ i, P.p i * χ x (P.v i) ≤ d.fits.chi P Y' - d.fits.chi P Y := le_of_forall_sub_le fun ε z => by
  obtain ⟨δ, z, e⟩ := exists_pos (eventually_mul_le (∑ i, P.p i) z)
  refine ge_of_tendsto ((d.tendsto_chi (bounded_mix r.right) (r.right x).mem.1).sub (d.tendsto_chi (bounded_mix r.left) (r.left x).mem.1)) ?_
  filter_upwards [eventually_all.2 fun i => r.out d (P.v i) z] with a h
  grw [← e]
  simp only [mix_d, mul_sum, sum_mul, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => by linarith [mul_le_mul_of_nonneg_left (h i) (P.pos i).le]

end GaussianFoundations.Points.Construction.Vars
