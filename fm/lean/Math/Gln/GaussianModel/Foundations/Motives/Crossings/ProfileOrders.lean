import Gln.GaussianModel.Foundations.Motives.Crossings.Twist

noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square Sheaf GaussianFoundations.Cross Places Graphs MeasureTheory Set
variable {L : Lin} [World L] {Z : Flow} {A A' B B' C C' : Z → ℝ} {f g : ℕ → Z → ℝ} {a b : ℝ}

structure Approx (f : ℕ → Z → ℝ) (B : Z → ℝ) : Prop where
  term (n) : IsProfile (f n)
  limit : IsProfile B
  dist : Tendsto (fun n => Z.dist₁ (f n) B) atTop (𝓝 0)

namespace Approx

theorem op (h : Approx f B) (k : Approx g C) (o : ℝ → ℝ → ℝ) (p : ∀ {B C : Z → ℝ}, IsProfile B → IsProfile C → IsProfile fun z => o (B z) (C z))
    (l : ∀ a b c d, |o a b - o c d| ≤ |a - c| + |b - d|) : Approx (fun n z => o (f n z) (g n z)) fun z => o (B z) (C z) := by
  refine ⟨fun n => p (h.1 n) (k.1 n), p h.2 k.2, squeeze_zero (fun _ => Flow.dist₁_nonneg) (fun n => ?_) (by simpa using h.3.add k.3)⟩
  have i := ((h.1 n).2.sub h.2.2).abs; have j := ((k.1 n).2.sub k.2.2).abs
  exact (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (i.add j) (.of_forall fun _ => l ..)).trans (integral_add i j).le

theorem add (h : Approx f B) (k : Approx g C) : Approx (fun n => f n + g n) (B + C) := h.op k (· + ·) .add (by grind)
theorem sup (h : Approx f B) (k : Approx g C) : Approx (fun n => f n ⊔ g n) (B ⊔ C) := h.op k max .sup (by grind)

theorem mass (h : Approx f B) : Tendsto (fun n => mass (f n)) atTop (𝓝 (mass B)) := tendsto_mass h.2 (.of_forall h.1) h.3

theorem K {S : Square L Z} (h : Approx f B) (F : Factor S) : Tendsto (fun n => F.K (f n)) atTop (𝓝 (F.K B)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (le_div_iff₀' F.width_pos).2 (F.dist_K_le (h.1 n) h.2))
    (by simpa using h.3.div_const F.width))

theorem of_le (p : ∀ n, IsProfile (f n)) (b : IsProfile B) (h : ∀ n, Z.dist₁ (f n) B ≤ a * (1 / (n + 1))) : Approx f B :=
  ⟨p, b, squeeze_zero (fun _ => Flow.dist₁_nonneg) h (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul a)⟩

theorem smul (p : IsProfile B) {t : ℕ → ℝ} (n : ∀ n, 0 ≤ t n) (h : Tendsto t atTop (𝓝 1)) : Approx (t · • B) B := by
  refine ⟨fun _ => p.smul (n _), p, ?_⟩
  simp only [Flow.dist₁, Pi.smul_apply, smul_eq_mul, ← sub_one_mul, abs_mul, integral_const_mul]
  simpa using (h.sub_const 1).abs.mul_const _

end Approx

theorem exists_inner (S : Square L Z) [S.Wide] (o : IsOpenProfile B) : ∃ f, Approx f B ∧ ∀ n, S.Fin (f n) ∧ Within (f n) B := by
  choose g w m _ using fun n : ℕ => o.exists_within (n.one_div_pos_of_nat)
  choose f e l w' using fun n => S.exists_elementary (w n) o
  refine ⟨f, .of_le (a := 1) (w' · |>.1) o.profile fun n => ?_, fun n => ⟨(e n).fin, w' n⟩⟩
  rw [Flow.dist₁_eq (w' n).1.2 o.profile.2, sup_eq_right.2 ((w' n).le o), inf_eq_left.2 ((w' n).le o)]
  change mass _ - mass _ ≤ _
  linarith [m n, mass_mono (w n).1 (w' n).1 ((l n).le (w' n).isOpen)]

theorem exists_approx (S : Square L Z) [S.Wide] (p : IsProfile B) : ∃ f, Approx f B ∧ ∀ n, S.Fin (f n) := by
  have (n : ℕ) : ∃ f, S.Fin f ∧ Z.dist₁ f B ≤ 2 * (1 / (n + 1)) := by
    obtain ⟨g, q, k, -, d⟩ := p.exists_continuous isOpen_univ (subset_univ _) n.one_div_pos_of_nat
    obtain ⟨f, a, h⟩ := exists_inner S (.of_continuous q k)
    obtain ⟨m, l⟩ := (a.3.eventually (gt_mem_nhds n.one_div_pos_of_nat)).exists
    exact ⟨_, (h m).1, by linarith [Flow.dist₁_triangle (a.1 m).2 q.2 p.2, Flow.dist₁_comm g B]⟩
  choose f h d using this
  exact ⟨f, .of_le (h · |>.profile) p d, h⟩

theorem disjoint_of_within (w : Within B' B) (w' : Within C' C) (z : B ⊓ C = 0) : Disjoint (tsupport B') (tsupport C') :=
  disjoint_left.2 fun x m m' => (lt_min ((w.1.1 x).trans_lt (w.3 x m)) ((w'.1.1 x).trans_lt (w'.3 x m'))).ne' (congrFun z x)

variable [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {v : L.Place} {k : ℕ} (F : Factor c.square)

theorem tendsto_excAt {ι : Type} [Finite ι] {x y : ℕ → L.Sub ι} {X Y} (h : Tendsto x atTop (𝓝 X)) (k : Tendsto y atTop (𝓝 Y)) (v a) :
    Tendsto (fun n => excessAtDepth (x n) (y n) v a) atTop (𝓝 (excessAtDepth X Y v a)) := by
  simpa only [Function.comp_def] using ((lipschitz_excessAtDepth v a).continuous.tendsto (X, Y)).comp (h.prodMk_nhds k)

theorem Approx.tendsto_excessAtDepth (h : Approx f B) (k : Approx g C) (v a) :
    Tendsto (fun n => excessAtDepth (F.K (f n)) (F.K (g n)) v a) atTop (𝓝 (excessAtDepth (F.K B) (F.K C) v a)) :=
  tendsto_excAt (h.K F) (k.K F) v a

theorem excAt_frame (f : Frame c) (b : IsProfile B) (p : IsProfile C) (v a) :
    f.k * excessAtDepth (f.factor.K B) (f.factor.K C) v a = excessAtDepth (c.K f.k B) (c.K f.k C) v a := by
  obtain ⟨B', h, b⟩ := exists_approx c.square b; obtain ⟨C', h', p⟩ := exists_approx c.square p
  have t {g B} (h : Approx g B) : Tendsto (fun n => c.K f.k (g n)) atTop (𝓝 (c.K f.k B)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => c.dist_K_le (h.1 n) h.2 _) h.3)
  have i φ := f.indep (f.off (c.on_K f.k φ)); have n := c.C.neutral f.const
  have bd {φ} (h : c.square.Fin φ) := f.packing.bundle_of_bundle_pack n (i φ) (f.factor.bundle_kernel_of_finite h)
  refine tendsto_nhds_unique (((h.tendsto_excessAtDepth _ h' v a).const_mul _).congr fun m => ?_)
    (tendsto_excAt (t h) (t h') v a)
  refine (congrArg _ (excAt_pack f.packing n (bd (b m)) (bd (p m)) (i _) (i _) v a)).trans ?_
  rw [Nat.card_fin, mul_div_cancel₀ _ f.pos.ne']

theorem excAt_factors (F' : Factor c.square) (p : IsProfile A) (p' : IsProfile A') (b : IsProfile B) (q : IsProfile C)
    (m : mass A + mass (B ⊔ C) ≤ F.width) (m' : mass A' + mass (B ⊔ C) ≤ F'.width) (v a) :
    F.width * excessAtDepth (F.K (A + B)) (F.K (A + C)) v a = F'.width * excessAtDepth (F'.K (A' + B)) (F'.K (A' + C)) v a := by
  have lim {f f' g g' A A' B C} (p : Approx f A) (p' : Approx f' A') (b : Approx g B) (q : Approx g' C) := tendsto_nhds_unique_of_eventuallyEq
    (((p.add b).tendsto_excessAtDepth F (p.add q) v a).const_mul F.width) (((p'.add b).tendsto_excessAtDepth F' (p'.add q) v a).const_mul F'.width)
  obtain ⟨t, -, n, h⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  have s {B : Z → ℝ} (p : IsProfile B) := Approx.smul p (n · |>.1.le) h
  refine lim (s p) (s p') (s b) (s q) (.of_forall fun i => ?_)
  have lt {A : Z → ℝ} {F : Factor c.square} (m : mass A + mass (B ⊔ C) ≤ F.width) : mass (t i • A) + mass (t i • B ⊔ t i • C) < F.width := by
    rw [show t i • B ⊔ t i • C = t i • (B ⊔ C) from funext fun z => (mul_max_of_nonneg _ _ (n i).1.le).symm, mass_smul, mass_smul, ← mul_add]
    exact (mul_le_mul_of_nonneg_left m (n i).1.le).trans_lt (mul_lt_of_lt_one_left F.width_pos (n i).2)
  choose f x fin using fun (B) (p : IsProfile B) => exists_approx c.square ((s p).1 i)
  have ev {A F} (p : IsProfile A) m := ((x _ p).mass.add ((x _ b).sup (x _ q)).mass).eventually (gt_mem_nhds (lt (F := F) m))
  exact lim (x _ p) (x _ p') (x _ b) (x _ q) (((ev p m).and (ev p' m')).mono fun j h => excAt_twist F F' (fin ..) (fin ..) (fin ..) (fin ..) h.1 h.2 v a)

theorem excAt_factor_curve (p : IsProfile A) (p' : IsProfile A') (b : IsProfile B) (q : IsProfile C) (m : mass A + mass (B ⊔ C) ≤ F.width)
    (m' : mass A' + mass (B ⊔ C) ≤ k) (v a) : F.width * excessAtDepth (F.K (A + B)) (F.K (A + C)) v a = excessAtDepth (c.K k (A' + B)) (c.K k (A' + C)) v a := by
  obtain rfl | pos := k.eq_zero_or_pos
  · have h := F.width_mul_excess_kernel_le (p.add b) (p.add q)
    have := F.width_pos
    grw [← excessAt_le_excess _ _ v a, ← add_sup, mass_add p (b.sup q), mass_add p b] at h
    refine (le_antisymm ?_ (mul_nonneg this.le (excAt_nonneg ..))).trans ((excAt_nonneg ..).antisymm ?_)
    · push_cast at m'; linarith [mass_nonneg p', mass_nonneg b]
    · grw [excessAt_le_excess, excess_le_rk₂, rk_le_card]; simp
  obtain ⟨f, rfl, -⟩ := Rules.exists_frame c pos countable_empty
  exact (excAt_factors F f.factor p p' b q m m' v a).trans (excAt_frame f (p'.add b) (p'.add q) v a)

theorem excAt_add (p : IsProfile A) (b : IsProfile B) (q : IsProfile C) (m : mass A + mass (B ⊔ C) ≤ F.width) (v a) :
    F.width * excessAtDepth (F.K (A + C)) (F.K (A + B)) v a = mass B - c.crossTail B C v a := by
  rw [excAt_factor_curve (k := ⌈mass (B ⊔ C)⌉₊) F p .zero q b (by rwa [sup_comm]) (by simp [sup_comm C, Nat.le_ceil]), zero_add, zero_add, excessAtDepth,
    c.rk_K b, max_eq_left (sub_nonneg.2 (by exact (mass_mono b (b.sup q) le_sup_left).trans (Nat.le_ceil _))), Nat.card_fin]
  change _ - c.crossTail B C v a - (_ - mass B) = _; ring

theorem excAt_kernel (b : IsProfile B) (q : IsProfile C) (m : mass (B ⊔ C) ≤ F.width) (v a) :
    F.width * excessAtDepth (F.K C) (F.K B) v a = mass B - c.crossTail B C v a := by simpa using excAt_add F .zero b q (by simpa) v a

theorem excAt_curve (p : IsProfile A) (b : IsProfile B) (q : IsProfile C) (m : mass A + mass (B ⊔ C) ≤ k) (v a) :
    excessAtDepth (c.K k (A + C)) (c.K k (A + B)) v a = mass B - c.crossTail B C v a := by
  obtain ⟨F, l⟩ := c.square.exists_wide (mass A + mass (B ⊔ C))
  rw [← excAt_add F p b q l, excAt_factor_curve F p p q b] <;> rwa [sup_comm]

theorem crossTail_eq (b : IsProfile B) (q : IsProfile C) (m : mass (B ⊔ C) ≤ F.width) (v) :
    c.crossTail B C v = fun a => mass B - F.width * excessAtDepth (F.K C) (F.K B) v a := funext fun a => by rw [excAt_kernel F b q m]; ring

variable (c) in
theorem wide_crossTail (b : IsProfile B) (q : IsProfile C) :
    ∀ᶠ F in wide c.square, ∀ v, c.crossTail B C v = fun a => mass B - F.width * excessAtDepth (F.K C) (F.K B) v a :=
  (wide_gt _).mono fun F l => crossTail_eq F b q l.le

theorem width_mul_tail_sub_cork_eq_crossTail (h : Crossing c.square A B C) (m : mass (A + B + C) < F.width) (v a) :
    F.width * (tail (sheaf (F.K (A + B)) ⊔ sheaf (F.K (A + C))) v a - sheafCorank (sheaf (F.K (A + B)) ⊔ sheaf (F.K (A + C)))) = c.crossTail B C v a := by
  obtain ⟨-, _, _, _⟩ := h.masses
  have := excAt_add F h.1.profile h.2.profile h.3.profile
    (by rw [← mass_add h.1.profile (h.2.profile.sup h.3.profile), add_sup, h.sup_eq]; exact m.le) v a
  rw [excAt_eq_sub (F.bundle_kernel_of_finite h.fin₂) (F.bundle_kernel_of_finite h.fin₁), sup_comm, exc, sup_comm (F.K _), h.sup_K' F m] at this
  linarith [rk_K_eq F h.1.profile (by linarith), rk_K_eq F h.fin₁.profile (by linarith), mass_add h.1.profile h.2.profile]

theorem width_mul_locLen_eq_crossLen (h : Crossing c.square A B C) (m : mass (A + B + C) < F.width) (v) :
    F.width * locLen (sheaf (F.K (A + B)) ⊔ sheaf (F.K (A + C))) v = c.crossLen B C v := by
  simp only [locLen, ← integral_const_mul, width_mul_tail_sub_cork_eq_crossTail F h m, Curve.crossLen]

theorem Approx.crossTail (h : Approx f B) (k : Approx g C) (v a) :
    Tendsto (fun n => c.crossTail (f n) (g n) v a) atTop (𝓝 (c.crossTail B C v a)) := by
  obtain ⟨F, l⟩ := (wide_gt (C := c.square) (Rules.mass (B ⊔ C))).exists
  rw [crossTail_eq F h.2 k.2 l.le]
  exact (h.mass.sub ((k.tendsto_excessAtDepth F h v a).const_mul _)).congr'
    (((h.sup k).mass.eventually (ge_mem_nhds l)).mono fun n l => (congrFun (crossTail_eq F (h.1 n) (k.1 n) l v) a).symm)

variable (c) in
def crossTo (B C : Z → ℝ) (v : L.Place) (a : ℝ) : ℝ := ∫ b in Ioc 0 a, c.crossTail B C v b

theorem crossTo_eq (b : IsProfile B) (q : IsProfile C) (m : mass (B ⊔ C) ≤ F.width) (p : 0 ≤ a) (v) :
    crossTo c B C v a = a * mass B - F.width * excessUpToDepth (F.K C) (F.K B) v a := by
  rw [crossTo, crossTail_eq F b q m, integral_sub (by simp) ((integrableOn_excessAtDepth ..).const_mul _), integral_const_mul]; simp [p, excessUpToDepth]

theorem Approx.crossTo (h : Approx f B) (k : Approx g C) (p : 0 ≤ a) (v) :
    Tendsto (fun n => crossTo c (f n) (g n) v a) atTop (𝓝 (crossTo c B C v a)) := by
  obtain ⟨F, l⟩ := (wide_gt (C := c.square) (Rules.mass (B ⊔ C))).exists
  rw [crossTo_eq F h.2 k.2 l.le p]
  exact ((h.mass.const_mul a).sub ((((continuous_excessUpToDepth continuous_fst continuous_snd continuous_const v).tendsto (_, _)).comp
    ((k.K F).prodMk_nhds (h.K F))).const_mul _)).congr'
    (((h.sup k).mass.eventually (ge_mem_nhds l)).mono fun n l => (crossTo_eq F (h.1 n) (k.1 n) l p v).symm)

section
variable (p : IsProfile B) (q : IsProfile C)
include p q

theorem continuous_crossTo (n : 0 ≤ a) : Continuous (crossTo c B C · a) := by
  obtain ⟨F, l⟩ := c.square.exists_wide (mass (B ⊔ C))
  simp only [crossTo_eq F p q l n]; exact continuous_const.sub ((continuous_excTo_place ..).const_mul _)

theorem crossTail_le_mass : c.crossTail B C v a ≤ mass B := by
  obtain ⟨F, e⟩ := (wide_crossTail c p q).exists
  simp [e, F.width_pos]

theorem crossTail_comm : c.crossTail B C = c.crossTail C B := by
  obtain ⟨F, e, e', l, l'⟩ := ((wide_crossTail c p q).and <| (wide_crossTail c q p).and <| (wide_gt (mass B)).and (wide_gt (mass C))).exists
  ext v a; simp only [e, e', excessAtDepth_swap (F.K C)]; linarith [rk_K_eq F p l.le, rk_K_eq F q l'.le]

theorem crossTail_mono (p' : IsProfile B') (q' : IsProfile C') (l : B ≤ B') (l' : C ≤ C') : c.crossTail B C v a ≤ c.crossTail B' C' v a := by
  have key {B C C' : Z → ℝ} (p : IsProfile B) (q : IsProfile C) (q' : IsProfile C') (l : C ≤ C') : c.crossTail B C v a ≤ c.crossTail B C' v a := by
    obtain ⟨F, e, e'⟩ := ((wide_crossTail c p q).and (wide_crossTail c p q')).exists
    have := F.width_pos
    simp only [e, e']; grw [F.K_anti q q' l]
  grw [key p q q' l', crossTail_comm p q', key q' p p' l, crossTail_comm p' q']

theorem crossTail_nonneg : 0 ≤ c.crossTail B C v a := by
  obtain ⟨F, e⟩ := (wide_crossTail c .zero .zero).exists
  simpa [e, (Clean.of_le le_rfl).excessAtDepth_eq_of_clean] using crossTail_mono (c := c) (v := v) (a := a) .zero .zero p q p.1 q.1

theorem antitone_crossTail : Antitone (c.crossTail B C v) := by
  obtain ⟨F, e⟩ := (wide_crossTail c p q).exists
  exact e v ▸ fun a b l => sub_le_sub_left ((monotone_excAt ..).const_mul F.width_pos.le l) _

theorem exists_gt_crossTail (h : 0 < c.crossTail B C v a) : ∃ b > a, 0 < c.crossTail B C v b := by
  obtain ⟨F, e⟩ := (wide_crossTail c p q).exists
  have : ContinuousWithinAt (c.crossTail B C v) (Ici a) a := e v ▸ continuousWithinAt_const.sub ((continuousWithinAt_excessAtDepth ..).const_mul _)
  exact (eventually_mem_nhdsWithin.and ((this.mono Ioi_subset_Ici_self).eventually (lt_mem_nhds h))).exists

theorem measurable_crossLen : Measurable (c.crossLen B C) := by
  obtain ⟨F, e⟩ := (wide_crossTail c p q).exists
  exact (StronglyMeasurable.integral_prod_right (f := c.crossTail B C) (Measurable.stronglyMeasurable (by simp only [Function.uncurry_def, e]; fun_prop))).measurable

theorem crossLen_nonneg : 0 ≤ c.crossLen B C v := integral_nonneg fun _ => crossTail_nonneg p q

theorem crossLen_comm : c.crossLen B C v = c.crossLen C B v := by rw [Curve.crossLen, crossTail_comm p q]; rfl

theorem crossTail_of_le (h : c.crossTail B C v a = 0) (l : a ≤ b) : c.crossTail B C v b = 0 :=
  ((antitone_crossTail p q l).trans h.le).antisymm (crossTail_nonneg p q)

theorem crossLen_eq (h : c.crossTail B C v a = 0) : c.crossLen B C v = crossTo c B C v a :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self fun _ m =>
    crossTail_of_le p q h (le_of_not_ge fun l => m.2 ⟨m.1, l⟩)

theorem crossLen_le (n : 0 ≤ a) (h : c.crossTail B C v a = 0) : c.crossLen B C v ≤ a * mass B := by
  obtain ⟨F, l⟩ := c.square.exists_wide (mass (B ⊔ C))
  simp [crossLen_eq p q h, crossTo_eq F p q l n, F.width_pos]

theorem vanishes_iff (m : mass (B ⊔ C) ≤ F.width) : c.Vanishes C B v a ↔ excessUpToDepth (F.K C) (F.K B) v a = 0 := by
  simp [Curve.Vanishes, excTo_eq_zero, crossTail_eq F p q m, F.width_pos.ne']

theorem vanishes_iff_crossTo (n : 0 ≤ a) : c.Vanishes C B v a ↔ crossTo c B C v a = a * mass B := by
  obtain ⟨F, l⟩ := c.square.exists_wide (mass (B ⊔ C))
  simp [vanishes_iff F p q l, crossTo_eq F p q l n, F.width_pos.ne']

theorem isClosed_vanishes (a) : IsClosed {v | c.Vanishes C B v a} := by
  obtain ⟨F, l⟩ := c.square.exists_wide (mass (B ⊔ C))
  simp only [vanishes_iff F p q l]; exact isClosed_eq (continuous_excTo_place ..) continuous_const

end
end Crossings

namespace Curve.Vanishes
open Crossings GaussianFoundations.Cross Rules Filter Set MeasureTheory Graphs
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] {v : L.Place}
  {A B B' C C' : Z → ℝ} {a b : ℝ}

theorem of_le (h : c.Vanishes C B v a) (l : b ≤ a) : c.Vanishes C B v b := fun x m => h x ⟨m.1, m.2.trans_le l⟩

theorem of_lt (h : ∀ b ∈ Ioo 0 a, c.Vanishes C B v b) : c.Vanishes C B v a := fun x m =>
  let ⟨b, l, l'⟩ := exists_between m.2; h b ⟨m.1.trans_lt l, l'⟩ x ⟨m.1, l⟩

variable [GraphBoxes c]

theorem trans (h : c.Vanishes C B v a) (k : c.Vanishes B A v a) (p : IsProfile A) (q : IsProfile B) (r : IsProfile C) : c.Vanishes C A v a := by
  obtain ⟨F, l₁, l₂, l₃⟩ := ((wide_gt (C := c.square) (mass (B ⊔ C))).and <| (wide_gt (mass (A ⊔ B))).and (wide_gt (mass (A ⊔ C)))).exists
  rw [vanishes_iff F q r l₁.le] at h; rw [vanishes_iff F p q l₂.le] at k; rw [vanishes_iff F p r l₃.le]
  exact le_antisymm (by linarith [excTo_triangle (F.K C) (F.K B) (F.K A) v a]) (excessUpToDepth_nonneg ..)

theorem refl (p : IsProfile B) (q : IsProfile C) (l : B ≤ C) : c.Vanishes C B v a :=
  let ⟨F, m⟩ := c.square.exists_wide (mass (B ⊔ C)); (vanishes_iff F p q m).2 (excTo_of_le (F.K_anti p q l))

theorem mono (h : c.Vanishes C B v a) (p : IsProfile B) (q : IsProfile C) (p' : IsProfile B') (q' : IsProfile C') (l : B' ≤ B) (l' : C ≤ C') :
    c.Vanishes C' B' v a := (refl q q' l').trans (h.trans (refl p' p l) p' p q) p' q q'

theorem of_approx {f g} (p : Approx f B) (q : Approx g C) (h : ∀ n, c.Vanishes (g n) (f n) v a) : c.Vanishes C B v a :=
  fun b m => tendsto_nhds_unique ((p.crossTail q v b).congr (h · b m)) p.mass

theorem le_crossLen (h : c.Vanishes C B v a) (p : IsProfile B) (q : IsProfile C) (z : c.crossTail B C v b = 0) : a * mass B ≤ c.crossLen B C v := by
  obtain l | n := le_total a 0
  · exact (mul_nonpos_of_nonpos_of_nonneg l (mass_nonneg p)).trans (crossLen_nonneg p q)
  rw [← (vanishes_iff_crossTo p q n).1 h, crossLen_eq p q (crossTail_of_le p q z (le_max_right a b))]
  exact setIntegral_mono_set (antitone_crossTail p q).intervalIntegrable.1 (.of_forall fun _ => crossTail_nonneg p q)
    (.of_forall (Ioc_subset_Ioc_right (le_max_left ..)))

end GaussianFoundations.Curve.Vanishes
