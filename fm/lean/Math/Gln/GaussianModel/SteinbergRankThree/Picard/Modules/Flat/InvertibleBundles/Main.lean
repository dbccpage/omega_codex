import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.FillingLemma
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LeafwiseExact
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.InvertibleBundles.Roofs

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations Maass Hodge Variety Family Flat Inverse Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]

theorem Inverse.Thinning.equivalent (T : Thinning v 1) {𝓕 : Family v.variety} {w : ℕ → ℕ} {a : ℝ} {Z} (a0 : 0 < a) (unit : ∀ n, w n = a * 𝓕.unit n)
    (z : 𝓕.Over Z) (h : ∀ k, ∀ᶠ n in 𝓕.𝒰, Cert v k (T.q n) (w n) (Z n))
    (full : ∀ s : ℕ, 0 < s → (a + a / s) ^ 2 ≤ 𝓕.hull (Z * fun n => T.q n ^ ⌈a / s * 𝓕.unit n⌉₊) ((a + a / s) ^ 2)) :
    ∃ R, 𝓕.Equivalent Z R ∧ 𝓕.Equivalent (fun n => T.q n ^ w n) R := by
  obtain ⟨k, h, t⟩ := ((slow_of_eventually (.of_forall h)).and slow_tendsto).exists
  obtain ⟨R, h⟩ := skolem.1 h
  obtain ⟨r : 𝓕.Over R, h⟩ := eventually_and.1 h
  have mem {i} (p : 0 < i) : ∀ᶠ n in 𝓕.𝒰, i ∈ Ioc 0 (k n) := by simpa [p] using t.eventually_ge_atTop i
  have incl : 𝓕.Incl (fun n => T.q n ^ w n) R ∧ 𝓕.Incl Z R := forall₂_and.1 fun ε e => eventually_and.1 <| by
    obtain ⟨i, p, l⟩ := Real.exists_nat_pos_inv_lt e
    filter_upwards [h, mem p] with n h m using ⟨(h i m).1.mono l.le, (h i m).2.1.mono l.le⟩
  have q (s : ℕ) := T.even_ceil 𝓕 (b := a / s) (by positivity)
  have key {X} (x : 𝓕.Over X) (i : 𝓕.Incl X R)
      (full : ∀ s : ℕ, 0 < s → (a + a / s) ^ 2 ≤ 𝓕.hull (X * fun n => T.q n ^ ⌈a / s * 𝓕.unit n⌉₊) ((a + a / s) ^ 2)) : 𝓕.Equivalent X R := by
    refine i.equivalent x r fun η e => ?_
    obtain ⟨s, l, p⟩ := (((tendsto_const_div_atTop_nhds_zero_nat a).eventually_lt_const e).and (eventually_gt_atTop 0)).exists
    have o := (q s).rational.over
    refine ⟨_, _, ⟨(q s).wide l, (a / s) ^ 2, by positivity, by simp [(q s).hull_eq (by positivity) (sq_nonneg _)]⟩, full s p, fun Λ =>
      hull_le_sq_of_few (r.mul o) (by positivity) ((full s p).trans (((i.covers x r).mul_right o).hull_le (r.mul o) (x.mul o) (sq_nonneg _))) fun j z => ?_⟩
    filter_upwards [h, mem z, mem p] with n h m m'
    simpa only [unit, add_mul, div_mul_eq_mul_div, Pi.mul_apply] using (h j m).2.2 s m'
  have e : Even 𝓕 (fun n => T.q n ^ w n) a := by simpa [← unit] using T.even_ceil 𝓕 a0.le
  exact ⟨R, key z incl.2 full, key e.rational.over incl.1 fun s _ => by simp [(e.mul (q s)).hull_eq (by positivity) (sq_nonneg _)]⟩

variable (v)

noncomputable def Inverse.thinning : Thinning v 1 := (nonempty_thinning v one_pos).some

def Inverse.Roomy (u : ℕ → ℕ) : Prop :=
  ∀ k j : ℕ, 0 < j → ∀ᶠ n in hyperfilter ℕ, ∀ Z, Stack v Z (j * u n) 1 → Cert v k ((thinning v).q n) (j * u n) Z

def units : Filter (ℕ → ℝ) where
  sets := {T | ∃ s : ℕ → Set ℕ, (∀ n, s n ∈ multiples) ∧ ∀ u : ℕ → ℕ, (∀ n, u n ∈ s n) → Roomy v u → (fun n => (u n : ℝ)) ∈ T}
  univ_sets := ⟨fun _ => .univ, by simp⟩
  sets_of_superset h s := h.imp fun _ h => ⟨h.1, fun u m r => s (h.2 u m r)⟩
  inter_sets := fun ⟨_, s, h⟩ ⟨_, t, k⟩ => ⟨_, fun n => inter_mem (s n) (t n), fun u m r => ⟨h u (m · |>.1) r, k u (m · |>.2) r⟩⟩

instance : (units v).NeBot := ⟨fun h => by
  obtain ⟨s, m, h⟩ := empty_mem_iff_bot.2 h
  choose N p m using m
  obtain ⟨k, c, t⟩ := ((slow_of_eventually ((eventually_gt_atTop 0).mono fun _ z => (thinning v).eventually_roofs_thin_products z p)).and slow_tendsto).exists
  obtain ⟨M, c⟩ := skolem.1 c
  refine h _ (fun n => m n _ (M n).pos) fun i j z => ?_
  filter_upwards [c, t.eventually_ge_atTop i, t.eventually_ge_atTop j] with n c a b Z x using (c j (mem_Ioc.2 ⟨z, b⟩) Z x).mono a⟩

theorem units_le : units v ≤ atTop := fun _ h => let ⟨u, h⟩ := mem_atTop_sets.1 h
  ⟨_, fun n => multiples_le (tendsto_natCast_atTop_atTop.eventually_ge_atTop (u n)), fun _ l _ => h _ l⟩

theorem Inverse.units_of_eventually {ι : Type} [Countable ι] [Nonempty ι] {Q : ι → ℕ → ℕ → Prop} (h : ∀ i, ∀ᶠ n in atTop, ∀ᶠ t in multiples, Q i n t) :
    ∀ᶠ u : ℕ → ℝ in units v, ∃ m : ℕ → ℕ, (∀ n, u n = m n) ∧ Roomy v m ∧ ∀ i, ∀ᶠ n in atTop, Q i n (m n) := by
  obtain ⟨f, s⟩ := exists_surjective_nat ι
  refine ⟨_, fun n => (eventually_all_finset (range n)).2 fun c _ => eventually_imp_distrib_left.2 (@id (∀ᶠ t in multiples, Q (f c) n t)),
    fun u m r => ⟨u, fun _ => rfl, r, s.forall.2 fun c => ?_⟩⟩
  filter_upwards [h (f c), eventually_gt_atTop c] with n h l using m n c (mem_range.2 l) h

variable {v} {B B' : (ℕ → ℝ) → ℕ → Sys Ω} {ξ ξ' : v.variety.Cl}

theorem units_le_hull {B : ℕ → (ℕ → ℝ) → ℕ → Sys Ω} {ξ : ℕ → v.variety.Cl} (b : ∀ s, IsBundle (B s) (ξ s)) (l : ∀ s, 0 ≤ ξ s ⬝ ξ s) :
    ∀ᶠ u in units v, ∀ 𝓕 : Family v.variety, 𝓕.unit = u → ∀ s, ξ s ⬝ ξ s ≤ 𝓕.hull (B s u) (ξ s ⬝ ξ s) := by
  have p (i : ℕ) : (0 : ℝ) < 1 / (i + 1) := by positivity
  filter_upwards [units_of_eventually v fun i : ℕ × ℕ => eventually_full (b i.1) (l i.1) (p i.2) (p i.2)]
  rintro _ ⟨m, e, -, h⟩ 𝓕 rfl s
  have o := ((b s).over 𝓕 𝓕.unit).sourced
  refine (sub_zero _).ge.trans (le_of_tendsto_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.const_sub _)
    ((tendsto_hullAt o (l s)).comp Power.tendsto_widths) fun i => le_hullAt_of_eventually o (p i) (l s) ?_)
  filter_upwards [𝓕.le_atTop (h (s, i))] with n h
  simpa only [Family.term, e] using h.mono fun _ h => h _ (e n)

theorem units_stack (b : IsBundle B ξ) {j : ℕ} (z : 0 < j) (e : ξ = (j : ℝ) • v.H) : ∀ᶠ u in units v, ∀ 𝓕 : Family v.variety, 𝓕.unit = u →
    𝓕.𝒰 = hyperfilter ℕ → ∀ Z, (∀ᶠ n in 𝓕.𝒰, Stack v (Z n) (j * 𝓕.unit n) 1) → 𝓕.Equivalent (B u) Z := by
  subst e
  let T := thinning v
  have one : v.H ⬝ v.H = 1 := by simp
  have vol (a : ℝ) : ((j : ℝ) • v.H + a • v.H) ⬝ ((j : ℝ) • v.H + a • v.H) = (j + a) ^ 2 := by simp only [← add_smul, dot_smul, smul_dot, one]; ring
  let Q (s : ℕ) : Approx ((j / (s + 1 : ℕ) : ℝ) • v.H) :=
    ⟨T.q, fun _ => j / (s + 1 : ℕ), (T.stack · |>.finite), fun _ => by positivity, (one_smul ℝ v.H ▸ T.tendsto).const_smul _⟩
  filter_upwards [units_of_eventually v (T.eventually_roofs_of_isBundle b z), units_le_hull (fun s => b.mul (Q s).isBundle) fun s => (sq_nonneg _).trans (vol _).ge]
  rintro _ ⟨m, e, roomy, h⟩ full 𝓕 rfl f Z x
  have unit (n) : (j * m n : ℕ) = j * 𝓕.unit n := by simp [e]
  have even := even_of_stack x
  obtain ⟨R, p, q⟩ := T.equivalent (by positivity) unit (b.over 𝓕 𝓕.unit) (fun k => 𝓕.le_atTop ((h k).mono fun n h => h _ (e n)))
    fun | s + 1, _ => vol _ ▸ full 𝓕 rfl s
  obtain ⟨R', p', q'⟩ := T.equivalent (by positivity) unit even.rational.over
    (fun k => by filter_upwards [x, f ▸ roomy k j z] with n x h using h _ (e n ▸ x))
    fun s _ => by simp [(even.mul (T.even_ceil 𝓕 (b := j / s) (by positivity))).hull_eq (by positivity) (sq_nonneg _)]
  exact (p.trans q.symm).trans (q'.trans p'.symm)

theorem units_equivalent (b : IsBundle B ξ) {j : ℕ} (z : 0 < j) (e : ξ = (j : ℝ) • v.H) :
    ∀ᶠ u in units v, ∀ 𝓕 : Family v.variety, 𝓕.unit = u → 𝓕.𝒰 = hyperfilter ℕ → ∀ φ, IsThin S φ → ∀ T : ℕ → Frame Ω G P, (∀ n, T n ∈ v.frames) →
      (∀ᶠ n in 𝓕.𝒰, (T n).width = j * 𝓕.unit n) → 𝓕.Equivalent (B u) fun n => v.pad (T n) (φ n) := by
  filter_upwards [units_stack b z e] with u h 𝓕 e f φ t T m w
  refine h 𝓕 e f _ ?_
  filter_upwards [w, 𝓕.one_le] with n w l
  exact w ▸ stack_pad (m n) ⟨v.subset (m n), t.small n, (t.wide n).trans (w ▸ one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 z) l)⟩ (t.ne_zero n) (t.wide n)

variable (b : IsBundle B ξ) (b' : IsBundle B' ξ') (e : ξ + ξ' = v.H)
include b b' e

theorem units_inverse : ∀ᶠ u in units v, ∀ 𝓕 : Family v.variety, 𝓕.unit = u → 𝓕.𝒰 = hyperfilter ℕ → 𝓕.Inverse (B u) (B' u) := by
  filter_upwards [units_stack (b.mul b') one_pos (by simpa)] with u h 𝓕 e f
  exact ⟨fun n => (b.finite u n).over, fun n => (b'.finite u n).over, (pads_stack 𝓕 _).mono fun _ s => h 𝓕 e f _ (by simpa)⟩

theorem units_undoes : ∀ᶠ u in units v, ∀ 𝓕 : Family v.variety, 𝓕.unit = u → 𝓕.𝒰 = hyperfilter ℕ → ∀ φ, IsThin S φ → Undoes 𝓕 φ (B u) (B' u) := by
  filter_upwards [units_equivalent (b.mul b') one_pos (by simpa), units_inverse b b' e] with u h i 𝓕 e f φ t
  exact ⟨(i 𝓕 e f).mild, (i 𝓕 e f).symm.mild, fun m w => h 𝓕 e f φ t _ m (by simpa)⟩

end SteinbergRankThree.Picard.Modules
