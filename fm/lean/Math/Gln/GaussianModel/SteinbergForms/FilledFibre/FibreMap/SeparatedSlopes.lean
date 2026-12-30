import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.GeneratorWeights

noncomputable section

namespace SteinbergForms.Filling.Map
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open Filling.Divisor (std deg)

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G) {ε a b w : ℝ}
  {D : Filling.Divisor n} {e f g : Y.Pt → Bop K} {r : Fin 2 → Fin n → ℝ}

def Above (r : Fin 2 → Fin n → ℝ) (a : ℝ) : AddSubgroup (Y.Pt → Bop K) where
  carrier := {f | ∃ C, ∀ s ≥ (0 : ℝ), ∀ᶠ y in (T.vertex 1 (s • r)).mean.ae, Deep (s * a - C) (f y)}
  zero_mem' := ⟨0, fun _ _ => .of_forall fun _ => .zero⟩
  neg_mem' := .imp fun _ h s p => (h s p).mono fun _ => .neg
  add_mem' := fun ⟨C, h⟩ ⟨D, k⟩ => ⟨max C D, fun s p => ((h s p).and (k s p)).mono fun _ h =>
    (h.1.mono (sub_le_sub_left (le_max_left ..) _)).add (h.2.mono (sub_le_sub_left (le_max_right ..) _))⟩

variable {T}

theorem above_mono (h : f ∈ Above T r a) (l : b ≤ a) : f ∈ Above T r b := h.imp fun _ h s p => (h s p).mono fun _ h => h.mono (by gcongr)

theorem above_mul : f ∈ Above T r a → g ∈ Above T r b → f * g ∈ Above T r (a + b)
  | ⟨C, h⟩, ⟨D, k⟩ => ⟨C + D, fun s p => ((h s p).and (k s p)).mono fun _ h => h.1.mul h.2 (by linarith)⟩

theorem above_perm (h : f ∈ Above T r a) (π : Equiv.Perm Site) : π • f ∈ Above T r a := by simpa [Above, Deep] using h

theorem above_of_mem (h : f ∈ Y.forms D) (d : deg D = fun _ => w) (p : 0 ≤ w) (l : ∀ k i, |r k i| ≤ 1) (q : ∀ s : ℝ, (T.vertex 1 (s • r)).height D = -(s * a)) :
    f ∈ Above T r (a - 2 * w) := (Y.bounded h).imp fun C h s z => by
  filter_upwards [(T.vertex 1 (s • r)).ae_le h, T.ae_weight 1 0 (T.vertex 1 (s • r)).toList D] with y h e
  have u (k) : ⨆ i, -(s * r k i) ≤ s := ciSup_le fun i => by nlinarith [abs_le.1 (l k i)]
  simp only [T.vertex_zero, Fibre.gauss_weight, T.height_eq, q, d, Fin.sum_univ_two, Pi.zero_apply, zero_sub, Pi.smul_apply, smul_eq_mul, Forms.weight] at e
  exact h.trans (Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le (by grw [e, u, u]; linarith))

variable (n) in
def IsRay (r : Fin 2 → Fin n → ℝ) : Prop := (∀ k i, |r k i| ≤ 1) ∧ ∀ k, r k 0 = 0

theorem IsRay.neg (u : IsRay n r) : IsRay n (-r) := by simpa [IsRay] using u

omit [NeZero n] in
@[simp] theorem height_coord (r k i) : (T.vertex 1 r).height (.single (.coord k i) 1) = r k i := by simpa using T.height_eq 1 r k i

theorem IsRay.height (u : IsRay n r) (s : ℝ) : (T.vertex 1 (s • r)).height (std n 1) = 0 := by simp [Filling.Divisor.std_apply, u.2]

theorem IsRay.above (u : IsRay n r) (h : f ∈ Y.forms (w • std n 1)) (p : 0 ≤ w) : f ∈ Above T r (-(2 * w)) := by
  simpa using above_of_mem (T := T) (a := 0) h (by ext; simp) p u.1 (by simp [u.height])

theorem IsRay.eq_zero (u : IsRay n r) (m : f ∈ Y.forms (w • std n 1)) (h : f ∈ Above T r a) (k : f ∈ Above T (-r) b) (p : 0 < a + b) : Y.gauss.rank f = 0 := by
  wlog o : Off Y.sites f generalizing f
  · obtain ⟨π, o⟩ := Y.exists_off Y.countable m
    simpa using this (Y.perm_mem π m) (above_perm h π) (above_perm k π) o
  have side {r a} (u : IsRay n r) (h : f ∈ Above T r a) : ∃ C, ∀ s ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (Y.act (ε • std n 1) ((w + ε) • std n 1) f).act (Y.gauss.lattice _) ≤ twist (s * a - C) ((T.vertex 1 (s • r)).lattice _) := by
    obtain ⟨C, h⟩ := h
    refine ⟨C + 1, fun s p => ?_⟩
    have v := ((T.vertex 1 (s • r)).vanishes_iff_ae (t := s * a - C) m).2 ((h s p).mono fun y h => by simpa [u.height] using Bop.deep_iff.1 h)
    filter_upwards [nhdsWithin_le_nhds (((continuous_mul_const (∑ k, ⨆ i, -(s * r k i))).tendsto' 0 0 (by simp)).eventually_le_const one_pos)] with ε l
    have := (T.lattice_le_twist 1 0 1 (s • r) (ε • std n 1)).trans (c := twist (-1) ((T.vertex 1 (s • r)).lattice _)) (by gcongr; simpa [mul_add] using l)
    grw [← T.vertex_zero, this, act_twist, (T.vertex 1 (s • r)).act_le (v.mono le_rfl (by simp [add_smul])) o, twist_twist]
    exact Eq.le (by ring_nf)
  obtain ⟨⟨C, h⟩, D, k⟩ := And.intro (side u h) (side u.neg k)
  refine (Y.gauss.rank_congr (Frames.List.Vanishes.eq_zero (v := Y.gauss.toList) (D := w • std n 1) fun t => ?_)).trans (by simp [Frames.List.rank])
  obtain ⟨s, z, l⟩ := ((eventually_ge_atTop 0).and ((tendsto_id.atTop_mul_const p).eventually_ge_atTop (2 * t + C + D))).exists
  obtain ⟨ε, h, k, e⟩ := ((h s z).and ((k s z).and self_mem_nhdsWithin)).exists
  have := (le_inf h k).trans (T.concave (t := 1 / 2) _ _ _ _ _ _ (by norm_num))
  rw [show (1 / 2 : ℝ) • s • r + (1 - 1 / 2 : ℝ) • s • -r = 0 by module, T.vertex_zero] at this
  exact (Y.gauss.vanishes_of_act_le (Filling.Divisor.ample_std.smul e) (.of_mem m o (by simp [add_smul])) this).mono (by dsimp at l; linarith) (by simp [add_smul])

def copies {P : Type} {M : ℕ} (π : Fin M → Equiv.Perm Site) (c : Fin M → Bop K) (f : P → Bop K) : P → Bop K := ∑ j, π j • f * fun _ => c j

omit [NeZero n] in
theorem exists_copies (h : f ∈ Y.ring) {M : ℕ} (p : 0 < M) : ∃ (π : Fin M → Equiv.Perm Site) (c : Fin M → Bop K),
    (Y.gauss.mean fun y => (f y).rank * (1 - (copies π c f y).rank)) ≤ 2 / M := by
  obtain ⟨S, c, o⟩ := Y.exists_sites fun _ : Unit => h
  replace o (y) : On S (Bop.val (f y)).range := Class.HasMap.image (o () y) (Class.top _)
  have this (M : ℕ) : ∃ π : Fin M → Equiv.Perm Site, ∀ y, rk (Finset.univ.sup fun j => perm (π j) (Bop.val (f y)).range) = 1 - (1 - (f y).rank) ^ M := by
    induction M with
    | zero => simp
    | succ M ih =>
      obtain ⟨π, e⟩ := ih
      obtain ⟨g, d⟩ := Site.exists_disjoint c (Set.countable_iUnion fun j => c.image (π j))
      refine ⟨Fin.cons g π, fun y => ?_⟩
      have := On.indep (On.image (o y) g) (Class.finsetSup (s := .univ) (On _) fun j _ => On.mono (On.image (o y) (π j)) (Set.subset_iUnion (π · '' S) j)) d.symm
      simp only [Fin.univ_succ, Finset.sup_cons, Finset.sup_map, Function.comp_def, Function.Embedding.coeFn_mk, Fin.cons_zero, Fin.cons_succ]
      rw [this.rk_sup, e, Emb.rk_eq]; simp [Bop.rank]; ring
  obtain ⟨π, e⟩ := this M
  obtain ⟨c, l⟩ := Y.gauss.exists_column (a := .of fun (_ : Unit) j => π j • f) (b := (0 : Matrix Unit Unit _)) (ε := 1 / M)
    (fun _ j => h.imp fun _ => Y.perm_mem (π j)) (fun _ _ => zero_mem _) (by positivity)
  refine ⟨π, (c · ()), ?_⟩
  set F := copies π (c · ()) f
  have row (y) : (Bop.toMap ((Matrix.of fun (_ : Unit) j => π j • f).map (· y))).range = Finset.univ.sup fun j => perm (π j) (Bop.val (f y)).range := by
    rw [range_row]; congr! 2; simp [Lin.Map.range, Lin.Map.image]
  have col (y) : Bop.toMap ((Matrix.of fun (_ : Unit) j => π j • f).map (· y) * c) = Bop.val (F y) := by ext; simp [Bop.toMap_apply, Matrix.mul_apply, F, copies]
  have le (y) : (F y).rank ≤ 1 - (1 - (f y).rank) ^ M := by
    rw [← e, ← row, Bop.rank, ← col, Bop.toMap_mul, Lin.Map.range, Lin.Map.image_comp]; exact rk_mono (Lin.Map.image_mono _ le_top)
  have zero (y : Y.Pt) : (Bop.toMap ((0 : Matrix Unit Unit (Y.Pt → Bop K)).map (· y))).range = ⊥ := by
    rw [show Bop.toMap _ = 0 by ext; simp [Bop.toMap_apply]]; simp
  simp only [zero, row, col, excess_bot₂, min_eq_right (rk_le_one _)] at l
  simp only [e] at l
  refine (Y.gauss.mean.mono (g := fun y => 1 / M + (1 - (1 - (f y).rank) ^ M - (F y).rank)) fun y => ?_).trans ?_
  · have z := (f y).rank_nonneg; have u := (f y).rank_le_one
    have x := pow_nonneg (sub_nonneg.2 u) M
    have : (f y).rank * (1 - (f y).rank) ^ M ≤ 1 / M := (le_div_iff₀ (by positivity)).2 <| by
      have := (mul_le_mul_of_nonneg_right (one_add_mul_le_pow (a := (f y).rank) (by linarith) M) x).trans
        ((mul_pow ..).ge.trans (pow_le_one₀ (by nlinarith) (by nlinarith)))
      linarith
    nlinarith [le y]
  rw [Weight.map_add, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq]; simp only [Bop.rank] at l ⊢; linarith [show (2 / M : ℝ) = 2 * (1 / M) by ring]

omit [NeZero n] in
theorem rank_copies {M : ℕ} (π : Fin M → Equiv.Perm Site) (c : Fin M → Bop K) (f : Y.Pt → Bop K) (y) : (copies π c f y).rank ≤ M * (f y).rank := by
  rw [copies, Finset.sum_apply]
  exact (Finset.le_sum_of_subadditive Bop.rank (by simp) Bop.rank_add_le ..).trans ((Finset.sum_le_sum fun j _ => Bop.rank_mul_le_left (π j • f y) (c j)).trans (by simp))

variable (e f) in
def weighted : ℝ := Y.gauss.mean fun y => (e y).rank * (f y).rank

theorem IsRay.weighted_le (u : IsRay n r) (w0 : 0 < w) (me : e ∈ Y.forms (w • std n 1)) (mf : f ∈ Y.forms (w • std n 1) ⊓ Above T r a)
    (mg : g ∈ Y.forms (w • std n 1) ⊓ Above T (-r) b) {k M : ℕ} (gap : 8 * w < k * (a + b)) (p : 0 < M) :
    weighted e f ≤ (k + 2) ^ (2 * (n - 1)) * (k * (M * weighted e (f - g))) + k * (2 / M) := by
  obtain ⟨π, c, l⟩ := exists_copies ⟨_, mf.1⟩ p
  have mem {r a f} (u : IsRay n r) (m : f ∈ Y.forms (w • std n 1) ⊓ Above T r a) : copies π c f ∈ Y.forms (w • std n 1) ⊓ Above T r a :=
    sum_mem fun j _ => ⟨Y.mul_mem' (Y.perm_mem _ m.1) (Y.const_mem _),
      above_mono (above_mul (above_perm m.2 _) (u.above (by simpa using Y.const_mem (c j)) le_rfl)) (by simp)⟩
  replace mf := mem u mf; replace mg := mem u.neg mg
  have diff := rank_copies π c (f - g)
  rw [show copies π c (f - g) = copies π c f - copies π c g by simp [copies, smul_sub, sub_mul]] at diff
  generalize copies π c f = F, copies π c g = H at *
  have this (k : ℕ) : ∃ A ∈ Y.forms (((k + 1) * w) • std n 1) ⊓ Above T r (k * a - 2 * w), ∃ B ∈ Y.forms (((k + 1) * w) • std n 1) ⊓ Above T (-r) (k * b - 2 * w),
      ∀ y, (A y).rank = (e y).rank * (F y).rank ^ k ∧ (A y - B y).rank ≤ k * ((e y).rank * ((F - H) y).rank) := by
    induction k with
    | zero => exact ⟨e, by simpa using ⟨me, u.above me w0.le⟩, e, by simpa using ⟨me, u.neg.above me w0.le⟩, by simp⟩
    | succ k ih =>
      obtain ⟨A, a, B, b, h⟩ := ih
      obtain ⟨π, q⟩ := exists_copy ⟨_, a.1⟩ (b := ![F, F - H]) (Fin.forall_fin_two.2 ⟨⟨_, mf.1⟩, _, sub_mem mf.1 mg.1⟩)
      refine ⟨A * π • F, ⟨Y.mul_mem' a.1 (Y.perm_mem π mf.1) (by push_cast; module), above_mono (above_mul a.2 (above_perm mf.2 π)) (by push_cast; linarith)⟩,
        B * π • H, ⟨Y.mul_mem' b.1 (Y.perm_mem π mg.1) (by push_cast; module), above_mono (above_mul b.2 (above_perm mg.2 π)) (by push_cast; linarith)⟩,
        fun y => ⟨(q 0 y).trans (by simp [(h y).1, pow_succ, mul_assoc]), ?_⟩⟩
      have x := (e y).rank_nonneg; have z := ((F - H) y).rank_nonneg
      grw [show (A * π • F) y - (B * π • H) y = A y * π • (F - H) y + (A y - B y) * π • H y by simp [smul_sub, mul_sub, sub_mul], Bop.rank_add_le,
        show (A y * π • (F - H) y).rank = _ * ((F - H) y).rank from q 1 y, Bop.rank_mul_le_left, (h y).2, (h y).1, pow_le_one₀ (F y).rank_nonneg (F y).rank_le_one]
      push_cast; linarith
  obtain ⟨A, a, B, b, h⟩ := this k
  have ample := (Filling.Divisor.ample_std (n := n)).smul w0
  obtain ⟨x, mx, -, z, big⟩ := Y.gauss.exists_common_kernel (c := fun _ : Unit => A - B) Set.countable_empty
    (fun _ => ⟨sub_mem a.1 b.1, fun _ => by rw [Set.compl_empty]; exact on_univ _⟩) ample
  have zero := u.eq_zero (w := (k + 2) * w) (Y.mul_mem' a.1 mx (by module)) (above_mul a.2 (u.above mx w0.le))
    ((above_mul b.2 (u.neg.above mx w0.le)).imp fun C h s p => by
      filter_upwards [h s p, (T.vertex _ _).ae_le (z ())] with y h z
      rwa [show (A * x) y = (B * x) y by simpa [sub_mul, sub_eq_zero] using z]) (by linarith)
  have ker (y) : rk (inter fun _ : Unit => (Bop.val ((A - B) y)).ker) = 1 - (A y - B y).rank := by
    simpa [Bop.rank, eq_sub_iff_add_eq, inter] using (Bop.val (A y - B y)).rk_ker_add_range
  rw [show ((k + 1) * w) • std n 1 + w • std n 1 = (k + 2 : ℝ) • w • std n 1 by module, Filling.Divisor.volume_smul (by positivity),
    mul_div_cancel_right₀ _ ample.volume_pos.ne'] at big
  simp only [ker, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq, one_mul, sub_sub_cancel] at big
  have small := Y.gauss.mean.mono (f := fun y => (A y - B y).rank) (g := fun y => k * (M * ((e y).rank * ((f - g) y).rank))) fun y => by
    have := (e y).rank_nonneg
    grw [(h y).2, diff, mul_left_comm (M : ℝ)]
  have main := Y.gauss.mean.mono (f := fun y => (e y).rank * (f y).rank) (g := fun y => ((A * x) y).rank + (1 - (x y).rank) + k * ((f y).rank * (1 - (F y).rank))) fun y => by
    have s : (A y).rank + (x y).rank - 1 ≤ ((A * x) y).rank := Bop.le_rank_mul ..
    have p := one_add_mul_sub_le_pow (a := (F y).rank) (by linarith [(F y).rank_nonneg]) k
    have := mul_le_mul_of_nonneg_left p (mul_nonneg (e y).rank_nonneg (f y).rank_nonneg)
    nlinarith [mul_le_of_le_one_left (A y).rank_nonneg (f y).rank_le_one, congr((f y).rank * $((h y).1)),
      mul_le_of_le_one_left (mul_nonneg k.cast_nonneg (mul_nonneg (f y).rank_nonneg (sub_nonneg.2 (F y).rank_le_one))) (e y).rank_le_one]
  simp only [Weight.const_mul, Weight.map_add, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq, one_mul] at small main
  grw [small] at big; grw [l] at main
  simp only [weighted, Frames.List.rank] at *; linarith

end SteinbergForms.Filling.Map
