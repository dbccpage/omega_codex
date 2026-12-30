import Gln.GaussianModel.SteinbergForms.FilledFibre.Schwarz.AffinoidVertices
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.GenericBasePoint
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.GenericPointHeights
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.WeightBounds
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.CutoffIdeal

noncomputable section
namespace SteinbergForms.Filling.Schwarz
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set SteinbergForms.Leaf SteinbergForms.Leaf.Potential
open MvPolynomial (eval aeval)
open scoped NNReal MatrixGroups Topology Matrix
variable [SteinbergRankThree.Datum] {m : ℕ} (v : Leaf.Vertex m) {K : Set (Pt (m + 1))} {𝒜 : Set (Set (Pt (m + 1)))} {μ : ℚ}

omit [SteinbergRankThree.Datum] in
theorem aeval_int {α R : Type} [CommRing R] {_ : Algebra ℤ R} (s : α → R) (F : MvPolynomial α ℤ) : aeval s F = F.eval₂ (Int.castRingHom R) s :=
  congrArg (F.eval₂ · s) (Subsingleton.elim ..)

theorem toC_aeval {α : Type} (s : α → Cl) (F : MvPolynomial α ℤ) : toC (F.eval₂ (Int.castRingHom _) s) = F.eval₂ (Int.castRingHom _) fun j => toC (s j) :=
  (MvPolynomial.eval₂_comp_left (toC (K := Cl)).toRingHom _ s F).trans (congrArg (F.eval₂ · _) (Subsingleton.elim ..))

theorem form_bdd (b : Leaf.Bounded K) (k a) : ∀ᶠ R in atTop, ∀ z ∈ K, ‖z.form k a‖₊ ≤ pw (-R) := by
  obtain ⟨U, s, l⟩ := b.exists_steady
  obtain ⟨C, h⟩ := s.leg_le k a
  filter_upwards [eventually_ge_atTop (lg (C + 1))] with R r z i
  refine le_trans ?_ (le_self_add.trans ((log_le_iff_le_powNeg (by simp)).1 r))
  exact (Grids.nnnorm_form ..).trans_le (Valuation.map_sum_le _ fun j _ => (Valuation.map_mul ..).trans_le (mul_le_of_le_of_le_one (h z (l i) j)
    ((Vertex.wall_single k (b.log_ne i) j).ge.trans (Finset.sup_le_iff.1 (Shtuka.sup_wall (b.log_ne i) k).le j (by simp)))))

theorem exists_axes : ∃ M : Axes m, ∀ k i, (M k).1 i = v.row k i := by
  choose c h using fun k j => Grids.exists_rows v k (Pi.single j 1)
  have e (k) : Matrix.of (c k) * .of (v.row k) = 1 := by
    ext i j : 1; simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm (a := j)] using (h k i (Pi.single j 1)).symm
  exact ⟨fun k => ⟨_, _, mul_eq_one_comm.1 (e k), e k⟩, fun _ _ => rfl⟩

theorem free_generic {a : Colour m → ℂ_[ℓ]} (l : ∀ j, ‖a j‖₊ ≤ 1) {α : Type} [Finite α] {e : α → Colour m} (i : e.Injective) {t : α → Pt (m + 1) → Cl}
    (h : ∀ j, ∀ᶠ z in v.generic, ‖v.coord (e j) z + a (e j) - toC (t j z)‖₊ < 1) : Free v.generic t := by
  have : Free v.generic fun j z => v.coord j z + a j := fun F p => by
    obtain ⟨G, b, g, -⟩ := Grids.exists_gauss v (aeval (fun j => .X j + .C (a j)) F)
    have e (t : Colour m → ℂ_[ℓ]) : eval t (aeval (fun j => .X j + .C (a j)) F) = aeval (fun j => t j + a j) F := by
      clear * -; induction F using MvPolynomial.induction_on <;> simp [*]
    simp only [e] at b g
    obtain ⟨s, u, o⟩ := exists_unit_value p
    refine g.mono fun z k => Eq.trans (b := G) (by simpa only [aeval_int] using k) (((b 1).2 fun t k =>
      (Grids.aeval_near (t := fun j => t j + a j) (g := fun j => t j + a j) (fun j => nn_add_le (k j) (l j)) (by simp) F).1).antisymm (o.trans ?_))
    rw [← nnnorm_toC, aeval_int, toC_aeval]
    simpa [aeval_int] using (b G).1 le_rfl (fun j => toC (s j) - a j) fun j => nn_sub_le (by simpa using u j) (l j)
  refine fun F p => ((free_comp this i).of_near h F p).mono fun z k => ?_
  rw [← nnnorm_toC]; simpa only [aeval_int, toC_aeval] using k

theorem hasSmallGenericComponents_of_good {α : Type} [Fintype α] {N κ 𝒯} {H : MvPolynomial α Cl} {t : α → Pt (m + 1) → Cl} (good : Good (m + 1) N H) (p : 0 < μ)
    (o : κ < pw (2 * (μ * (N + 1)))) (mem : ∀ j, t j ∈ 𝒯) (free : Free v.generic fun j z => t j z / scalar μ)
    (s : Splits K (fun V => V ∈ 𝒜 ∧ Spanned V 𝒯 κ) {z ∈ v.piece 1 μ | κ < ‖eval (t · z) H‖₊}) (b : ∀ z ∈ v.piece 1 μ, ∀ j, ‖t j z‖₊ ≤ 1) : HasSmallGenericComponents v K 𝒜 μ := by
  obtain ⟨T, -, c, h⟩ := s
  have p' : (0 : ℝ) < μ := mod_cast p
  have one : κ < 1 := o.trans (powNeg_lt_one_iff.2 (by positivity))
  refine ⟨_, inter_mem (good.big (c := fun _ => scalar μ) free (negPower_le_one.2 p'.le) (by simp)) (Grids.piece_mem (F := 1) (by simp [Grids.Primitive])),
    fun x ⟨_, i⟩ m => ?_⟩
  have mono {x} (i : x ∈ v.piece 1 0) : x ∈ v.piece 1 μ :=
    ⟨i.1, fun j => Icc_subset_Icc (negPower_anti p'.le) (negPower_anti (by linarith)) (i.2.1 j), (negPower_anti p'.le).trans i.2.2⟩
  obtain ⟨V, k, m⟩ := c m
  obtain ⟨⟨a, s⟩, e⟩ := h V k
  choose g an near using fun j => s.exists_analytic (mem j)
  have k (z) (m : z ∈ V) (i : z ∈ v.piece 1 μ) := (good.near (b z i) one.le fun j => by simpa [b z i j] using near j z m).trans_lt o
  refine ⟨V, a, m, _, μ * (N + 1), by positivity, analytic_mvPolynomial_eval an H, fun z m ⟨big, i⟩ => (Akin.of_lt ((k z m (mono i)).trans_le (negPower_anti ?_))).ge_iff.1 ?_,
    fun z m i => (Akin.of_lt ((k z m i).trans (powNeg_lt_one_iff.2 (by positivity)))).le_iff.1 (good.le (b z i)),
    e.subset fun z ⟨m, i, l⟩ => ⟨i, o.trans_le ((Akin.of_lt (k z m i)).ge_iff.2 (by simpa using l))⟩⟩
  · push_cast; exact le_mul_of_one_le_left (by positivity) one_le_two
  · simp only [mem_ofPred, mul_div_cancel₀ _ (scalar_ne _), ← NNReal.rpow_natCast, negPower_rpow] at big
    exact (negPower_anti (by push_cast; linarith)).trans big

theorem near_drop {a b : ℂ_[ℓ]} {c d : Cl} (h : ‖a - b / toC d‖₊ < 1) (l : ‖a‖₊ ≤ 1) (o : c ≠ 0) : ‖a - toC (c / d * drop (b / toC c))‖₊ < 1 := by
  have := mul_le_mul_right (drop_near (b / toC c)) ‖toC (c / d)‖₊
  have e : toC (c / d) * (b / toC c) = b / toC d := by have := (map_ne_zero (toC (K := Cl))).2 o; simp [field]
  rw [mul_left_comm, ← nnnorm_mul, ← nnnorm_mul, mul_sub, e, ← map_mul] at this
  exact ((Akin.of_lt h).trans (.of_le one_pos (powNeg_lt_one_iff.2 one_pos) (this.trans (by gcongr; simp)))).lt l

variable (b : Leaf.Bounded K) (a : ∀ k, Above K (‖v.form k 0 ·‖₊))
include b a

theorem eventually_hasSmallGenericComponents (fine : 𝒜 ∈ fine K) : ∀ᶠ μ : ℚ in 𝓝[>] 0, ∀ c, HasSmallGenericComponents (v.over c) K 𝒜 μ := by
  obtain ⟨M, rows⟩ := exists_axes v
  have A : Affine M K := fun k => (a k).mono fun z m => by simp [rows, Grids.nnnorm_row (b.log_ne m)]
  have eq (j z) : gap M j 0 z = z.form j.1 (v.row j.1 j.2.succ) / z.form j.1 (v.row j.1 0) := by simp [gap, rows]
  obtain ⟨Z, hZ, b', A'⟩ := A.around b
  obtain ⟨T, f, cover, -, small⟩ := exists_cover b ((fine_plain b A).and (fine_forall fine))
  have := splits (L := radii) (fun _ _ g _ p => (eventually_sparse b' A' g p 0).mono fun d h => h 0) b hZ small
  obtain ⟨d, ⟨N, κ, o, tiny⟩, pos⟩ := ((eventually_bind.1 this).and (radii_first (eventually_le_nhds one_pos))).exists
  obtain ⟨q, span, one⟩ := ((f.eventually_all.2 fun V m => (cover V m).2.1.spanned (N := 0) (C := 0) (d := d) b').and self_mem_nhdsWithin).exists
  obtain ⟨N', κ', o', large⟩ := pieces_splits (𝒯 := multiples (system 0 0 M Z d)) b card_coords
    (small.mono fun V ⟨W, m, l⟩ => ⟨q, one, ((span W m).subset l le_rfl).multiples⟩) small
  have split {S} (κ) (h : Splits K (∃ W ∈ T, · ⊆ W) S) : Splits K (fun V => V ∈ 𝒜 ∧ Spanned V (multiples (system 0 0 M Z d)) (max κ q)) S :=
    h.imp fun _ h => ⟨h.1, h.2.1, fun V m => (h.2.2 V m).imp_left fun ⟨W, m, l⟩ => ⟨(cover W m).2.2 V l, ((span W m).subset l le_sup_right).multiples⟩⟩
  have t (N : ℕ) : Tendsto (fun μ : ℚ => pw (2 * (μ * (N + 1)))) (𝓝[>] 0) (𝓝 1) :=
    (((Grids.tendsto_negPower_mul (2 * (N + 1))).comp (Rat.continuous_coe_real.tendsto' 0 0 (by simp))).mono_left nhdsWithin_le_nhds).congr fun _ => congrArg pw (by ring)
  filter_upwards [(t N).eventually_const_lt (max_lt o one), (t N').eventually_const_lt (max_lt o' one), self_mem_nhdsWithin] with μ l l' (p : 0 < μ) c
  have p' : (0 : ℝ) < μ := mod_cast p
  have circle : ∀ᶠ z in (v.over c).generic, ‖z.base - c.centre‖₊ = pw c.depth := by simpa [Rim.size] using (Grids.same_base (v.over c) c.centre).2.2
  by_cases! h : ∀ x ∈ K, ‖x.base - c.centre‖₊ ≠ pw c.depth; · exact ⟨_, circle, fun x e m => (h x m e).elim⟩
  obtain ⟨x, mx, hx⟩ := h
  replace mx := subset_of_around hZ mx
  have zero (j : Fin 2 × Fin m) : (0 : Fin 2 × Fin m → Curve) j ∈ sums 0 0 := ⟨0, by simp, by simp⟩
  let u (j : Colour m) : Cl := j.elim (scalar d.2 / scalar c.depth) fun _ => scalar d.1 / 1
  let t (j z) := scalar μ * u j * coords M d x.base 0 j z
  let s (j : Colour m) : ℂ_[ℓ] := j.elim (untilt (c.centre - x.base).coord / toC (scalar c.depth)) 0
  have base {z} (i : z ∈ (v.over c).piece 1 μ) : ‖z.base - x.base‖₊ ≤ pw (-μ + c.depth) := by
    rw [← sub_sub_sub_cancel_right _ _ c.centre]
    exact nn_sub_le ((Grids.centre_eq (v.over c) z).trans_le (by grw [(i.2.1 _).2, pw_add]; rfl)) (hx.trans_le (negPower_anti (by linarith)))
  have le (z) (i : z ∈ (v.over c).piece 1 μ) : ∀ j, ‖t j z‖₊ ≤ 1
    | none => by simp only [t, nnnorm_mul]; grw [nn_coords, base i]; simp [u, pw_add, negPower_neg, field]
    | some j => by
      have : ‖v.form j.1 j.2.succ z / v.form j.1 0 z‖₊ ≤ _ := (i.2.1 (some j)).2
      simp only [t, nnnorm_mul, coords, nn_drop, eq, nnnorm_div, Pi.zero_apply, Grids.nnnorm_row i.1] at this ⊢
      grw [this]; simp [u, negPower_neg, field]
  have ls : ∀ j, ‖s j‖₊ ≤ 1 | none => by simp [s, ← nnnorm_neg (c.centre - _), hx] | some _ => by simp [s]
  have near (j) : ∀ᶠ z in (v.over c).generic, ‖(v.over c).coord j z + s j - toC (t j z / scalar μ)‖₊ < 1 := by
    have bd : ∀ᶠ z in (v.over c).generic, ‖(v.over c).coord j z + s j‖₊ ≤ 1 :=
      mem_of_superset (Grids.piece_mem (F := 1) (by simp [Grids.Primitive])) fun z i => nn_add_le (by simpa using (i.2.1 j).2) (ls j)
    simp only [t, mul_assoc, mul_div_cancel_left₀ _ (scalar_ne _)]
    obtain _ | j := j
    · obtain ⟨q, o, h⟩ := (Grids.same_base (v.over c) x.base).1.symm
      filter_upwards [Grids.generic_le h, bd] with z h bd
      have e : (v.over c).coord none z + s none = (toC (scalar c.depth) * (v.over c).coord none z + untilt (c.centre - x.base).coord) / toC (scalar c.depth) := by
        simp [s, add_div]
      have k : ‖(v.over c).coord none z + s none - untilt (z.base - x.base).coord / toC (scalar c.depth)‖₊ < 1 := by
        rw [e, nnnorm_div] at bd; rw [e, ← sub_div, nnnorm_div]
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right h zero_le) (by rw [mul_div_assoc]; exact mul_lt_one_of_lt_of_le o bd)
      refine near_drop (((Akin.of_lt k).trans (.of_le one_pos (max_lt (powNeg_lt_one_iff.2 one_pos)
        (NNReal.rpow_lt_one (x := ‖z.base - x.base‖₊) (z := (2 * ℓ : ℝ)⁻¹) (Roots.norm_lt_one _) (by simp [Curve.prime.pos]))) ?_)).lt bd) bd (scalar_ne _)
      grw [← sub_div, nnnorm_div, Roots.coord_sub_tilt, mul_div_assoc]; gcongr; simp
    obtain ⟨q, o, h, k⟩ := ((Grids.same_row (v.over c) j.1 j.2.succ).symm.eventually.and (Grids.same_row (v.over c) j.1 0).symm.eventually).exists_lt
    filter_upwards [Grids.generic_le h, Grids.generic_le k, Grids.generic_le (Grids.margin_form (v.over c) j.1), bd] with z h k n bd
    refine near_drop ?_ bd (scalar_ne _)
    simp only [s, Option.elim, Pi.zero_apply, add_zero, map_one, div_one, eq] at bd ⊢
    exact (nn_div_sub_le n o (h.trans (mul_le_mul_right ((div_le_one (by simpa)).1 ((nnnorm_div ..).ge.trans bd)) _)) k (mul_le_of_le_one_right' bd)).trans_lt o
  have lu (j) : ‖scalar μ * u (some j)‖₊ ≤ 1 := by simpa [u] using mul_le_one' (negPower_le_one.2 p'.le) pos
  have mem (j) (l : ‖scalar μ * u j‖₊ ≤ 1) : t j ∈ multiples (system 0 0 M Z d) := ⟨_, l, _, ⟨x, mx, 0, zero, j, rfl⟩, rfl⟩
  obtain k | k := le_total (d.2 : ℝ) (-μ + c.depth)
  · obtain ⟨H, good, h⟩ := tiny _ ⟨x, mx, 0, zero, (·.elim 1 fun j => scalar μ * u (some j)), rfl, Option.rec (by simp) lu, rfl⟩
    exact hasSmallGenericComponents_of_good _ (t := (t <| some ·)) good p l (fun j => mem _ (lu j)) (free_generic _ ls (Option.some_injective _) fun _ => near _)
      (split _ (h _ fun z i => ⟨Option.rec (by simpa using (base i.1).trans (negPower_anti k)) fun j => le z i.1 (some j), le_sup_left.trans_lt i.2⟩)) fun z i _ => le z i _
  · replace mem (j) := mem j (j.rec (by simpa [u, ← pw_add, ← mul_div_assoc, div_le_one] using by linarith) lu)
    obtain ⟨H, good, h⟩ := large t mem
    exact hasSmallGenericComponents_of_good _ good p l' mem (free_generic _ ls Function.injective_id near) (split _ (h _ fun z i => ⟨le z i.1, le_sup_left.trans_lt i.2⟩)) le

theorem around_form (k) : ∀ᶠ R in atTop, ∀ᶠ z in around K, ‖v.form k 0 z‖₊ ∈ Icc (pw R) (pw (-R)) := by
  obtain ⟨U, u, h⟩ := around_bounded b
  have s : Slow K (‖v.form k 0 ·‖₊) := (slow_form b k (v.row k 0)).congr (mem_of_superset u fun z m => Grids.nnnorm_row (h.1.log_ne m) ..)
  obtain ⟨c, p, l⟩ := a k
  filter_upwards [form_bdd h.1 k (v.row k 0), eventually_ge_atTop (-lg (c / 2))] with R r o
  filter_upwards [s.gt l (half_lt_self p), u] with z x m
  exact ⟨(negPower_anti o).trans ((powNeg_neg_log (half_pos p).ne').trans_le x.le), (Grids.nnnorm_row (h.1.log_ne m) ..).ge.trans (r z m)⟩

theorem fine_readable : ∀ᶠ V in fine K, Readable v V := by
  choose R h using fun k => (around_form v b a k).exists
  filter_upwards [fine_bounded b, fine_ratio b, eventually_all.2 fun k => fine_subset (h k)] with V b r p
  refine ⟨b, fun k a => ((r k a _ ⟨_, mul_pos (negPower_pos (R k)) (negPower_pos (v.height k 0)), fun z m => ?_⟩).mul (.const (toC (scalar (v.height k 0))))).near
    (powNeg_lt_one_iff.2 one_pos) fun z m => by
      rw [Pi.mul_apply, div_mul]
      exact nn_div_sub_le (nnnorm_pos.1 ((negPower_pos _).trans_le (p k m).1)) (powNeg_lt_one_iff.2 one_pos) (by simp) (v.form_near k 0) le_rfl⟩
  refine le_of_le_of_eq ?_ (z.wall_eq (b.log_ne m) ..)
  rw [← le_div_iff₀ (negPower_pos _)]; exact (p k m).1.trans_eq (v.nnnorm_form (b.log_ne m) ..)

end SteinbergForms.Filling.Schwarz
