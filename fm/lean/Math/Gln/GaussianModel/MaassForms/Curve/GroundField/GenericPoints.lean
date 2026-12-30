import Gln.GaussianModel.MaassForms.Curve.Frames

noncomputable section

namespace Maass.GenericPoints

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι : Type} [Finite ι] {C : Curve Ω G P}

def Spaced (β : Profile G) (x : ℕ → P) : Prop := Pairwise fun m n => Disjoint (β.about (x m)) (β.about (x n))

theorem rk_le_of_marks {U : Frame Ω G P} {β : Profile G} {x : ℕ → P} {n : ℕ} {S : Ω.Sub ι} {X : ℕ → Ω.Sub ι} (s : Spaced β x)
    (w : U.width = n * β.mass) (o : ∀ j, On U.sitesᶜ (X j)) (h : ∀ j, S ≤ U.mark (β.about (x j)) (X j)) :
    rk S ≤ U.unit * (β.mass * ∑ j ∈ .range n, rk (X j)) := by
  have := (U.interpolate (s := .range n) (E := fun j => β.about (x j)) (X := X) (S := S) (fun _ _ _ _ h => s h) (by simp [w])
    (fun j _ => o j) ((h 0).trans (sup_le (fun _ m => mem_pow.2 fun i => U.K_le _ (mem_pow.1 m i)) inf_le_right)) (1 : Mat ι ι)).1
  simpa [Frame.jets, excess_eq_zero₂.2 (h _), div_le_iff₀' U.unit_pos, Finset.mul_sum] using this

variable [Complete Ω]

theorem exists_bound {T : Frame Ω G P} (m : T ∈ C.frames) (ψ : Profile G) : ∃ h, ∀ U ∈ C.frames, Disjoint T.sites U.sites → 0 ≤ U.width →
    U.unit * (U.width * (T.unit * max (T.width - ψ.mass) 0) - h) ≤ rk (T.D U ψ) := by
  obtain l | l := le_total T.width ψ.mass
  · exact ⟨0, fun U _ _ _ => by simp [l]⟩
  refine ⟨T.unit * (ψ.mass * T.width + C.bound * ∫ g, ψ g ^ 2), fun U u d w => ?_⟩
  have t := ψ.mass_nonneg.trans l
  have a := C.excess_diagonal_le₂ m u d ψ (E := 0) (E' := 0) (by simpa) (by simpa)
  have b := rk_le_rk_add_excess (T.K 0 ⊓ U.K 0) (T.D U ψ)
  simp only [(On.indep (T.on_K 0) (U.on_K 0) d).rk_inf, Frame.rk_K, Divisor.mass_zero, sub_zero, max_eq_left t, max_eq_left w] at a b
  rw [max_eq_left (sub_nonneg.2 l)]; linarith

variable {T : ι → Frame Ω G P}

theorem exists_cells (m : ∀ i, T i ∈ C.frames) (ψ : ι → Profile G) {ε : ℝ} (e : 0 < ε) : ∃ (β : Profile G) (n : ℕ), 0 < n ∧
    ∀ x y : ℕ → P, Spaced β x → Spaced β y → ∀ X, ∑ j ∈ .range n, exc (pi fun i => (T i).K ((ψ i).about (x j))) X ≤
      ∑ j ∈ .range n, exc (pi fun i => (T i).K ((ψ i).about (y j))) X + n * ε := by
  have := Fintype.ofFinite ι
  let A (ψ : ι → Profile G) (x : P) := pi fun i => (T i).K ((ψ i).about x)
  let a (ψ : ι → Profile G) := ∑ i, (T i).unit * max ((T i).width - (ψ i).mass) 0
  have rkA (ψ x) : rk (A ψ x) = a ψ := by simp [A, a, Frame.rk_K]
  have : Tendsto (fun δ => a fun i => (ψ i).lower δ) (𝓝[>] 0) (𝓝 (a ψ)) := tendsto_finsetSum _ fun i _ =>
    ((((ψ i).tendsto_mass_lower.const_sub _).max tendsto_const_nhds).const_mul _).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, near, d⟩ := ((this.eventually_le_const (u := a ψ + ε / 4) (by linarith)).and self_mem_nhdsWithin).exists
  obtain ⟨β, b, box⟩ := (thin_mass_pos.and (eventually_all.2 fun i => Divisor.thin_isBox (P := P) (ψ i) d)).exists
  choose h many using fun i => exists_bound (m i) (ψ i)
  obtain ⟨n, p, large⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (mul_pos b (half_pos e))).eventually_ge_atTop (∑ i, h i))).exists
  refine ⟨β, n, p, fun x y sx sy X => ?_⟩
  obtain ⟨R, c, o⟩ := exists_on X
  obtain ⟨U, u, w, dis⟩ := C.exists_frame (n * β.mass) (c.union (Set.countable_iUnion fun i => (T i).countable))
  rw [Set.disjoint_union_right, Set.disjoint_iUnion_right] at dis
  have w0 : 0 ≤ U.width := by rw [w]; positivity
  replace o := On.compl o dis.1
  have oA (ψ x) : On U.sitesᶜ (A ψ x) := Class.pi _ fun i => On.compl ((T i).on_K _) (dis.2 i)
  set φ := fun i => (ψ i).lower δ
  let S := pi fun i => (T i).D U (ψ i)
  have follows (x) : S ≤ U.mark (β.about x) (A φ x) := fun z s => by
    choose p hp q hq e using fun i => mem_sup.1 ((T i).D_le_box U (box i x) (mem_pi.1 s i))
    exact mem_sup.2 ⟨fun i => q i.1 (), mem_pow.2 fun i => (hq i.1).2, fun i => p i.1 (),
      ⟨mem_pi.2 fun i => (hp i).1, mem_pow.2 fun i => (hp i.1).2⟩, funext fun i => (add_comm ..).trans (congrFun (e i.1) ())⟩
  have rkS : U.unit * (U.width * a ψ - ∑ i, h i) ≤ rk S := by
    simp only [S, a, rk_pi, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => many i U u (dis.2 i).symm w0
  have close (x) : exc (A φ x) (A ψ x) ≤ ε / 4 := by
    rw [excess_of_ge₂, rkA, rkA]
    · linarith
    · exact fun z s => mem_pi.2 fun i => (T i).K_anti (Divisor.about_mono (Divisor.le_def.2 (by simp [φ])) x) (mem_pi.1 s i)
  let Y := X ⊓ (U.K 0).pow _
  have rankAtPoint : rk Y = rk X * (U.unit * U.width) := by rw [rk_inf_pow (On.indep_compl (U.on_K 0) o).symm]; simp [U.rk_K, w0]
  have inf := rk_le_of_marks (S := S ⊓ Y) (X := fun j => A φ (x j) ⊓ X) sx w (fun j => Class.inf _ (oA ..) o) fun j => by
    rw [U.mark_inf (oA ..) o]; exact inf_le_inf (follows _) le_sup_right
  have sup := rk_le_of_marks (S := S ⊔ Y) (X := fun j => A φ (y j) ⊔ X) sy w (fun j => Class.sup _ (oA ..) o) fun j => by
    rw [U.mark_sup (oA ..) o]; exact sup_le_sup (follows _) le_sup_right
  have each (j) (_ : j ∈ Finset.range n) :
      rk (A φ (x j) ⊓ X) + rk (A φ (y j) ⊔ X) + exc (A ψ (x j)) X ≤ exc (A ψ (y j)) X + (a ψ + rk X + ε / 2) := by
    have : exc (A φ (y j)) X = _ - _ := rfl
    linarith [rk_le_rk_add_excess (A φ (x j) ⊓ X) (A ψ (x j) ⊓ X), excess_inf_right_le (A φ (x j)) (A ψ (x j)) X, close (x j), close (y j),
      excess_eq_rank_sub_rank_inf₂ (A ψ (x j)) X, rkA ψ (x j), excess_triangle₄ (A φ (y j)) (A ψ (y j)) X]
  have sum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum each) (mul_pos U.unit_pos b).le
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  refine le_of_mul_le_mul_left ?_ (mul_pos U.unit_pos b)
  rw [w] at rkS rankAtPoint
  linarith [rk_sup_add_inf S Y, mul_le_mul_of_nonneg_left large U.unit_pos.le]

theorem exists_finite_points_bound_far (m : ∀ i, T i ∈ C.frames) (ψ : ι → Profile G) {ε : ℝ} (e : 0 < ε) {p : P → Prop} (f : ∃ᶠ y in far G P, p y) :
    ∃ (n : ℕ) (y : Fin n → P), (∀ j, p (y j)) ∧ ∀ X r, (∀ j, exc (pi fun i => (T i).K ((ψ i).about (y j))) X ≤ r) →
      ∀ᶠ x in far G P, exc (pi fun i => (T i).K ((ψ i).about x)) X ≤ r + ε := by
  obtain ⟨β, n, pos, h⟩ := exists_cells m ψ e
  obtain ⟨y, py, sy⟩ := Divisor.exists_disjoint_cells β f
  refine ⟨n, fun j => y j, fun j => py j, fun X r l => by_contra fun no => ?_⟩
  obtain ⟨x, px, sx⟩ := Divisor.exists_disjoint_cells β (not_eventually.1 no)
  have a := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 pos.ne') fun j _ => not_le.1 (px j)
  have b := Finset.sum_le_sum (f := fun j => exc (pi fun i => (T i).K ((ψ i).about (y j))) X) fun j m => l ⟨j, Finset.mem_range.1 m⟩
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a b
  linarith [h x y sx sy X]

theorem exists_tendsto (m : ∀ i, T i ∈ C.frames) (ψ : ι → Profile G) (X) :
    ∃ r, Tendsto (fun y => exc (pi fun i => (T i).K ((ψ i).about y)) X) (far G P) (𝓝 r) := by
  set f := fun y => exc (pi fun i => (T i).K ((ψ i).about y)) X
  have a : IsBoundedUnder (· ≤ ·) (far G P) f := isBoundedUnder_of ⟨_, fun _ => (excess_le_rk₂ ..).trans (rk_le_card _)⟩
  have b : IsBoundedUnder (· ≥ ·) (far G P) f := isBoundedUnder_of ⟨0, fun _ => exc_nonneg ..⟩
  refine ⟨liminf f (far G P), tendsto_order.2 ⟨fun _ l => eventually_lt_of_lt_liminf l b, fun s l => ?_⟩⟩
  obtain ⟨r, l, l'⟩ := exists_between l
  obtain ⟨n, y, p, h⟩ := exists_finite_points_bound_far m ψ (half_pos (sub_pos.2 l')) (frequently_lt_of_liminf_lt a.isCoboundedUnder_ge l)
  exact (h X r fun j => (p j).le).mono fun x h => h.trans_lt (by linarith)

end Maass.GenericPoints
