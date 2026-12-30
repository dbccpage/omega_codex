import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.MatrixInvariance
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GeneratingScalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.Main

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound CategoryTheory
open Free (act act_act act_lim)

local notation "I" => ℕ × ℕ × ℕ

open Polynomial in
theorem eq_second_diff {G : Type} [AddCommGroup G] (f : G → ℝ) (a g : G) {k : ℕ} (z : (fwdDiff g)^[k] f = 0) {r} (t : Tendsto (fun n : ℕ => f (a + n • g) / n ^ 2) atTop (𝓝 r)) :
    2 * r = f (a + 2 • g) - 2 * f (a + 1 • g) + f (a + 0 • g) := by
  obtain ⟨p, e⟩ : ∃ p : ℝ[X], ∀ n : ℕ, f (a + n • g) = p.eval ↑n + r * n ^ 2 := by
    refine ⟨∑ j ∈ .range k, C ((fwdDiff g)^[j] f a / j.factorial) * descPochhammer ℝ j - C r * X ^ 2, fun n => ?_⟩
    have vanish {j} (l : k ≤ j) : (fwdDiff g)^[j] f = 0 := by
      obtain ⟨j, rfl⟩ := exists_add_of_le l
      rw [add_comm, Function.iterate_add_apply, z]; exact Function.iterate_fixed (fwdDiff_const ..) _
    rw [shift_eq_sum_fwdDiff_iter g f, Finset.sum_subset (Finset.range_mono (le_max_left _ k)) fun j _ l => by rw [Nat.choose_eq_zero_of_lt (by simpa using l), zero_smul],
      ← Finset.sum_subset (Finset.range_mono (le_max_right _ k)) fun j _ l => by simp [vanish (j := j) (by simpa using l)]]
    simp [eval_finsetSum, Nat.cast_choose_eq_descPochhammer_div, div_mul_comm]
  have null : Tendsto (fun n : ℕ => p.eval ↑n / n ^ 2) atTop (𝓝 0) := (sub_self r ▸ t.sub_const r).congr' ((eventually_gt_atTop 0).mono fun n _ => by rw [e]; field_simp; ring)
  have low : p.natDegree ≤ 1 := not_lt.1 fun l => by
    have k := ((p.isEquivalent_atTop_lead.comp_tendsto tendsto_natCast_atTop_atTop).div .refl).tendsto_nhds null
    obtain ⟨n, k, one⟩ := ((k.abs.eventually_lt_const (u := |p.leadingCoeff|) (by simpa using ne_zero_of_natDegree_gt l)).and (eventually_ge_atTop 1)).exists
    simp only [Pi.div_apply, Function.comp, mul_div_assoc, abs_mul, abs_div, abs_pow, Nat.abs_cast] at k
    exact k.not_ge (le_mul_of_one_le_right (abs_nonneg _) ((one_le_div (by positivity)).2 (pow_le_pow_right₀ (mod_cast one) l)))
  obtain ⟨u, v, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one low
  rw [e, e, e]; simp; ring

variable {F P : Type} [OpField F] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {a b e : Deg H} {M : Y.Mod H}
  {S : Exchange Y.C F} (T : NearSectionPair H S) {v : ℝ × ℝ} {ε : ℝ}

local notation "𝐡" => Tests.Space.polar H

namespace NearSectionPair

def HasPencil (v : ℝ × ℝ) : Prop := ∃ x δ z, Products.Lat.Divides Y ![1, x] (T.deg v) (δ : Deg H) ∧ S.IsPoly v z ∧ ∃ σ, Free.IsNarrow Y σ ∧ up T.ι z = Y.steady x * mk₃ σ

def HasPencils : Prop := ∀ ⦃t : ℚ⦄, 0 < t → T.HasPencil (t, 0) ∧ T.HasPencil (0, t)

variable {T}

theorem HasPencil.onto (h : T.HasPencil v) (p : 0 ≤ v) (L : Flat fun _ => M) (reg : IsRegular M) (c : IsConvex (a - T.deg v).1) (e : a + T.deg v = b) :
    ∃ z : Fin 2 → Up F, (∀ j, S.IsPoly v (z j) ∧ up T.ι (z j) ∈ Y.wideSec (T.deg v)) ∧ ⨆ j, (act L a b (up T.ι (z j))).range = ⊤ := by
  obtain ⟨x, δ, z, div, poly, σ, narrow, eq⟩ := h
  have k := eq_sub_of_add_eq' e
  have wide (j) := steady_mem (div.mem j)
  obtain ⟨_, same, small, -⟩ := narrow.exists a
  rw [← same] at small
  refine ⟨![1, z], Fin.forall_fin_two.2 ⟨⟨Pads.IsPoly.one.mono p, by simpa using wide 0⟩, poly, eq ▸ k ▸ Y.wide.mul_mem_sub small (k ▸ wide 1)⟩, top_unique fun y _ => ?_⟩
  obtain ⟨y, rfl⟩ := L.lim_surjective y
  have : ∀ q, ∃ u w, mul M a b 1 u + mul M a b x w = y q := fun q => by
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (((div.spans reg (by rwa [one_smul]) (T.isConvex p) e).ge.trans
      (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩))) (Submodule.mem_top (x := y q)))
    exact ⟨u, w, by rw [k] at e; exact e⟩
  choose u w sum using this
  have val (j) := act_lim L (a := a) (b := b) (fun _ => k ▸ div.mem j) (k ▸ wide j)
  refine Set.mem_of_eq_of_mem ((congrArg _ (funext sum).symm).trans ((L.lim b).map_add ..)) (Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 ⟨_, .trans (congrArg (act L a b · _) ((map_one (up T.ι)).trans Y.seq.map_one.symm)) (val 0 u)⟩) ?_)
  obtain ⟨t, ht⟩ := (narrow.bijective L a).2 (L.lim a w)
  exact Submodule.mem_iSup_of_mem 1 ⟨t, .trans (by rw [← ht]; exact (congrArg (act L a b · t) eq).trans (act_act L small (k ▸ wide 1) t).symm) (val 1 w)⟩

variable [NeZero d] {E : Y.Sheaf H} (tidy : E.IsTidy (𝟙 E.M)) (big : X.IsBig H) (L : Flat fun _ => E.M)
include tidy

theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.eventually_close (c : IsConvex e.1) (p : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a b, a = e ∨ b = e → b = a + θ • 𝐡 → |dim E.M a - dim E.M b| ≤ ε ∧ Kernels E.M a (θ • 𝐡) ε := by
  filter_upwards [(Near.nonempty_shown tidy).some.eventually_lower e p, (tidy.steady c).kernels e ε p, Metric.tendsto_nhds.1 (tidy.steady c).dim ε p] with θ down k up
  rintro a b (rfl | rfl) eq
  exacts [eq ▸ ⟨(abs_sub_comm ..).trans_le up.le, k⟩, eq_sub_of_add_eq eq.symm ▸ down]

theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.eventually_onto (c : IsConvex e.1) (p : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a b s, a = e ∨ b = e → b = a + θ • 𝐡 →
    (∀ q, s q ∈ Y.all.sec ↑(b - a)) → IsUnit (Y.seq s) → Rk ⊤ (act L a b (Y.seq s)).range ≤ .ofReal ε := by
  filter_upwards [eventually_close tidy c (half_pos p), self_mem_nhdsWithin] with θ h z a b s side eq m u
  obtain ⟨near, k⟩ := h a b side eq
  have v : IsConvex (θ • 𝐡).1 := Divisors.smul_mem (le_of_lt z) H.2
  have same := sub_eq_of_eq_add' eq
  have := E.plain.space a
  have l := Free.le_Rk_of_lim L (ρ := dim E.M a - ε / 2) (W := (act L a b (Y.seq s)).range) (fun q => Submodule.fg_range (mul E.M a b (s q)).hom)
    (fun y h => by choose x e using h; exact ⟨_, (act_lim L m (Free.seq_mem m (same ▸ v)) x).trans (congrArg _ (funext e))⟩) fun x l =>
      ((((tendsto_mk₃ (Y.fn <| s ·)).const_mul (dim E.M a)).sub_const (ε / 2)).eventually_const_le (by rwa [← seq_apply, isUnit_iff_rank.1 u, _root_.mul_one])).mono fun q l =>
        l.trans (sub_le_iff_le_add.2 (eq ▸ k.le (E.plain.isOver a) v (same ▸ m q)))
  have e := congrArg ENNReal.toReal (Rk.add_of_le (le_top (a := (act L a b (Y.seq s)).range)) bot_le)
  have fin {U V : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj b)} : Rk U V ≠ ⊤ := ne_top_of_le_ne_top (Rk_ne_top Module.Finite.fg_top V) (Rk.mono_left le_top)
  rw [ENNReal.toReal_add fin fin] at e
  replace e := e.trans (tendsto_nhds_unique (L.tendsto_dim _) tendsto_const_nhds)
  rw [ENNReal.le_ofReal_iff_toReal_le fin p.le]; linarith [(abs_le.1 near).1]

variable (h : T.HasPencils)
include big h

theorem HasPencils.generates (p : 0 < v.1) (q : 0 < v.2) (k : IsConvex (a - T.deg v).1) : T.Generates L a := by
  have conv {w} (l : 0 ≤ v + w) : IsConvex (a + T.deg w).1 := by rw [← sub_add_add_cancel a _ (T.deg v), ← map_add, add_comm w]; exact k.add (T.isConvex l)
  have c : IsConvex a.1 := by simpa using conv (w := 0) (by rw [add_zero]; exact ⟨p.le, q.le⟩)
  obtain ⟨δ, z, l⟩ := exists_pos_rat_lt (lt_min p q)
  rw [lt_min_iff] at l
  refine ⟨big, tidy.steady c, fun ε p => ?_, δ, z, fun s t pos lt le => ?_⟩
  · filter_upwards [(E.tendsto_thin c (T.isConvex zero_le_one)).eventually_le_const p, self_mem_nhdsWithin] with t l z
    rw [← map_smul, show t • (1 : ℝ × ℝ) = (t, t) by ext <;> simp] at l
    exact (Near.kernels_thin (Near.nonempty_shown tidy).some.finite (T.isConvex (v := (t, t)) ⟨le_of_lt z, le_of_lt z⟩)).imp (·.mono l) fun k => by linarith
  obtain ⟨x, y⟩ := h (sub_pos.2 lt)
  rify at pos lt le; rw [Rat.cast_sub] at x y
  obtain ⟨x, px, ex⟩ := x.onto (a := a + T.deg (s, s)) (b := a + T.deg (t, s)) ⟨sub_nonneg.2 lt.le, le_rfl⟩ L E.regular
    (by rw [add_sub_assoc, ← map_sub]; exact conv (by constructor <;> dsimp <;> linarith)) (by rw [add_assoc, ← map_add]; simp)
  obtain ⟨y, py, ey⟩ := y.onto (a := a + T.deg (t, s)) (b := a + T.deg (t, t)) ⟨le_rfl, sub_nonneg.2 lt.le⟩ L E.regular
    (by rw [add_sub_assoc, ← map_sub]; exact conv (by constructor <;> dsimp <;> linarith)) (by rw [add_assoc, ← map_add]; simp)
  have sum : (((0 : ℝ), (t - s : ℝ)) + ((t - s : ℝ), (0 : ℝ))) = ((t - s : ℝ), (t - s : ℝ)) := by simp
  refine ⟨fun j => y j.1 * x j.2, fun j => sum ▸ ⟨(py _).1.mul (px _).1, by rw [map_mul, map_add]; exact Y.wide.mul (py _).2 (px _).2⟩, ?_⟩
  rw [← ey, iSup_prod]
  refine iSup_congr fun i => ?_
  rw [← Submodule.map_top, ← ex, Submodule.map_iSup]
  refine iSup_congr fun j => ?_
  rw [← LinearMap.range_comp, map_mul]
  exact congrArg _ (LinearMap.ext fun _ => (act_act L (wideSec_mono (T.step (by simp)) (px j).2) (wideSec_mono (T.step (by simp)) (py i).2) _).symm)

omit tidy big h
variable [Serves Y.C F] {L}

variable (T E) in
def rank (a : Deg H) : ℝ := (dim E.M (a + 2 • T.deg 1) - 2 * dim E.M (a + 1 • T.deg 1) + dim E.M (a + 0 • T.deg 1)) / 2

theorem Generates.rk_eq (g : T.Generates L a) (c : IsConvex a.1) {𝒪 k} (A : T.Frame L 𝒪 a k) : Mx.rk A.P = T.rank E a := by
  have e (n : ℕ) : n • T.deg 1 = T.deg (n, n) := by rw [← map_nsmul]; exact congrArg _ (by ext <;> simp)
  have val (n : ℕ) : E.hilbert (a + n • T.deg 1) = dim E.M (a + n • T.deg 1) := E.hilbert_eq (e n ▸ c.add (T.isConvex ⟨n.cast_nonneg, n.cast_nonneg⟩))
  obtain ⟨k, z⟩ := GradedComplexes.unipotent_ann.1 E.hilbert.2 (T.deg 1)
  have := eq_second_diff E.hilbert a _ z ((g.tendsto_dim A).congr fun n => by rw [val, e])
  rw [val, val, val] at this; rw [rank, ← this]; ring

theorem Generates.nonempty_ceil (g : T.Generates L a) (c : IsConvex a.1) (𝒪) : Nonempty (T.Frame L 𝒪 a ⌈T.rank E a⌉₊) := by
  obtain ⟨k, l⟩ := exists_nat_ge (dim E.M (a + T.deg 1))
  obtain ⟨A⟩ := g.nonempty_frame (k := k) 𝒪 fun r lt => ⟨1, by simpa [area] using l.trans lt.le⟩
  refine g.nonempty_frame 𝒪 fun r lt => ?_
  obtain ⟨n, l, p⟩ := (((g.tendsto_dim A).eventually_le_const (((g.rk_eq c A).trans_le (Nat.le_ceil _)).trans_lt lt)).and (eventually_gt_atTop 0)).exists
  exact ⟨(n, n), by rw [area_diag n.cast_nonneg]; exact ⟨by positivity, (div_le_iff₀ (by positivity)).1 l⟩⟩

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
