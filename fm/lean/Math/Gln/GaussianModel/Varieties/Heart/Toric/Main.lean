import Gln.GaussianModel.Varieties.Heart.Toric.DegreeInterval
import Gln.GaussianModel.Varieties.Heart.Toric.RankComparison
import Gln.GaussianModel.Varieties.Heart.Toric.RegularSequence
import Gln.GaussianModel.Varieties.Heart.Toric.BundleOfDegreeInterval

noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Limits Real RamanujanBound GaussianCohomology Submodule MulOpposite GaussianVarieties.Heart.Graded GaussianFoundations.Laurent Marked
open RamanujanBound.Axes (space)
open FormsAsCovers.Hall.Angles (RankFn)
open scoped TensorProduct
variable {R ι κ μ W : Type} [OpField R] [Algebra Qbar R] [Fintype ι] [Fintype κ] [Fintype μ] [AddCommGroup W] [Module R W] {r : ℕ} {s : Scale r} {θ : ℝ} {a b top : ℤ}
  {e : R →ₐ[Qbar] R} {N : Graded R r} {F : RankFn ((space r).Mod R)} {x : Probe (toric R r).deg R W} {j : N.V →ₛₗ[(even e : R →+* R)] W}

theorem Lifts.line_act {φ ψ : R →ₐ[Qbar] R} {y} (h : Lifts ψ (line R r) y (changeCoefficients φ _)) (comm : ∀ a b, Commute (φ a) (ψ b)) (p w) : y.act (op p) w = w * changeCoefficients ψ _ p := by
  induction p using toric_induction generalizing w with
  | const c => exact LinearMap.congr_fun (h.induced.hom_ext (g := .mulRight R _) fun v => (h.const c v).trans <|
      TensorProduct.inductionOn (motive := fun v => ψ c • changeCoefficients φ _ v = changeCoefficients φ _ v * _) v (by simp [TensorProduct.smul_tmul', (comm _ c).eq]) (by simp +contextual [add_mul])) w
  | add _ _ p q => simp [p, q, mul_add]
  | mul _ i p =>
    rw [op_mul, map_mul, Module.End.mul_apply, p, changeCoefficients_mul, ← mul_assoc]
    exact LinearMap.congr_fun (h.induced.hom_ext (g := .mulRight R _) fun v => (h.axis i v).trans ((changeCoefficients_mul ..).trans (by simp))) _

theorem corank_free (h : Lifts (odd e) N x j) (K : Bundle R r) (t : K.tw 2 = -1) (t' : K.tw 3 = -2) (p : free R r (K.cx.V 2) 0 ⟶ N)
    (onto : N.P.deg (a - 1) ≤ ((free R r _ 0).P.deg (a - 1)).map (Graded.lin p))
    (ker : (Graded.ker p).P.deg (b - 1) = (rows _ ((freeRankOneAxial R r).deg (b - 1 + -1))).map ((K.cx.d 2).vecMulLinear.restrictScalars R))
    {m : Matrix ι κ _} (k : (toric R r).Maps a b m) {c} (u v) :
    K.corank (M := (Reg.line r e).free (b := c) r ι a u) (N := (Reg.line r e).free r κ b v) (ofMatrix m k) = rdim R ((rows ι (x.deg (a - 1))).map (x.mat m)) := by
  have comm a b := (commute_odd e b a).symm
  obtain ⟨y, l⟩ := exists_lifts (M := line R r) comm (isInduced_changeCoefficients (even e) _)
  have L := (Reg.line r e).lifts
  have deg {φ ψ y} (h : Lifts ψ (line R r) y (changeCoefficients φ _)) (a) : y.deg a = (freeRankOneAxial R r).deg a := (h.deg a).trans (rise_baseChange ..)
  have mat {φ ψ y} (h : Lifts ψ (line R r) y (changeCoefficients φ _)) (c) {ι κ : Type} [Fintype ι] (m : Matrix ι κ _) (w) :
      y.mat m (each (changeCoefficients ψ _) _ w) = each (changeCoefficients ψ _) _ (m.vecMulLinear.restrictScalars R w) :=
    funext fun i => (y.mat_apply ..).trans <| .trans (Finset.sum_congr rfl fun _ _ => (h.line_act c ..).trans (changeCoefficients_mul ..).symm) (map_sum (changeCoefficients ..) ..).symm
  have l' := l.pi (K.cx.V 2) 0
  obtain ⟨q, hq⟩ : ∃ q : _ →ₗ[R] W, ∀ w, q (each (changeCoefficients (even e) _) _ w) = j (Graded.lin p w) := ⟨_, l'.induced.map_apply _⟩
  let sw (ι κ : Type) := flipRows R (Toric R r) ι κ
  have swap (ι κ A) : (rows ι (rows κ A)).map (sw ι κ).toLinearMap = rows κ (rows ι A) := by ext; simpa [sw, Function.swap] using forall_comm
  have ex : rows _ ((freeRankOneAxial R r).deg (b - 1)) ⊓ q.ker = (rows _ ((freeRankOneAxial R r).deg (b - 1 + -1))).map ((Reg.line r e).x.mat (K.cx.d 2)) := by
    have := (rise_inf l'.induced).symm.trans ((congrArg (rise (each (changeCoefficients (even e) _) _)) ker).trans (map_rise (mat L (commute_odd e) _)).symm)
    simpa only [rise_ker l'.induced h.induced hq, rise_pi, ← l.deg, deg l, add_zero] using this
  have src : x.deg (a - 1) = (rows _ ((freeRankOneAxial R r).deg (a - 1))).map q := by
    rw [h.deg, onto.antisymm (map_le_iff_le_comap.2 fun _ => lin_mem p), ← map_rise hq, ← l'.deg, Probe.pi_deg, deg l, add_zero]
  have inj {A B} : exc (Submodule.map (sw (K.cx.V 2) κ).toLinearMap A) (Submodule.map (sw ..).toLinearMap B) = exc A B := by
    rw [exc, ← Submodule.map_inf _ (sw ..).injective, realDim_map_eq₂ (by simp), realDim_map_eq₂ (by simp)]; rfl
  trans exc ((rows ι (rows _ ((freeRankOneAxial R r).deg (a - 1)))).map ((y.pi (K.cx.V 2) 0).mat m)) (rows κ (rows _ ((freeRankOneAxial R r).deg (b - 1)) ⊓ q.ker))
  · rw [Bundle.corank, Reg.up_eq _ (mat l comm m), ex, ← inj, Probe.pi_deg, Probe.pi_deg, deg L, deg L, t, t', neg_add_eq_sub, show -2 + b = b - 1 + -1 by ring]
    simp only [← map_rows]
    rw [← swap _ ι, ← swap _ κ]
    simp only [← map_comp]
    congr 2 <;> exact LinearMap.ext fun w => funext₂ fun _ _ => by simp [sw, Function.swap, Probe.mat_apply, Probe.pi]
  rw [src, ← map_rows, ← map_comp, ← show q.compLeft _ ∘ₗ (y.pi _ 0).mat m = x.mat m ∘ₗ q.compLeft _ from
    LinearMap.ext (Probe.mat_comm _ fun _ _ => l'.comm h (lin_axis p) hq _), map_comp, ← exc_ker_eq_rdim_map]
  refine congrArg (fun A : Submodule R _ => _ - rdim R A) (le_antisymm (inf_le_inf_left _ fun _ m => funext fun i => (m i trivial).2) ?_)
  rintro _ ⟨⟨w, n, rfl⟩, z⟩
  have mem := (y.pi (K.cx.V 2) 0).mat_mem (a := a - 1) (b := b - 1) (v := w) k.cast
  simp only [Probe.pi_deg, deg l, add_zero] at mem
  exact ⟨⟨w, n, rfl⟩, fun i t => ⟨mem n i t, congrFun z i⟩⟩

theorem kos_eq {σ : Type} [Fintype σ] [LinearOrder σ] (x : σ → Module.End R W) : Jets.kos x = .pi fun U => ∑ T, (∑ i, State.koszul i T U • x i) ∘ₗ .proj T :=
  LinearMap.ext fun c => funext fun U => by simp [Jets.kos_apply, State.koszul, Finset.sum_comm (s := .univ (α := Finset σ)), ite_and, DFunLike.ite_apply]

theorem rank_conj {A A' B B' : (space r).Mod R} (u : A ≅ A') (v : B' ≅ B) (m : ι → κ → (A' ⟶ B')) :
    F.r (biproduct.matrix fun i j => u.hom ≫ m i j ≫ v.hom) = F.r (biproduct.matrix m) := by
  rw [← F.comp_iso (biproduct.matrix m) (biproduct.mapIso fun _ => v).hom, ← F.iso_comp (biproduct.mapIso fun _ => u).hom (_ ≫ _)]
  exact congrArg _ (biproduct.hom_ext _ _ fun _ => biproduct.hom_ext' _ _ (by simp))

def twistTwist (M : Graded R r) [Coherent M] (a n c : ℤ) (e : n + a = c := by omega) : ((M.twist a).twist n).obj ≅ (M.twist c).obj :=
  ⟨arrow (homMk .id (by simp [← e, add_assoc]) fun _ _ => rfl), arrow (homMk .id (by simp [← e, add_assoc]) fun _ _ => rfl), (arrow_comp ..).trans arrow_id, (arrow_comp ..).trans arrow_id⟩

theorem lin_linear (M : Graded R r) (c : _ → ℤ) : Graded.lin (∑ i, c i • M.axis i (a := a) rfl) = ∑ i, c i • M.P.axis i := lin_sum ..

theorem rank_linear [NeZero r] (M : Graded R r) [Coherent M] (φ : _ → Matrix ι κ ℤ) (n c) (e : n + a = c) :
    F.r (Angles.linearOn φ n (n + 1) (M.twist a).obj) = F.r (biproduct.matrix fun p q => arrow (∑ i, φ i p q • M.axis i (a := c) rfl)) := by
  refine .trans (congrArg _ (congrArg _ (funext₂ fun T U => ?_))) (rank_conj (twistIso _ n ≪≫ twistTwist M a n c) (twistIso _ _ ≪≫ twistTwist M a (n + 1) (c + 1)).symm _)
  simp only [linear_twistIso (M.twist a), twistTwist, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, arrow_comp_assoc]
  congr 3; exact Graded.hom_ext (LinearMap.congr_fun ((lin_linear (M.twist a) _).trans (lin_linear M _).symm))

variable (N F top) in
def Plain : Prop := ∀ {a b : ℤ}, a ∈ Set.Icc 1 top → b ∈ Set.Icc 1 top → ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (p : ι → κ → _)
  (m : ι → κ → ((line R r).twist a ⟶ (line R r).twist b)), (∀ i j, Graded.lin (m i j) = (line R r).poly (p i j)) →
    F.r (biproduct.matrix fun i j => arrow (m i j)) = rdim R ((rows ι (N.P.deg (a - 1))).map (.pi fun j => ∑ i, N.poly (p i j) ∘ₗ .proj i))

theorem Lifts.plain (h : Lifts (odd e) N x j) (rank : ∀ {a b : ℤ}, a ∈ Set.Icc 1 top → b ∈ Set.Icc 1 top → ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ _)
    (h : (toric R r).Maps a b m), F.r (arrow (ofMatrix m h)) = rdim R ((rows ι (x.deg (a - 1))).map (x.mat m))) : Plain top N F := fun {a b} u v ι κ _ _ p m e => by
  have right (p f) : (line R r).poly p f = f * (line R r).poly p 1 := by
    induction p using MvPolynomial.induction_on with
    | C => simp [Int.cast_comm]
    | add _ _ p q => simp only [map_add, LinearMap.add_apply, mul_add, ← p, ← q]
    | mul_X _ _ p => simp only [mul_comm _ (MvPolynomial.X _), map_mul, poly_X (line R r), Module.End.mul_apply, freeRankOneAxial_axis, ← mul_assoc, ← p]
  have act (p w) : x.act (op ((line R r).poly p 1)) (j w) = j (N.poly p w) := by
    induction p using MvPolynomial.induction_on with
    | C => simp
    | add _ _ p q => simp [p, q]
    | mul_X _ _ p => simp only [mul_comm _ (MvPolynomial.X _), map_mul, poly_X, poly_X (line R r), Module.End.mul_apply, freeRankOneAxial_axis, op_mul, p, h.axis]
  have n := rank u v (.of fun i j => (line R r).poly (p i j) 1) fun i j => by
    simpa [e, neg_add_eq_sub] using! lin_mem (m i j) (a := -a) (v := 1) (show _ ∈ (toric R r).deg _ by simpa using (toric R r).one_mem)
  replace n := (rank_ofMatrix ..).symm.trans n
  rw [h.deg, rows, ← rise_pi, map_rise (l := each j κ) (f := .pi fun j => ∑ i, N.poly (p i j) ∘ₗ .proj i) fun w => funext (by simp [Probe.mat_apply, act]),
    rdim_rise_eq (h.induced.each _)] at n
  convert n with i j
  exact Graded.hom_ext fun f => congr($(e i j) f).trans (right ..)

namespace Plain
variable (h : Plain top N F)
include h

theorem row (u : a ∈ Set.Icc 1 top) (v : b ∈ Set.Icc 1 top) (p : ι → _) (m : ι → ((line R r).twist a ⟶ (line R r).twist b)) (e : ∀ i, Graded.lin (m i) = (line R r).poly (p i)) :
    F.r (biproduct.desc (arrow <| m ·)) = rdim R ↥(⨆ i, (N.P.deg (a - 1)).map (N.poly (p i))) := by
  classical
  refine .trans ?_ ((h u v (κ := Unit) (fun i _ => p i) (fun i _ => m i) fun i _ => e i).trans ?_)
  · exact (F.le_of_eq_comp (𝟙 _) (biproduct.π (fun _ => ((line R r).twist b).obj) ()) (by simp)).antisymm (F.le_of_eq_comp (𝟙 _) (biproduct.lift fun _ => 𝟙 _) (biproduct.hom_ext _ _ (by simp)))
  rw [← realDim_map_eq₂ (g := .proj ()) fun _ _ z => funext fun _ => z, ← map_comp, rows, ← iSup_map_single, Submodule.map_iSup]
  exact congrArg (fun A : Submodule R _ => rdim R A) (iSup_congr fun i => by rw [← map_comp]; congr 1; ext; simp [Pi.single_apply, apply_ite])

theorem dim (u : a ∈ Set.Icc 1 top) : F.dim ((line R r).twist a).obj = rdim R (N.P.deg (a - 1)) := by
  have := h.row u u (ι := Unit) (fun _ => 1) (fun _ => 𝟙 _) fun _ => (map_one _).symm
  rw [iSup_const, map_one, Module.End.one_eq_id, Submodule.map_id] at this
  exact ((F.le_of_eq_comp (biproduct.ι (fun _ => _) ()) (𝟙 _) (by simp)).antisymm (F.le_tgt _)).trans this

variable [∀ a, Module.Finite R (N.P.deg a)]

theorem koszul (pos : 0 ≤ a) (l : a + 2 ≤ top) :
    F.r (biproduct.matrix fun T U => arrow (∑ i, State.koszul i T U • (line R r).axis i (a := a + 1) rfl)) = kosRank N.P.axis N.P.deg ⊥ a := by
  have e (M : Graded R r) (c : _ → ℤ) : M.poly (∑ i, c i • .X i) = ∑ i, c i • M.P.axis i := by simp only [map_sum, map_zsmul, poly_X]
  have := h (a := a + 1) (b := a + 1 + 1) (by simp; omega) (by simp; omega) (fun T U => ∑ i, State.koszul i T U • .X i)
    (fun T U => ∑ i, State.koszul i T U • (line R r).axis i (a := a + 1) rfl) fun T U => by rw [e (line R r) (State.koszul · T U)]; exact lin_linear (line R r) _
  simp only [kosRank, Pi.bot_apply, pi_univ_bot, excess_bot_eq_realDim]
  exact this.trans (congrArg (fun A : Submodule R _ => rdim R A) (by simp only [kos_eq, add_sub_cancel_right, e]))

variable [Module.Projective R N.V] [NeZero r] (k : Centred s θ F) (start : s.b₀ = 0) (mid : |θ| ≤ π / 3)
include k start mid

theorem exact (wide : 3 ≤ s.v) {g} (pos : 0 ≤ g) (l : g + 3 ≤ top) : Exact N.P g := by
  have := s.le; have := pi_gt_three; have ⟨_, _⟩ := abs_le.1 mid
  have rank (n c) (e : n + g = c) (p : 0 ≤ n) (q : n ≤ 1) := (rank_linear (a := g + 1) (line R r) _ n (c + 1) (by omega)).trans (h.koszul (by omega) (by omega))
  have n := k.koszul (n := 0) (below_of_hl_eq_zero fun n _ _ l => (regular_line.twist (g + 1) (b := 0) (by omega)).cohomologyLength_eq_zero l (by omega)) (above_obj ((line R r).twist (g + 1))) (by simpa)
  rw [rank 0 g (by simp) le_rfl (by simp), rank (0 + 1) (g + 1) (by ring) (by simp) le_rfl, F.dim_iso (twistIso _ _ ≪≫ twistTwist (line R r) (g + 1) (0 + 1) (g + 1 + 1)), h.dim (by simp; omega), add_sub_cancel_right] at n
  exact le_of_exc_nonpos₂ (kosHom_bot.ge.trans (by simp only [kosHom, Pi.bot_apply, excess_bot_eq_realDim]; linarith))

theorem depth (zero : ∀ a < 0, N.P.deg a = ⊥) {c : ℕ} {g : ℤ} (far : g + s.far + 2 * r < 0) (pos : 0 < g + c) (e : (c : ℤ) ∣ a - g) (l : a ≤ top) :
    N.Depth c (r + 1) (a - 1) := fun i _ => by
  obtain p | p := lt_or_ge (a - c) 1
  · simp [zero (a - 1 - c) (by omega)]
  have rank (i a) (l : a ≤ top) (e : (c : ℤ) ∣ a - g) : F.r (powers R r c i a) = rdim R (N.multiples c i (a - 1)) := by
    obtain p | p := lt_or_ge (a - c) 1
    · obtain ⟨t, e⟩ := e
      have : a - c ≤ g := by have : t ≤ 1 := (by by_contra! _; nlinarith); nlinarith
      have := s.le; have := pi_gt_three; have ⟨_, _⟩ := abs_le.1 mid; have := NeZero.pos r
      rw [show N.multiples c i (a - 1) = ⊥ by simp [multiples, zero (a - 1 - c) (by omega)], realDim_of_subsingleton]
      exact (F.nonneg _).antisymm' ((F.le_src _).trans ((F.dim_biproduct_le _).trans (Finset.sum_nonpos fun _ _ =>
        (k.above (above_of_hl_eq_zero (j := 1) fun _ _ _ _ => hl_twist_line_eq_zero_of_neg (by omega) (by omega))).le)))
    refine .trans (by simp [powers, apply_ite arrow]) ((h.row (a := a - c) (b := a) (by simp; omega) (by simp; omega) (fun j : Fin (r + 1) => if j < i then .X j ^ c else 0)
      (fun j => if j < i then (line R r).power c a j else 0) fun j => by split <;> simp [power, poly_X (line R r)]).trans (congrArg (fun A : Submodule R _ => rdim R A) ?_))
    rw [multiples, iSup_subtype, sub_right_comm]
    exact iSup_congr fun j => by by_cases l : j < i <;> simp [l]
  have n := k.regular start mid far pos.le i e
  rw [rank _ a l e, rank _ a l e, rank _ _ (by omega) (sub_right_comm a g c ▸ e.sub dvd_rfl), h.dim (by simp; omega), sub_right_comm] at n
  have fin (i a) : Module.Finite R (N.multiples c i a) := finite_iSup _
  have u := realModuleDim_sup_add_inf (N.multiples c i (a - 1)) ((N.P.deg (a - 1 - c)).map (N.P.axis i ^ c))
  have v := excess_map_eq_excess_comap (A := N.P.deg (a - 1 - c)) (g := N.P.axis i ^ c) (B := N.multiples c i (a - 1))
  rw [← multiples_succ, inf_comm] at u
  exact (eq_of_le_of_realDim_le (le_inf multiples_le_deg (multiples_pow i)) (by unfold exc at v; linarith)).ge

end Plain

structure Whole (s : Scale r) (θ : ℝ) : Prop where
  point : ∃ m : ℤ, s.point.im = m * √3
  angle : ∃ p q : ℤ, 2 * cos θ = p ∧ 2 * sin θ = q * √3

theorem Whole.dim [NeZero r] (w : Whole s θ) (start : s.b₀ = 0) (mid : |θ| ≤ π / 3) (c : μ → ℕ) (pos : 0 < a) :
    ∃ n : ℤ, (gauge R s θ fun i : μ × Fin 2 => c i.1).dim ((line R r).twist a).obj = n := by
  obtain ⟨⟨m, im⟩, p, q, u, v⟩ := w
  obtain ⟨b, re⟩ : ∃ b : ℤ, s.point.re = b := ⟨s.b₀ + Scale.half r s.ε * (s.v + 1), by push_cast; rfl⟩
  have pow (t : ℤ) (n : ℕ) : ∃ x y : ℤ, (((s.point : ℂ) + t + 1) ^ n).re = x ∧ (((s.point : ℂ) + t + 1) ^ n).im = y * √3 := by
    induction n with
    | zero => exact ⟨1, 0, by simp⟩
    | succ n h =>
      obtain ⟨x, y, h, k⟩ := h
      exact ⟨x * (b + t + 1) - 3 * y * m, x * m + y * (b + t + 1), by simp [pow_succ, h, k, re, im]; grind [mul_self_sqrt zero_le_three]⟩
  choose x y h k using (pow · r)
  refine ⟨∑ i, (p * x (c i + a + r - 1) + 3 * q * y (c i + a + r - 1)), (Fintype.sum_prod_type _).trans (.trans (Finset.sum_congr rfl fun i _ => ?_) (Int.cast_sum ..).symm)⟩
  have e := twistTwist (line R r) a (c i) _ rfl
  simp only [RankFn.r_id, RankFn.comap_dim, FormsAsCovers.Hall.Angles.dim_rankFn, Fin.sum_univ_two]
  rw [(s.lines R).rk_iso ((Up R r).mapIso (twistIso _ _ ≪≫ e)), rk_line start mid (by omega), h, k]
  push_cast; grind [mul_self_sqrt zero_le_three]

variable (R) in
theorem exists_bundle [NeZero r] [IsHard (GaussianFoundations.Laurent.lin R)] (w : Whole s θ) (start : s.b₀ = 0) (mid : |θ| ≤ π / 3) (wide : 3 ≤ s.v) (c : μ → ℕ) (le : ∀ i, c i ≤ s.v) :
    ∃ K : Bundle R r, (∀ p, -(r + 3) ≤ K.tw p) ∧ ∀ e, SameRanks (Reg.derived r (-(r + 5)) e) (K.value _ e) (gauge R s θ fun i : μ × Fin 2 => c i.1) := by
  obtain ⟨d, far⟩ := exists_nat_gt (s.far + 2 * r + 1)
  obtain ⟨top, long⟩ := exists_nat_ge (max ((r + 1) * (d + r + 1) + 2 : ℤ) (r + 5))
  obtain ⟨long, _⟩ := max_le_iff.1 long
  obtain ⟨N, proj, fin, zero, rank⟩ := exists_window R start mid c (top + 3)
  choose x j lift rank using rank
  have h : Plain _ N _ := (lift (.id ..)).plain (rank _)
  have k := centred_gauge (R := R) (θ := θ) fun i : μ × Fin 2 => le i.1
  have lin : N.Linear 0 top := ⟨proj, fin, zero, fun a l => (lt_or_ge a 0).elim (fun l => ⟨0, by rw [zero a l]; simp⟩) fun _ => by
    have := w.dim (R := R) start mid c (a := a + 1) (by omega)
    rwa [h.dim (by simp; omega), add_sub_cancel_right] at this, fun g p _ => h.exact k start mid wide p (by omega)⟩
  obtain ⟨L, p, split, -, pres⟩ := lin.exists_complex_of_regular_interval long fun p _ t _ => by
    convert h.depth k start mid zero (c := d + r + 1) (g := 1 - d - p) (a := 1 - d - p + t * (d + r + 1 : ℕ)) (by omega) (by omega) (by simp) (by push_cast; nlinarith) using 1; ring
  obtain ⟨_, _, _, _, split⟩ := split.exists_right
  obtain ⟨_, _, _, _, split⟩ := split.exists_right
  let K : Bundle R r := ⟨_, _, ⟨d, fun _ j => (split j).imp fun _ h => ⟨h.1, fun p _ => h.2 p⟩⟩, r + 3, by simp⟩
  have low : ∀ p, -(r + 3) ≤ K.tw p := by rintro (_ | _ | p) <;> simp [K] <;> omega
  refine ⟨K, low, fun e => Bundle.sameRanks (fun p => by have := low p; omega) (fun M _ m => ?_) fun ι κ _ _ f => ?_⟩
  · have := s.le; have := pi_gt_three; have ⟨_, _⟩ := abs_le.1 mid
    exact k.below ((below_of_hl_eq_zero fun n _ _ l => m.cohomologyLength_eq_zero l (by omega)).shifted 1)
  obtain ⟨m, h, rfl⟩ := exists_matrix (Reg.hom f)
  exact (rank e (by simp; omega) (by simp; omega) m h).trans (corank_free (lift e) K (show -1 - (min 0 _ : ℕ) = (-1 : ℤ) by simp) (show -1 - (min 1 (r + 2) : ℕ) = (-2 : ℤ) by omega)
    p (pres _ (by omega)).1 (pres _ (by omega)).2 h ..).symm

end GaussianVarieties.Heart
