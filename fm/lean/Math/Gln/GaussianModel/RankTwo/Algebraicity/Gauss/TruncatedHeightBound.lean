import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.StableLoads
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.GaussianFlags.Defs
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.TruncatedHeightBoundCost
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.HeightConvergence
import Gln.GaussianModel.RankTwo.TameSystems.Limit.ClassConvergence
import Gln.GaussianModel.RankTwo.TameSystems.Limit.UniformlyTameTerms

noncomputable section
namespace RankTwoForms.Algebraicity₂.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf
open Maass.Varieties (quot)

variable {F : Ground} {u v w θ η : ℝ} {X : Sys (Fun F.k)}

theorem trunc_le {α : F.S.SystemClass₂} {X} (a : Nef α) (p : 0 ≤ u) (x : F.S.V.Subsheaf X) (Y) : F.S.trunc α u Y ≤ dot α (F.S.poles X) + u * dist X Y :=
  ciInf_le_of_le ⟨0, Set.forall_mem_range.2 fun _ => add_nonneg (a.dot_nonneg (nef_poles _)) (by positivity)⟩ ⟨X, x⟩ le_rfl

theorem trunc_le_corank {α : F.S.SystemClass₂} (a : Nef α) (p : 0 ≤ u) (Y) : F.S.trunc α u Y ≤ u * (1 - rk Y) := by
  simpa [dist_comm _ Y, dist_of_le] using trunc_le a p (Class.top _) Y

instance : Nonempty {X : (Fun F.k).Sub Unit // F.S.V.Subsheaf X} := ⟨⊤, Class.top _⟩

theorem eventually_trunc_lt {A : ℕ → Ground} {k : ℕ → ℕ} {P Y} (pos : ∀ n, 0 < k n) (p : ((family A).scale k).Converges P) (u0 : 0 ≤ u)
    (h : ((family A).scale k).trunc (((family A).scale k).cls P) u Y < v) :
    ∀ᶠ n in hyperfilter ℕ, (A n).S.trunc ((k n : ℝ)⁻¹ • (A n).S.cls (P n)) (u * k n) (Y n) / k n < v := by
  set 𝓖 := (family A).scale k
  have unit (n) : 𝓖.unit n = k n := by rw [Varieties.unit_scale _ pos]; simp
  have nef (n) : Nef ((k n : ℝ)⁻¹ • (A n).S.cls (P n)) := (nef_cls _).smul (by positivity)
  have : Nonempty {X // 𝓖.Subsheaf X} := ⟨⊤, .of_forall fun _ => Class.top _, by simp [Varieties.corank]⟩
  obtain ⟨⟨X, x⟩, h⟩ := exists_lt_of_ciInf_lt h
  dsimp only at h
  obtain z | z := (𝓖.corank_nonneg X).eq_or_lt
  · have : u * 𝓖.corank Y < v := by
      linear_combination h + (Varieties.Nef.cls P).dot_nonneg (𝓖.nef_chern X) + u * (abs_le.1 (𝓖.abs_corank_sub_le X Y)).1 - u * z
    filter_upwards [((𝓖.tendsto_corank Y).const_mul u).eventually_lt_const this] with n h
    have := pos n
    grw [trunc_le_corank (nef n) (by positivity)]
    exact h.trans_eq' (by field)
  obtain ⟨Z, s, gap, c⟩ := x.exists_converges z
  have le : 𝓖.dot (𝓖.cls P) (𝓖.chern Z) ≤ 𝓖.dot (𝓖.cls P) (𝓖.chern X) := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨δ, d, h⟩ := s.semicontinuous (.cls P) (𝓖.dot 𝓖.rulings (𝓖.chern X)) e
    exact h X x le_rfl (by rw [Varieties.gap_comm, gap]; exact d.le)
  rw [Varieties.chern.eq_1 _ Z, map_smul, smul_eq_mul] at le
  have t := ((𝓖.tendsto_corank Z).mul (p.tendsto_dot c)).add ((𝓖.tendsto_gap Z Y).const_mul u)
  filter_upwards [c.term, t.eventually_lt_const (u := v) (by linear_combination h + le + u * 𝓖.gap_triangle Z X Y + u * gap)] with n r h
  have := pos n
  grw [trunc_le (X := Z n) (nef n) (by positivity) (by simpa using ((fixed_sys (S := (A n).S)).1 r).2.2.2)]
  refine h.trans_eq' ?_
  simp only [poles_eq_chern, chern, dot_smul_left, dot_smul_right, dot_cls, unit, Varieties.dot_apply]
  field_simp; rfl

theorem eventually_trunc_le (x : F.S.Fixed X) (vol : dot (F.S.cls X) (F.S.cls X) = 2 * v) (t : 0 ≤ θ) (t1 : θ ≤ 1) (w0 : 0 < w) (e : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ (A : Ground) (f : F.Hom A) (Y), A.S.V.field Y → (1 - θ / 2) * (A.S.trunc (f.cl (F.S.cls X)) (2 * θ * v * m) Y / m) ≤
      stable f (X ^ m) (fun _ => w * m) ((1 + θ) ^ 2 * v * m ^ 2) Y / m ^ 2 - v * (1 - rk Y) + η := by
  have v0 : 0 ≤ v := by linarith [(nef_cls (S := F.S) X).dot_nonneg (nef_cls X)]
  have t2 : 0 < 1 - θ / 2 := by linarith
  have slowly {p : ℕ → Prop} (h : ∀ᶠ k in slow (hyperfilter ℕ : Filter ℕ), ∀ᶠ n in hyperfilter ℕ, p (k n)) : ∀ᶠ m in atTop, p m :=
    (eventually_of_slow (p := fun m _ => p m) h).mono fun _ => eventually_const.1
  apply slowly
  filter_upwards [Varieties.Growth.isLine x, slow_pos, slow_tendsto] with k line pos top
  by_contra bad
  simp only [← Ultrafilter.eventually_not, not_forall, not_le] at bad
  obtain ⟨A, f, Y, bad⟩ := choose_ground bad
  let 𝓖 := (family A).scale k
  let c := (changes f).scale k
  let P (n) := lift (f n) (X ^ k n)
  have unit (n) : 𝓖.unit n = k n := by rw [Varieties.unit_scale _ pos]; simp
  have k0 (n) : (k n : ℝ) ≠ 0 := mod_cast (pos n).ne'
  have one : Tendsto (fun n => (k n / k n : ℝ)) (hyperfilter ℕ) (𝓝 1) := by simp [k0]
  have ray (m : ℕ → ℕ) (t : ℝ) (h : Tendsto (fun n => (m n / k n : ℝ)) (hyperfilter ℕ) (𝓝 t)) : 𝓖.Even (fun n => lift (f n) X ^ m n) (t • F.S.V.family.deg fun _ => X) := by
    simpa [c, lift_pow _ x.isOver] using c.even (Varieties.Rational.converges_pow x top h).1
  have roots : Varieties.Growth.HasRoots 𝓖 P (F.S.V.family.deg fun _ => X) := by
    simpa [P, lift_pow _ x.isOver] using Varieties.Growth.hasRoots_of_ray (𝓕 := 𝓖) (tendsto_natCast_atTop_atTop.comp top) ray one
  have fixed (n) : (A n).S.Fixed (P n) := (f n).change.fixed (x.pow _)
  have cls (n) : (A n).S.cls (P n) = (k n : ℝ) • (f n).cl (F.S.cls X) := by rw [← (f n).change.cl_cls (x.pow _), cls_pow x, map_smul]
  have conv : 𝓖.Converges P := ⟨roots.even.rational, .of_forall fixed, fun i => tendsto_const_nhds.congr fun n => by
    rw [roots.even.deg_eq, unit, eq_div_iff (k0 n), ← x.cls_fst]
    exact .trans (by simp [cls, mul_comm]) ((fixed n).cls_fst i)⟩
  have volP : 𝓖.vol (𝓖.cls P) = v := by
    rw [Varieties.vol_eq_dot, div_eq_iff two_ne_zero]
    refine tendsto_nhds_unique (conv.tendsto_dot conv) (tendsto_const_nhds.congr fun n => ?_)
    rw [unit, eq_div_iff (pow_ne_zero _ (k0 n)), Varieties.dot_apply]
    exact .trans (by simp only [cls, dot_smul_left, dot_smul_right, IsChange.dot_cl, vol]; ring) (dot_cls (S := (A n).S) _ _)
  have eq : c.sys (fun n => X ^ k n) = P := by simp [c, P]
  have isLine : Varieties.Growth.IsLine 𝓖 P := roots.isLine fun Λ l => by
    rw [← eq, c.hull line.rational.over l, line.hull l, Varieties.vol_eq_dot, Varieties.vol_eq_dot, Varieties.dot_apply, Varieties.dot_apply, c.inter_cls line.rational line.rational]
  have le := 𝓖.cost_trunc_cls_le_corank_mul_hull (Y := Y) (bad.mono fun _ h => h.1) 
    ⟨conv.rational, fun h => ⟨P, isLine, smul_le_of_le_one_left (Varieties.Nef.cls P).nonneg h.le, le_rfl, fun _ _ _ _ => le_rfl⟩⟩ volP t t1
  have o : 𝓖.Over (P * quot Y) := conv.rational.over.mul <| bad.mono fun n ⟨y, h⟩ => over_quot y <| (rk_le_one _).lt_of_ne fun z => by
    grw [trunc_le_corank ((f n).change.nef (nef_cls X)) (by positivity)] at h
    simp [stable, z, e.not_gt] at h
  have := 𝓖.corank_nonneg Y
  grw [Varieties.hull_le_hullAt o (fun _ => w0) (by positivity)] at le
  have lim := (𝓖.tendsto_corank Y).mul ((Varieties.Volume.tendsto_term_hull (Λ := (1 + θ) ^ 2 * v) o (fun _ => w0) (by positivity)).sub_const v)
  obtain ⟨n, ⟨-, a⟩, b, d⟩ := (bad.and ((lim.eventually_const_lt (sub_lt_self _ (half_pos e))).and
    (eventually_trunc_lt pos conv (by positivity) ((lt_div_iff₀' t2).2 (le.trans_lt (lt_add_of_pos_right _ (half_pos e))))))).exists
  rw [lt_div_iff₀' t2, cls, inv_smul_smul₀ (k0 n)] at d
  rw [unit, Fintype.card_fin] at b
  change _ < _ * ((A n).S.V.hull (lift (f n) (X ^ k n) * sys ⊤ (Y n)) _ _ / _ - _) at b
  unfold stable at a
  exact lt_irrefl (0 : ℝ) (by linear_combination a + b + d)

end RankTwoForms.Algebraicity₂.Gauss
