import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.TorsionFree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.Subquotients

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Products Products.Rough Filter Topology
open Grand.Limit (Divisors IsConvex)

variable {P K : Type} [Divisors P] [OpField K] {d R : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}
  {a o Φ z z' : Deg H} {e r : ℝ} {T N : GradedSubmodules M} {f : ℝ × ℝ × ℝ → ℝ}

theorem Rate.shift (h : Rate f r) (k : ℕ) : Rate (fun u => f (u + (0, (k : ℝ), (k : ℝ)))) r := by
  have one := (tendsto_natCast_div_add_atTop (k : ℝ)).inv₀ one_ne_zero
  rw [Rate, ← prod_atTop_atTop_eq] at h ⊢
  refine (((h.comp ((tendsto_add_atTop_nat k).prodMap (tendsto_add_atTop_nat k))).mul ((one.comp tendsto_fst).mul (one.comp tendsto_snd))).congr' ?_).mono_right (by simp)
  filter_upwards [(eventually_gt_atTop 0).prod_mk (eventually_gt_atTop 0)] with v ⟨_, _⟩
  simp; field_simp

variable (Φ z z' T) in
structure IsTorsion : Prop extends IsFree z z' T where
  null ⦃a : Deg H⦄ : IsConvex a.1 → Rate (fun u => dm (T.1 (a + twists Φ z z' u))) 0
  rate ⦃a : Deg H⦄ : IsConvex a.1 → ∃ r, Rate (fun u => dm (⊤ : Submodule Kᵐᵒᵖ (M.obj (a + twists Φ z z' u)))) r

structure Fits (R m p : ℝ) (u : ℝ × ℝ × ℝ) : Prop where
  nonneg : 0 ≤ u
  wall : u.1 ≤ R * u.2.2
  fast : u.2.1 ≤ R * p
  slow : u.2.2 ≤ R * m

theorem isRow_of_fits {ι : Type} {σ : Scales ι} {𝒰 : Ultrafilter ι} (eq : σ.l = 𝒰) {u : ι → _} (h : ∀ i, Fits R (σ.m i) (σ.p i) (u i)) (le : e ≤ R) {k} (l : k ≤ R + 1) :
    IsRow σ e (R + 1 + R * (R * R)) (k, u) := by
  have key {f g : ι → ℝ} {C} (p : ∀ i, 0 < g i ∧ 0 ≤ f i ∧ f i ≤ C * g i) : ∃ x ∈ Set.Icc 0 C, Tendsto (fun i => f i / g i) 𝒰 (𝓝 x) :=
    isCompact_Icc.ultrafilter_le_nhds (𝒰.map _) (tendsto_principal.2 (.of_forall fun i => ⟨div_nonneg (p i).2.1 (p i).1.le, (div_le_iff₀ (p i).1).2 (p i).2.2⟩))
  obtain ⟨W, ⟨W0, W1⟩, w⟩ := key (f := (u · |>.1)) (C := R * R) fun i => ⟨(σ.pos i).1, (h i).1.1, by grw [(h i).wall, (h i).slow, mul_assoc]⟩
  obtain ⟨Y, ⟨Y0, Y1⟩, y⟩ := key fun i => ⟨(σ.pos i).2, (h i).1.2.1, (h i).fast⟩
  obtain ⟨X, ⟨X0, X1⟩, x⟩ := key fun i => ⟨(σ.pos i).1, (h i).1.2.2, (h i).slow⟩
  have cone := le_of_tendsto_of_tendsto' w (x.const_mul (R : ℝ)) fun i => (div_le_div_of_nonneg_right (h i).wall (σ.pos i).1.le).trans_eq (mul_div_assoc ..)
  have : (0 : ℝ) ≤ R * (R * R) := by positivity
  exact ⟨by omega, (h · |>.1), (W, Y, X), ⟨eq ▸ w, eq ▸ y, eq ▸ x⟩, ⟨W0, Y0, X0⟩, fun (z : X = 0) => le_antisymm (by simpa [z] using cone) W0, by push_cast; linarith,
    by push_cast; linarith [mul_le_mul le W1 W0 R.cast_nonneg]⟩

variable [HasLengths M]

theorem dim_map_proj (a) : dm ((GradedSubmodules.map (GradedSubmodules.proj T) N).1 a) = dm (N.1 a) - dm ((N ⊓ T).1 a) :=
  (ex_map (T.1 a).mkQ ..).trans ((congrArg _ (Submodule.ker_mkQ _)).trans (ex_eq ..))

theorem dim_eq_of_unit_twist {n φ} {b : Deg H} (N : GradedSubmodules M) (eq : (X.val n · φ) = (b - a).1) : dm (N.1 a) = dm (N.1 b) := by
  have le {a b : Deg H} {φ} (eq : (X.val n · φ) = (b - a).1) : dm (N.1 a) ≤ dm (N.1 b) := by
    refine (length_map_of_injective (f := (M.act a b (Y.all.of (b - a) (Lat.unit Y φ))).hom) (Function.LeftInverse.injective
      (g := M.act b a (Y.all.of (a - b) (Lat.unit Y (-φ)))) fun v => ?_) _).ge.trans (dim_submodule_mono (Submodule.map_le_iff_le_comap.2 fun _ m => GradedSubmodules.act_mem N m ..))
    refine (act_act (Tests.Filtration.of_mem ..) (add_sub_cancel ..) _ v).trans ?_
    rw [← Tests.Filtration.of_mul (g'' := 0) (Lat.unit_mem Y fun p => by simp [congrFun eq p]) (Lat.unit_mem Y eq.le) (by simp), ← Subring.coe_mul, ← Lat.unit_add]
    simp [Tests.Filtration.of_one]
  exact (le eq).antisymm (le (φ := -φ) (funext fun p => by simp [congrFun eq p]))

theorem defect_eq_of_unit_twist {n φ k} {b h : Deg H} (x : Fin k → _) (N : GradedSubmodules M) (eq : (X.val n · φ) = (b - a).1) : submoduleKoszulLength x h N a = submoduleKoszulLength x h N b := by
  have same (a) : chains h N 0 a = (within (k := k) N h univ).1 a := Submodule.ext fun _ => mem_chains.trans (.trans (by simp) mem_within.symm)
  rw [submoduleKoszulLength, submoduleKoszulLength, same, same]
  exact congrArg₂ (· - 2 * ·) (dim_eq_of_unit_twist (within N h univ) eq) (dim_eq_of_unit_twist (GradedSubmodules.map (diff M x h) (within N h univ)) eq)

namespace IsTorsion
variable (t : IsTorsion Φ z z' T)
include t

theorem top (c : IsConvex a.1) : ∃ r, Rate (fun u => dm (⊤ : Submodule Kᵐᵒᵖ ((GradedSubmodules.quot T).obj (a + twists Φ z z' u)))) r :=
  (t.rate c).imp' (· - 0) fun _ h => (h.sub (t.null c)).congr fun _ => (sub_div ..).symm.trans <| congrArg (· / _) <|
    (top_inf_eq T ▸ dim_map_proj (N := ⊤) (T := T) _).symm.trans (congrArg dm ((Submodule.map_top _).trans (Submodule.range_mkQ _)))

theorem full (h : Slant X Φ.1 z.1 z'.1 e) (c : IsConvex a.1) : ∃ ρ, HasRank ρ (twists Φ z z') a (⊤ : GradedSubmodules (GradedSubmodules.quot T)) := by
  have k {u} (p : 0 ≤ u) : IsConvex (a + twists Φ z z' u).1 := Divisors.add_mem c (h.isConvex p)
  choose! ρ lim using fun g p => t.top (k (u := g) p)
  have le {g u} (p : 0 ≤ g) (q : 0 ≤ u) : ρ g ≤ ρ u := by
    obtain ⟨y, eff⟩ := h.siu_theorem (-g.1) (e * g.1 + 1) (by linarith)
    obtain ⟨n, l⟩ := exists_nat_ge (max (g.2.1 + y) (g.2.2 + (e * g.1 + 1)))
    obtain ⟨τ⟩ := t.broad (u := u + (0, (n : ℝ), (n : ℝ)) - g) h ((eff.add (.of_convex (h.isConvex (u := u + (0, (n : ℝ) - (g.2.1 + y), (n : ℝ) - (g.2.2 + (e * g.1 + 1))))
      (add_nonneg q ⟨le_rfl, sub_nonneg.2 (le_of_max_le_left l), sub_nonneg.2 (le_of_max_le_right l)⟩)))).mono fun _ => le_of_eq (by simp [twists]; ring))
    exact le_of_tendsto_of_tendsto' (lim g p) ((lim u q).shift n) fun v => div_le_div_of_nonneg_right ((length_map_of_injective (τ.injective
      (Divisors.add_mem (k p) (h.isConvex (by simp [Prod.le_def]))) (Divisors.add_mem (k q) (h.isConvex (by simp [Prod.le_def, add_nonneg])))
        (by simp only [map_sub, map_add]; abel)) ⊤).ge.trans (dim_submodule_mono le_top)) (by positivity)
  exact ⟨ρ 0, fun g p => (le p le_rfl).antisymm (le le_rfl p) ▸ (lim g p).congr fun _ => by dsimp only; rw [add_right_comm]; rfl⟩

theorem null_inf (N : GradedSubmodules M) (c : IsConvex a.1) : Rate (fun u => dm ((N ⊓ T).1 (a + twists Φ z z' u))) 0 :=
  squeeze_zero (fun _ => div_nonneg (ex_nonneg ..) (by positivity)) (fun _ => div_le_div_of_nonneg_right (dim_submodule_mono ((inf_le_right : N ⊓ T ≤ T) _)) (by positivity)) (t.null c)

theorem hasRank (h : Slant X Φ.1 z.1 z'.1 e) (c : IsConvex a.1) (l : HasRank r (twists Φ z z') a N) : HasRank (r - 0) (twists Φ z z') a (GradedSubmodules.map (GradedSubmodules.proj T) N) := fun g p =>
  ((l g p).sub (t.null_inf (a := a + twists Φ z z' g) N (Divisors.add_mem c (h.isConvex p)))).congr fun _ => (sub_div ..).symm.trans
    (congrArg (· / _) (by dsimp only; rw [add_right_comm a (twists Φ z z' g)]; exact (dim_map_proj _).symm))

theorem isGeneric (h : Slant X Φ.1 z.1 z'.1 e) (start : IsConvex o.1) (c : IsConvex a.1) {x : Fin (d + 1) → _} (div : Lat.Divides Y x a (d • a.1))
    (rank : ∀ j : ℕ, ∃ ρ, HasRank ρ (twists Φ z z') (o + j • a) N) {L I} (small : ∀ j ≤ L, ∃ r ≤ I, Rate (fun u => submoduleKoszulLength (Y.all.cen a <| x ·) a N (o + j • a + twists Φ z z' u)) r) :
    IsGeneric (cone H) (twists Φ z z') (GradedSubmodules.map (GradedSubmodules.proj T) N) ⟨(Y.all.cen a <| x ·), a, fun _ => Tests.Filtration.of_mem ..⟩ o L I := by
  have k (j : ℕ) : IsConvex (j • a).1 := nsmul_mem (S := cone H) (x := a) c j
  have null (j : ℕ) {g : Deg H} (c : IsConvex g.1) : Rate (fun u => dm ((N ⊓ T).1 (o + j • a + twists Φ z z' u + g))) 0 :=
    (t.null_inf (a := o + j • a + g) N (Divisors.add_mem (Divisors.add_mem start (k j)) c)).congr fun _ => by dsimp only; rw [add_right_comm _ g]
  refine ⟨start, c, fun _ p => t.sees p c div, fun j => let ⟨_, l⟩ := rank j; ⟨_, t.hasRank h (Divisors.add_mem start (k j)) l⟩,
    fun j => t.full h (Divisors.add_mem start (k j)), fun j l => (small j l).imp fun r => .imp_right fun lim => lim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun v => ?_)
      (sum_const_zero (M := ℝ) ▸ tendsto_finsetSum univ fun (U : Finset (Fin (d + 1))) _ => null j (k #U)))⟩
  rw [← sum_div, Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg (a := (v.1 * v.2 : ℝ)) (by positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  dsimp only
  generalize o + j • a + twists Φ z z' _ = b
  obtain ⟨p, -, q⟩ := submoduleKoszulLength_map_two_of_three (z := fun j => Y.all.cen a (x j)) (fun _ => Tests.Filtration.of_mem ..) (GradedSubmodules.proj T) N b
  rw [show N ⊓ pre (GradedSubmodules.proj T) ⊥ = N ⊓ T from congrArg _ (GradedSubmodules.ext fun _ => Submodule.ker_mkQ _)] at p q
  have := (le_abs_self _).trans (abs_submoduleKoszulLength_sub_le_sum (z := fun j => Y.all.cen a (x j)) (e := a) (bot_le : ⊥ ≤ N ⊓ T) b)
  exact le_trans (by rw [submoduleKoszulLength_bot, abs_le]; constructor <;> linarith) this

end IsTorsion

theorem exists_defect_map_proj_le (d R : ℕ) : ∃ L : ℕ, ∃ C > (0 : ℝ), ∀ {P K : Type} [Divisors P] [OpField K] {X : Summit.Model P d} {Y : X.Over} {H} {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}
    [HasLengths M] {T N : GradedSubmodules M} {Φ z z' o h : Deg H} {x : Fin (d + 1) → _} {e I J : ℝ}, Slant X Φ.1 z.1 z'.1 e → e ≤ R → IsTorsion Φ z z' T → IsConvex o.1 → IsConvex h.1 →
    Lat.Divides Y x h (d • h.1) → (∀ j : ℕ, ∃ ρ, HasRank ρ (twists Φ z z') (o + j • h) N) →
    (∀ j ≤ L, ∃ r ≤ I, Rate (fun u => submoduleKoszulLength (Y.all.cen h <| x ·) h N (o + j • h + twists Φ z z' u)) r) → 0 ≤ I → I < J →
    ∀ᶠ m : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ ⦃E u⦄, Fits R m p E → Fits R m p u → ∀ k ≤ R, ∀ (𝔸 : Axes (Y.all.deg H) d) [Transport.Same (Y.all.axes H) 𝔸],
      𝔸.h = h + twists Φ z z' E → submoduleKoszulLength 𝔸.cen 𝔸.h (GradedSubmodules.map (GradedSubmodules.proj T) N) (o + k • h + twists Φ z z' u) ≤ C * J * (p * m) := by
  obtain ⟨L, L0, main⟩ := exists_defect_le_of_skoda (d + 1) (R + 1 + R * (R * R))
  refine ⟨L, 2 ^ L * (L * L), by positivity, ?_⟩
  intro P K _ _ X Y H M _ T N Φ z z' o h x e I J slant few t start c div rank small I0 lt
  by_contra! no
  have this (n : ℕ) : ∃ m p : ℝ, (n + 1 ≤ m ∧ m * m ≤ p) ∧ ∃ E u, Fits R m p E ∧ Fits R m p u ∧ ∃ k ≤ R, ∃ 𝔸 : Axes (Y.all.deg H) d, Transport.Same (Y.all.axes H) 𝔸 ∧
      𝔸.h = h + twists Φ z z' E ∧ 2 ^ L * (L * L) * J * (p * m) < submoduleKoszulLength 𝔸.cen 𝔸.h (GradedSubmodules.map (GradedSubmodules.proj T) N) (o + k • h + twists Φ z z' u) :=
    (no.forall_exists_of_atTop _).imp fun _ k => (k.2.forall_exists_of_atTop _).imp fun _ l => ⟨⟨k.1, l.1⟩, l.2⟩
  choose m p large E u fE fu k l 𝔸 same eq bad using this
  have m0 (n) : 0 < m n := n.cast_add_one_pos.trans_le (large n).1
  have p0 (n) : 0 < p n := (mul_pos (m0 n) (m0 n)).trans_le (large n).2
  have top : Tendsto m (hyperfilter ℕ) atTop := tendsto_atTop_mono (fun n => (lt_add_one _).le.trans (large n).1) (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)
  let σ : Scales ℕ := ⟨hyperfilter ℕ, m, p, fun n => ⟨m0 n, p0 n⟩, top, tendsto_atTop_mono (large · |>.2) (top.atTop_mul_atTop₀ top)⟩
  have base := t.isBase (σ := σ) slant (squeeze_zero (fun n => (div_pos (m0 n) (p0 n)).le)
    (fun n => (div_le_div_of_nonneg_left (m0 n).le (mul_pos (m0 n) (m0 n)) (large n).2).trans_eq (div_self_mul_self' _)) top.inv_tendsto_atTop) fun _ => t.top
  have each (k) (l : k ∈ Iic R) := main base (t.isGeneric slant start c div rank small) le_rfl
    (isRow_of_fits (σ := σ) rfl fu few (Nat.le_succ_of_le (mem_Iic.1 l))) (isRow_of_fits (σ := σ) rfl fE few (Nat.le_add_left ..)) I0 lt
  obtain ⟨n, all⟩ := Eventually.exists (f := (hyperfilter ℕ).1) ((Iic R).eventually_all.2 each)
  simp only [row, AddMonoidHom.mk'_apply, one_nsmul, ← eq] at all
  have := same n
  exact (bad n).not_ge (((all _ (mem_Iic.2 (l n)) (𝔸 n).cen (𝔸 n).mem fun _ k _ =>
    Transport.mem_span (A := Y.all.rich H) (eq n ▸ Divisors.add_mem c (slant.isConvex (fE n).1)) k).trans_eq (by simp only [σ, Scales.unit]; ring)))

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
