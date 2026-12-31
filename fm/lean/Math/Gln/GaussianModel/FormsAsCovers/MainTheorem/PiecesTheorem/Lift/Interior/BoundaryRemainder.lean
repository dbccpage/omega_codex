import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Interior.Faces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.Centre

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Finset Model Model.Over
open Grand.Limit (Divisors)
open Products (GradedSubmodules Shifted)
open Products.Rough (ex dm HasLengths ex_eq dim_map_eq_sub_dim_inf_ker dim_submodule_mono convex_of convex_add convex_smul convex_nsmul)
open Transport (IsAmple)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c e o : Deg H} {s t : Y.Ring}

local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

open Grand Grand.Variety Topology Yoneda
open FormsAsCovers.Summit.Products.Lat (Stage)
open Fibres.Finer.FibreRefinement (Halves Often)
open FormsAsCovers.Summit.Products.Rough (pre)

theorem Odd.reach_ker [HasLengths M] (S : Odd M) {σ s : Sect Y H} (ρ) (y : Subring.center Y.Ring) (eq : s.s = y * σ.s) (a) :
    |σ.rank (GradedSubmodules.quot (S.ker ρ)) a - (ρ * σ).rank M a| ≤ s.coker M a := by
  let f := S.app ρ.s (a + σ.e) (a + σ.e + ρ.e)
  have key (g : M.obj a →ₗ[Y.Cᵐᵒᵖ] _) (u : M.obj (a - s.e) →ₗ[Y.Cᵐᵒᵖ] _) : dm (f ∘ₗ g).range - dm (f ∘ₗ g ∘ₗ u).range ∈ Set.Icc 0 (dim M a - dm u.range) := by
    rw [← LinearMap.comp_assoc, LinearMap.range_comp u]; refine ⟨sub_nonneg.2 (dim_submodule_mono LinearMap.map_le_range), ?_⟩
    rw [dim_map_eq_sub_dim_inf_ker, Products.Rough.dim_range_eq_sub_dim_ker]; change dim M a - _ - _ ≤ _; linarith [dim_submodule_mono (inf_le_right (a := u.range) (b := (f ∘ₗ g).ker))]
  have m := s.mem_of (sub_add_cancel a _).le
  have p := key (mul M a _ σ.s).hom (S.app s.s _ _); have q := key (S.app σ.s a _) (mul M _ _ s.s).hom
  rw [S.rank m, show (mul M a (a + σ.e) σ.s).hom ∘ₗ S.app s.s (a - s.e) a = S.app σ.s a _ ∘ₗ (mul M _ _ s.s).hom from
    eq ▸ LinearMap.ext (S.cross y (eq ▸ m) (σ.mem_of le_rfl) (eq ▸ m) (σ.mem_of le_rfl))] at p
  have one : σ.rank (GradedSubmodules.quot (S.ker ρ)) a = dm (f ∘ₗ (mul M a _ σ.s).hom).range := by
    rw [Sect.rank, Model.reach, ← LinearMap.range_comp_of_range_eq_top _ ((S.ker ρ).1 a).range_mkQ]
    rw [Products.Rough.dim_range_eq_sub_dim_ker]; exact (Products.Rough.dim_range_eq_sub_dim_ker _).trans (by congr 2; exact Submodule.ext fun _ => Submodule.Quotient.mk_eq_zero _)
  have two : (ρ * σ).rank M a = dm (f ∘ₗ S.app σ.s a _).range := by
    rw [Sect.rank, ← S.rank ((ρ * σ).mem_of le_rfl), Sect.e_mul, add_comm ρ.e, ← add_assoc]
    congr 2; exact (LinearMap.ext (S.comp (σ.mem_of le_rfl) (ρ.mem_of le_rfl))).symm
  rw [one, two, s.coker_eq (sub_add_cancel ..), abs_le]; change _ ∈ Set.Icc _ (_ - reach M (a - s.e) a s.s) at q
  constructor <;> linarith [p.1, p.2, q.1, q.2]

theorem _root_.FormsAsCovers.Summit.Fibres.Finer.FibreRefinement.Halves.move [NeZero d] {F : Type} [OpField F] [Consts Y.C F] [Serves Y.C F] {S : Yoneda.Exchange Y.C F} {T : NearSectionPair H S} {E : Y.Sheaf H}
    [HasLengths E.M] {U J N : GradedSubmodules E.M} {c' o' h v w x η k} (l : Halves T U J N c h o v w x η k) (pos : 0 ≤ η) (j : ℕ) (eq : c + o = c' + o' + j • T.deg 1) :
    Halves T U J N c' h o' v w x η k := by
  have key {a b δ f} (l : Often T a o δ f) (e : a - c = b - c' := by abel) (z : 0 ≤ δ := by positivity) : Often T b o' δ f :=
    (tendsto_add_atTop_nat j).frequently_map _ (fun i l => by
    rw [show (((i + j : ℕ), (i + j : ℕ)) : ℝ × ℝ) = ((i : ℝ), (i : ℝ)) + j • 1 by ext <;> simp, map_add, map_nsmul]
    exact le_of_eq_of_le (congrArg f (by linear_combination (norm := module) -eq - e)) (l.trans (by gcongr; simp))) l
  obtain ⟨le, fg, parted, steady, interior, rest, e, g, σ, s, y, δ, Z, Z', p, q, fin, bound, small⟩ := l
  have := q.1
  exact ⟨le, fg, fun n m => (parted n m).imp (key ·) (key ·), fun n m => key (steady n m), fun i j m 𝔸 _ e => key (interior i j m 𝔸 e), fun n m 𝔸 _ e => key (rest n m 𝔸 e),
    e, g, σ, s, y, δ, Z, Z', p, q, fin, bound, fun n m => (small n m).imp (key ·) fun k j l => (k j l).imp (key ·) (key ·)⟩

theorem Face.tendsto_sect {B : Ground} {A : B.Tame tripleUltrafilter} {F : Type} [OpField F] [Consts Y.C F] [Serves Y.C F] {E : Yoneda.Exchange Y.C F} {T : NearSectionPair H E} {Z : Sites T A} [HasLengths M]
    {U : GradedSubmodules M} (q : Face o U Z) (σ : Sect Y H) (p : Cvx a.1) (c : Cvx σ.e.1) :
    Tendsto (fun i : ℕ => σ.rank (GradedSubmodules.quot U) (a + (o + T.deg (i, i))) / i ^ 2) atTop (𝓝 (Mx.rk (q.inner.act a (a + σ.e) fun _ => σ.s))) := by
  have : HasLengths q.Q := (⟨q.taut.isOver · |>.finite⟩)
  have same a : σ.rank q.Q a = σ.rank (GradedSubmodules.quot U) a := by
    rw [Sect.rank, Sect.rank, Model.reach, Model.reach, ← LinearMap.range_comp_of_range_eq_top _ (U.1 a).range_mkQ, ← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (q.onto a)),
      ← ModuleCat.hom_comp, ← q.π.comm]
    refine (Products.Rough.dim_range_eq_sub_dim_ker _).trans (.trans ?_ (Products.Rough.dim_range_eq_sub_dim_ker _).symm)
    congr 2; exact Submodule.ext fun _ => (SetLike.ext_iff.1 (q.ker _) _).trans (Submodule.Quotient.mk_eq_zero _).symm
  simpa only [same] using q.sees.tendsto_rank σ p c

theorem Odd.fg_ker [∀ a, QuaternionForms.IsLat Y.C (M.obj a)] (S : Odd M) (σ a) : ((S.ker σ).1 a).FG := FormsAsCovers.Summit.Products.fg_comap _ Submodule.fg_bot
theorem Odd.fg_rest [∀ a, QuaternionForms.IsLat Y.C (M.obj a)] (S : Odd M) (ρ σ a) : ((S.rest ρ σ).1 a).FG := .sup (Module.Finite.fg_top.map _) (S.fg_ker ρ a)

theorem Odd.isUniformUpTo_ker_and_rest (S : Odd M) (h : IsTaut M) (ρ σ) : Ends.HasSmallDefect (S.ker ρ) ∧ Ends.HasSmallDefect (S.rest ρ σ) :=
  have ker := Ends.HasSmallDefect.comap h (Ends.isCalm_bot (M := M)) (S.shift ρ); ⟨ker, ((Ends.tendsToZeroOnNarrowUnits_both h).1.map _).sup ker⟩

theorem Halved.mono {F : Type} [OpField F] [Consts Y.C F] {E : Yoneda.Exchange Y.C F} {T : NearSectionPair H E} {S : Odd M} {ρ σ Γ t D δ ε} (h : Halved o T S ρ σ Γ t D δ) (l : δ ≤ ε) :
    Halved o T S ρ σ Γ t D ε := Frequently.mono h fun i h a m => have le := mul_le_mul_of_nonneg_right l (sq_nonneg (i : ℝ))
  (h a m).imp (.imp (·.trans le) (·.trans le)) fun k v x y => (k v x y).trans le

variable {F : Products.Lat.Frame ι X H} {W : Stage F} {S : Products.Generic.Site W} {ρ σ : ∀ n, Sect (W.Y n) H} {δ ε m : ℝ} {g p : Products.Lat.Point} {R : ℕ} {x z D : ι → Deg H}

theorem IsOnto.eventually (h : IsOnto S g R σ δ) (pos : 0 < δ) : ∀ᶠ n in F.𝒰, ∀ (V : View S n) {b : Deg H}, Cvx (b - (σ n).e - F.deg g n).1 → Cvx (F.deg (ceiling S g R) n - b).1 →
    ∀ᶠ i : ℕ in atTop, (σ n).coker V.M (b + (V.o + V.T.deg (i, i))) ≤ 2 * (δ * V.w) * i ^ 2 := (h.miss.and h).mono fun n ⟨h, c, _⟩ V b x y => by
  have p : Cvx (b - (σ n).e).1 := convex_add x (F.convex_deg g n)
  have lim := (V.V.tendsto_rank (a := b) 1 (convex_add p c) (convex P).Convex.zero_mem).sub (V.V.tendsto_rank _ p c)
  rw [sub_add_cancel, show b + (1 : Sect (W.Y n) H).e = b from add_zero b] at lim
  filter_upwards [eventually_gt_atTop 0, lim.eventually_le_const ((h V x y).trans_lt (lt_two_mul_self (mul_pos pos V.pos)))] with i _ l
  rw [← sub_div, div_le_iff₀ (by positivity), Sect.rank_one, Sect.rank, add_right_comm, sub_add_cancel] at l
  exact (Sect.coker_eq _ (by abel)).trans_le l

theorem Short.isOnto [NeZero d] (h : Short S g m) (pos : 0 < R) : IsOnto S g R (fun _ => ⟨0, 0, zero_mem _⟩) ((d + 1) ^ (d * R) * m) :=
  .of_base pos (Eventually.mono h fun _ h => ⟨0, (convex P).Convex.zero_mem, by rw [sub_self]; exact (convex P).Convex.zero_mem, Nat.hyperfilter_le_atTop (h.mono fun _ h =>
    (Sect.coker_eq _ (add_zero _)).trans_le ((sub_le_self _ ENNReal.toReal_nonneg).trans ((Split.dim_top_quot_eq_row ..).trans_le (by rwa [add_zero]))))⟩)

variable (S g R σ x δ) in
def IsEdge : Prop := ∃ y s : ∀ n, Sect (W.Y n) H, IsOnto S g R s δ ∧ ∀ n, (y n).s ∈ Subring.center _ ∧ Cvx ((σ n).e - (s n).e).1 ∧
  ∃ pos : 0 ≤ x n, σ n * y n = ⟨x n, 1, (W.Y n).all.one pos⟩ * s n

theorem Cutter.isEdge {J} (C : Cutter W p D x J) (h : IsOnto S g R C.s δ) : IsEdge S C.τ δ g R x := ⟨_, _, h, fun n => ⟨C.central n, (C.part n).2, C.pos n, C.eq n⟩⟩

theorem IsEdge.mono (h : IsEdge S σ δ g R x) (l : δ ≤ ε) : IsEdge S σ ε g R x := h.imp fun _ => .imp fun _ => .imp_left (·.mono l)

theorem IsEdge.mul : IsEdge S ρ δ g R x → IsEdge S σ ε g R z → IsEdge S (ρ * σ) (δ + ε) g R (x + z) | ⟨y, s, a, p⟩, ⟨y', s', b, q⟩ => ⟨y * y', _, a.mul b, fun n => by
  obtain ⟨⟨c, cv, pos, e⟩, c', cv', pos', e'⟩ := And.intro (p n) (q n)
  refine ⟨Subring.mul_mem _ c c', convex_add cv cv' (by simp only [Pi.mul_apply, Sect.e_mul]; abel), add_nonneg pos pos', ?_⟩
  simp only [Pi.mul_apply]; rw [Commute.mul_mul_mul_comm (Sect.ext (add_comm ..) (Subring.mem_center_iff.1 c _)), e, e']
  exact (Commute.mul_mul_mul_comm (b := s n) (c := ⟨z n, 1, (W.Y n).all.one pos'⟩) (Sect.ext (add_comm ..) (Commute.one_right (s n).s)) ..).trans
    (congrArg (· * _) (Sect.ext rfl (one_mul (1 : (W.Y n).Ring))))⟩

theorem IsEdge.pow (h : IsEdge S σ δ g R x) : ∀ l : ℕ, IsEdge S (σ ^ l) (l * δ) g R (l • x)
  | 0 => by rw [zero_nsmul, pow_zero]; exact ⟨1, 1, by simpa using IsOnto.one, fun _ => ⟨one_mem _, by rw [sub_self]; exact (convex P).Convex.zero_mem, le_rfl, rfl⟩⟩
  | l + 1 => by simpa only [pow_succ, succ_nsmul, Nat.cast_succ, add_one_mul] using (h.pow l).mul h

theorem SplitsRowsNear.rk_act_sub_rk_act_le (h : SplitsRowsNear S (ρ * σ) p δ D) (edge : IsEdge S ρ δ g R x) (comm : Commute ρ σ) (pos : 0 < δ) {a} (near : F.Near p a) :
    ∀ᶠ n in F.𝒰, ∀ (V : View S n) (J : Face V.o (V.odd.ker (1 * σ n)) V.Z) (J₁ : Face V.o (V.odd.ker (1 * (ρ * σ) n)) V.Z), Cvx (a n - (ρ n).e - F.deg g n).1 →
      Cvx (F.deg (ceiling S g R) n - a n).1 →
      Mx.rk (J.inner.act (a n) (a n + (ρ n).e) fun _ => (ρ n).s) - Mx.rk (J₁.inner.act (a n) (a n + (ρ n).e) fun _ => (ρ n).s) ≤ 5 * (δ * V.w) := by
  obtain ⟨y, s, onto, all⟩ := edge
  filter_upwards [h.square near, onto.eventually pos, onto] with n square small ⟨cs, _⟩ V J J₁ lo hi
  obtain ⟨c, part, _, e⟩ := all n
  have cv : Cvx (ρ n).e.1 := convex_add part cs; have ca : Cvx (a n).1 := convex_add lo (convex_add cv (F.convex_deg g n) rfl)
  refine le_of_tendsto ((J.tendsto_sect _ ca cv).sub (J₁.tendsto_sect _ ca cv)) ?_
  filter_upwards [eventually_gt_atTop 0, square V ca, small V (convex_add lo part) hi] with i _ square small
  rw [← sub_div, div_le_iff₀ (by positivity), one_mul, one_mul]
  generalize a n + (V.o + V.T.deg (i, i)) = b at square small
  have key τ := abs_le.1 (V.odd.reach_ker (σ := ρ n) (s := s n) τ ⟨_, c⟩ ((one_mul _).symm.trans (congr(($e).s).symm.trans (Subring.mem_center_iff.1 c _))) b)
  have less := (Sect.rank_le (M := V.M) (σ n) ((ρ * σ) n * ρ n) 1 b).trans_eq (congrArg _ (add_zero b))
  replace comm : Commute (ρ n) (σ n) := congrFun comm n
  rw [show σ n * ((ρ * σ) n * ρ n) * 1 = (ρ * σ) n * (ρ * σ) n by simp only [Pi.mul_apply, _root_.mul_one, mul_assoc, comm.left_comm, comm.eq]] at less
  linarith [(comm.eq ▸ key (σ n)).2, (key ((ρ * σ) n)).1, show ((ρ * σ) n).rank V.M b = (ρ n * σ n).rank V.M b from rfl]

set_option maxHeartbeats 1600000 in
theorem exists_halves (d k : ℕ) [NeZero d] : ∃ C : ℕ, ∀ q ≥ C, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Products.Lat.Frame ι X H} {W : Stage F}
    {S : Products.Generic.Site W} {ρ σ δ θ D s g R x} {h w : rows F} {κ : twists F}, letI row n r := degree F n s + term n κ + value n r
    Commute ρ σ → 0 < δ → IsWide (tiny h) → twoFactorBound h = 0 → θ ∈ Set.Ioc 0 (1 / 2 : ℝ) → IsEdge S σ δ g R x → IsOnto S g R (fun _ => ⟨0, 0, zero_mem _⟩) (δ / θ) →
    (∀ n, Cvx (σ n).e.1 ∧ Cvx (degree F n s + term n κ - (σ n).e - F.deg g n).1 ∧ Cvx (θ • value n h - (σ n).e).1) → (2 * q + k) • twoFactorBound w ≤ D →
    (∀ i ≤ 2 * q + k, ∀ j ≤ 2 * q + k, letI y := s + point (i • h + j • w); SplitsRowsNear S (ρ * σ) y δ (fun _ => D) ∧ Parts S σ ρ y δ) →
    ∀ᶠ n in F.𝒰, ∀ (V : View S n) (Q : Face V.o (V.odd.ker (ρ n)) V.Z) (_ : Face V.o (V.odd.ker (ρ n * σ n)) V.Z) (_ : Face V.o (V.odd.rest (ρ n) (σ n)) V.Z)
      {E : (W.Y n).Sheaf H} [HasLengths E.M] (π : E.M ⟶ V.M), (∀ i ≤ 2 * q + k, ∀ j ≤ 2 * q + k, ∀ p ∈ [h, h + w], letI r := i • h + j • w
        IsRound Q.inner (degree F n (point p) + term n (tiny p)) (degree F n (s + point r) + term n (κ + tiny r)) (δ * V.w)) →
      IsPlain V.M → (∀ a, Function.Surjective (π.app a)) → Cvx (F.deg (ceiling S g R) n - ((k + 2) • value n h + (row n (q • (h + w)) - q • twoFactorBound w))).1 →
      Halves V.T (pre π (V.odd.ker (ρ n))) (pre π (V.odd.ker (ρ n * σ n))) (pre π (V.odd.rest (ρ n) (σ n))) (row n (q • (h + w)) - q • twoFactorBound w) (value n h) V.o (q • twoFactorBound w) (value n w) (x n)
        (2 * (C * (δ * V.w))) k := by
  obtain ⟨C, middle⟩ := exists_inner d
  refine ⟨C + 2, fun q large P ι _ X H F W S ρ σ δ θ D s g R x h w κ comm pos wide flat ratio ⟨y, t, onto, edge⟩ short deg le good => ?_⟩
  classical
  obtain ⟨q, rfl⟩ := exists_add_of_le (le_self_add.trans large)
  have low (ν : twists F) n : _ ∧ Cvx (degree F n s + term n (κ + ν) - (σ n).e).1 :=
    ⟨(deg n).1, convex_add (deg n).2.1 (convex_flat n g ν) (by rw [map_add, show degree F n g = F.deg g n from rfl]; abel)⟩
  have under (i : ℕ) {j} (l : j ≤ 2 * (C + q) + k) : twoFactorBound (i • h + j • w) ≤ D := by simpa [flat] using! (nsmul_le_nsmul_left w.2.1 l).trans le
  have next (i j l : ℕ) : i • h + j • w + l • (h + w) = (i + l) • h + (j + l) • w := by module
  have step (i j l : ℕ) : i • h + j • w + l • h = (i + l) • h + j • w := by module
  let r (i : ℕ) := (C + q + i) • h + (C + q) • w
  let a i n := degree F n (s + point (r i)) + term n (κ + tiny (r i))
  filter_upwards [eventually_halved (Γ := Iic k) (a := a) fun j m => ⟨good (C + q + j) (by have := mem_Iic.1 m; omega) (C + q) (by omega), near_tiny (κ + tiny (r j)).2.1 _⟩,
    (Set.finite_Iic (k, k)).eventually_all.2 fun i ⟨(x : i.1 ≤ k), (y : i.2 ≤ k)⟩ => middle (p := h + w) (b := (q + i.1) • h + (q + i.2) • w) comm pos
      (fun n => (wide n).add (convex_term n (tiny w))) (add_zero κ ▸ low 0) (next .. ▸ under _ (by omega)) fun j l => by rw [next]; exact good _ (by omega) _ (by omega),
    (Set.finite_Iic k).eventually_all.2 fun i (x : i ≤ k) => middle (p := h) (b := (q + i) • h + (C + q) • w) comm pos wide (add_zero κ ▸ low 0) (step .. ▸ under _ (by omega))
      fun j l => by rw [step]; exact good _ (by omega) _ (by omega), onto.eventually pos, onto, short.eventually (div_pos pos ratio.1)]
    with n halved inner outer small ⟨ct, _⟩ short V Q J Z E _ π even plain surj top
  obtain ⟨⟨central, part, x0, rel⟩, cσ, above, narrow⟩ := And.intro (edge n) (deg n)
  have p := mul_pos pos V.pos; have := plain.space; have := E.plain.space
  have ray (i : ℕ) : i • value n h + a 0 n = a i n := by rw [value_eq, flat]; simp only [a, r, map_add, map_nsmul]; module
  have start : degree F n s + term n κ + value n ((C + q) • (h + w)) = a 0 n + (C + q) • twoFactorBound w := by
    rw [value_eq]; simp only [a, r, map_add, map_nsmul, flat]; module
  rw [start, add_sub_cancel_right] at top ⊢
  have lo i (u : ℕ) : Cvx (a i n + u • (t n).e - (t n).e - F.deg g n).1 := convex_add (convex_add above part rfl)
    (convex_add (convex_flat n (point (r i)) (tiny (r i))) (convex_nsmul ct u) rfl) (by simp only [a, map_add]; abel)
  have hi {i u : ℕ} (l : i ≤ k) (o : u * θ ≤ 2) : Cvx (F.deg (ceiling S g R) n - (a i n + u • (t n).e)).1 := convex_add (convex_add top (convex_nsmul (convex_add narrow part rfl) u) rfl)
    (convex_smul (t := k + 2 - i - u * θ) (convex_value n h) (by linarith [show (i : ℝ) ≤ k from mod_cast l])) (by rw [← ray i]; module)
  have cv i : Cvx (a i n).1 := convex_flat n _ _
  have one : C * (δ * V.w) ≤ ↑(C + 2) * (δ * V.w) := by gcongr; omega
  have two : 2 * (δ * V.w) ≤ ↑(C + 2) * (δ * V.w) := by gcongr; simp
  have often {i u : ℕ} (l : i ≤ k) (o : u * θ ≤ 2) : Often V.T (a i n + u • (t n).e) V.o (↑(C + 2) * (δ * V.w)) fun a => dim V.M a - reach V.M (a - (t n).e) a (t n).s :=
    ((small V (lo i u) (hi l o)).mono fun _ l => by dsimp only; rw [← (t n).coker_eq (sub_add_cancel ..), add_assoc _ V.o]; grw [l, two]).frequently
  rw [← add_zero (a 0 n)]
  refine Fibres.Finer.FibreRefinement.halves (r := t n) (s := t n) (δ := θ) π surj ((halved V cσ fun j _ => convex_add (low (tiny (r j)) n).2 (F.convex_deg (point (r j)) n)
    (by simp only [a, map_add]; simp only [degree, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; abel)).mono (by linarith)) J Z (V.odd.ker_le.trans_eq (congrArg _ (congrFun comm n).symm)) (by positivity) ?_
    ⟨nsmul_nonneg w.2.1 _, (nsmul_le_nsmul_left w.2.1 (by omega)).trans le⟩ ⟨ratio.1, by linarith [ratio.2]⟩ (fun U m a => FormsAsCovers.Summit.Products.fg_comap _ ?_)
    ⟨⟨_, central⟩, (one_mul _).symm.trans (congr(($rel).s).symm.trans (Subring.mem_center_iff.1 central _))⟩ x0 central rel (fun i j m => ?_) fun i m => ?_
  · simp only [List.forall_mem_cons]
    exact ⟨convex_value .., convex_value .., cv 0, start ▸ (convex_flat ..).add (convex_value ..), (convex P).Convex.zero_mem, cσ, ct,
      convex_add (convex_nsmul narrow 2) (convex_smul (t := 1 - 2 * θ) (convex_value n h) (by linarith [ratio.2])), convex_add narrow part, nofun⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    obtain rfl | rfl | rfl | rfl | rfl := m
    exacts [V.odd.fg_ker .., V.odd.fg_ker .., V.odd.fg_rest .., Module.Finite.fg_top.map _, Module.Finite.fg_top.map _]
  · rw [mem_Icc] at m
    convert ((inner (i + j, j) ⟨by dsimp; omega, by dsimp; omega⟩ V Q fun _ _ => by rw [next]; exact even _ (by dsimp; omega) _ (by dsimp; omega) _ (by simp)).1 J).mono one using 1
    · exact (map_add ..).symm
    rw [add_zero, ← start]; simp only [map_add, map_nsmul, map_zero]; module
  replace m := (mem_Icc.1 m).2
  simp only [add_zero, add_right_comm _ (_ • (t n).e), ray]
  refine ⟨mem_image_of_mem _ (mem_Iic.2 m), ?_, by simpa using often (u := 0) m (by simp), fun j l => ⟨?_, often m (by push_cast; linarith [ratio.2])⟩⟩
  · convert ((outer i m V Q fun _ _ => by rw [step]; exact even _ (by omega) _ (by omega) _ (by simp)).2 Z).mono one using 1
    · rw [flat, sub_zero]
    rw [value_eq]; simp only [a, r, map_add, map_nsmul]; module
  refine le_of_tendsto (Z.tendsto_row (a := a i n + j • (t n).e) ((cv i).add (convex_nsmul ct j))) ?_
  filter_upwards [eventually_gt_atTop 0, short V (convex_add (lo i j) ct) (hi (u := j) m (by linarith))] with i _ l
  rw [div_le_iff₀ (by positivity), add_assoc _ V.o]
  refine le_trans (Products.Rough.ex_mono le_rfl ?_) (l.trans (by grw [← two]; exacts [le_of_eq (by ring), ratio.1.le]))
  rw [mul, show ∀ g : Deg H, (W.Y n).all.of g 0 = 0 from fun g => by simpa using (W.Y n).all.of_add (g := g) (zero_mem _) (zero_mem _)]; simp

end FormsAsCovers.Summit.Prime.Interior
