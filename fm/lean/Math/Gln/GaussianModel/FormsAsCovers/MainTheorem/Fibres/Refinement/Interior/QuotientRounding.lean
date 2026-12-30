import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ThickRoundings
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.SmallSection

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Filter Topology Products Products.Rough Finset
open Grand.Limit (Divisors IsConvex)
open Transport (Dom IsAmple cost cost_twist_constant_pos)
open Language.Thick (coh)
open Prime.Split (len_sq rank_sq)
open scoped NNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [NeZero d] {K : Type} [OpField K] [Algebra ℚ K]
  {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {U : GradedSubmodules M} {a b g l o w : Deg H} {μ η : ℝ} {ν : ℝ → ℝ}

omit [NeZero d] [Algebra ℚ K] in
theorem len_le_reached (s) (e : a + g = b) : len ((Prime.Split.sq ⊤ U).obj b) ≤ RamanujanBound.rank ((Prime.Split.sq ⊤ U).act a b (Y.all.of g s)) + ex ⊤ (reached U g s b) := by
  obtain rfl := eq_sub_of_add_eq e
  rw [len_sq, rank_sq (by simpa using Tests.Filtration.of_mem (F := Y.all) g s), show (⊤ : GradedSubmodules M).1 (b - g) = ⊤ from rfl, Submodule.map_top, ex_eq' (LinearMap.range _)]
  rw [show (⊤ : GradedSubmodules M).1 b = ⊤ from rfl, reached, ex_of_le le_top, ex_of_le le_top]; linarith only

variable (l μ ν) in
structure HasSmallUnitLoss (Q : (Y.all.axes H).Mod Kᵐᵒᵖ) : Prop where
  size : Transport.size l Q ≤ μ
  loss {s g} {δ : ℝ} : s ∈ Transport.injective Y H → s ∈ Y.all.deg H g → 0 ≤ δ → δ ≤ 1 → Dom (Y.all.rich H) (δ • l) g → Transport.loss l g s Q ≤ ν δ * μ

def smallUnitLossConstantCost (d : ℕ) [NeZero d] : ℝ := (d + 1) * cost d d + cost d 1

theorem HasSmallUnitLoss.under {Q : (Y.all.axes H).Mod Kᵐᵒᵖ} (k : HasSmallUnitLoss a μ ν Q) (le : ∀ δ, δ ≤ ν δ) (low : l ∈ (Y.all.rich H).nef) (high : a - l ∈ (Y.all.rich H).nef) :
    (Strong.thicks Y H).Under l (ν · * (smallUnitLossConstantCost d * μ)) Q := fun θ ⟨p, one⟩ => by
  have nef : a ∈ (Y.all.rich H).nef := by simpa using add_mem high low
  have dom := Transport.Dom.of_nef low high; have μ0 := (Transport.size_nonneg ..).trans k.size; have := cost_twist_constant_pos d d; have := cost_twist_constant_pos d 1; have := p.trans (le θ)
  grw [Robustness.Ranks.Kind.gauge, Transport.thin_le_of (U := Transport.injective Y H) (g := θ • l) (by positivity : 0 ≤ (d + 1) * (cost d d * (ν θ * μ))) fun s m deg =>
    (sum_le_card_nsmul _ _ (cost d d * (ν θ * μ)) fun n i => ?_).trans_eq (by simp), Transport.size_le nef (dom.congr (one_smul ℝ a).symm rfl), k.size]
  · unfold smallUnitLossConstantCost; linarith [mul_le_mul_of_nonneg_right (le θ) (by positivity : 0 ≤ cost d 1 * μ)]
  grw [(Transport.hasSum_lossAt ..).tsum_eq, Transport.cost_lossAt_le_const_mul_loss (K := d) nef ((dom_smul dom (c := n) (a := d) (by simpa using mem_range_succ_iff.1 i)).congr rfl (Nat.cast_smul_eq_nsmul ..)),
    k.loss m deg p one (dom_smul dom (abs_of_nonneg p).le)]

variable (U l o) in
def Misses (N : ℕ) (g : Deg H) (s : Y.Ring) (δ ρ x : ℝ) : Prop := ∀ n ∈ Icc 1 N, ∀ j : ℕ, j * δ ≤ 1 →
  ex ⊤ (U.1 (n • l + j • g + o)) ≤ ρ ∧ ex ⊤ (reached U g s (n • l + j • g + g + o)) ≤ x

theorem inv_comm {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [BigLength R]
    {Z V W : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)} (u : Z ⟶ V) (v : Z ⟶ W) {a b} (_ : IsIso (u.app a)) (_ : IsIso (u.app b)) (s) :
    V.act a b s ≫ inv (u.app b) ≫ v.app b = (inv (u.app a) ≫ v.app a) ≫ W.act a b s := by simp [← cancel_epi (u.app a), ← u.comm_assoc]

set_option maxHeartbeats 1200000 in
theorem eventually_rounding_loss_le (d k : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ {P K : Type} [Divisors P] [OpField K] [Algebra ℚ K] {X : Summit.Model P d} {Y : X.Over} {H}
    {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] (U : GradedSubmodules M) (𝔸) [Transport.Same (Y.all.axes H) 𝔸] {l o W μ η ν n}, 𝔸.h = l → IsAmple (Y.all.rich H) l →
    IsConvex o.1 → IsConvex (n • l - o).1 → HasModulus l μ ν M (N + n) → (∀ δ, δ ≤ ν δ) → (∀ c ∈ W, IsConvex c.1 ∧ IsConvex (k • l - c).1) →
    (∀ c ∈ insert l W, ∀ n ≤ N, Robustness.Ranks.koszulHomologyLength₃ 𝔸 (Prime.Split.sq ⊤ U) (c + n • l + o) ≤ η) →
    ∃ Q, Rounds W ((Prime.Split.sq ⊤ U).twist o) Q (N * η) ∧ HasSmallUnitLoss l (N * μ) ν Q ∧ ∀ ⦃g s δ ρ x⦄, 0 ≤ δ → δ ≤ 1 → Dom (Y.all.rich H) (δ • l) g → Misses U l o N g s δ ρ x →
      Transport.loss l g (Y.all.of g s) Q ≤ N * (x + δ * ρ) := by
  obtain ⟨C, bare, C0⟩ := ((Robustness.Ranks.exists_bare d k).and (eventually_gt_atTop 0)).exists
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [eventually_ge_atTop C, large C, large (2 * C)] with N l₀ l₁ l₂ P K _ _ _ X Y H M _ U 𝔸 same l o W μ η ν n e am start top thin le sub flaws
  have key (c g s) : len (((Prime.Split.sq ⊤ U).twist o).obj c) = ex ⊤ (U.1 (c + o)) ∧ len (((Prime.Split.sq ⊤ U).twist o).obj (c + g)) ≤
    RamanujanBound.rank (((Prime.Split.sq ⊤ U).twist o).act c (c + g) (Y.all.of g s)) + ex ⊤ (reached U g s (c + g + o)) := ⟨len_sq, len_le_reached s (add_right_comm ..)⟩
  simp only [← Robustness.Hodge.koszulHomologyLength_twist (g := o)] at flaws
  generalize (Prime.Split.sq ⊤ U).twist o = V at key flaws ⊢
  obtain ⟨Q, q⟩ := @bare ⟨⟨Y.all.rich H, ⟨Kᵐᵒᵖ⟩⟩, Transport.Frame.moves Y H, l, am, ⟨∅, ∅, ∅⟩⟩ 𝔸 same e V
  obtain ⟨Z, u, v, near⟩ := q.near
  have nef := am.nef; have η0 := Robustness.Ranks.koszulHomologyLength_nonneg₂.trans (flaws l (.inl rfl) 0 (by omega))
  have all (c : W) := (near c.1 (sub c c.2).1 (sub c c.2).2).imp_right
    (· η fun n _ => ⟨(congrArg (Robustness.Ranks.koszulHomologyLength₃ 𝔸 V) (succ_nsmul' l n)).trans_le (flaws l (.inl rfl) n (by omega)), flaws c (.inr c.2) n (by omega)⟩)
  have iso (c) := (all c).1
  have row {c} (m : c - l ∈ (Y.all.rich H).nef ∧ N • l - c ∈ (Y.all.rich H).nef) := thin (c + o) (Lat.conv (Divisors.add_mem m.1 start) (add_sub_right_comm ..))
    (Lat.conv (Divisors.add_mem m.2 top) (by ext; simp; ring))
  have size {c} (m) : len (V.obj c) ≤ μ := (key c 0 0).1.trans_le ((ex_mono le_rfl bot_le).trans (row m).1)
  have bound (n) (m : n ∈ Icc 1 C) : len (V.obj (n • l)) ≤ μ :=
    size ⟨by simpa using Robustness.Ranks.nef_sub nef (mem_Icc.1 m).1, Robustness.Ranks.nef_sub nef ((mem_Icc.1 m).2.trans l₀)⟩
  have μ0 := (len_nonneg _).trans (bound 1 (mem_Icc.2 (by omega)))
  have loss {g s} {δ ρ x : ℝ} (a : 0 ≤ δ) (b : δ ≤ 1) (x0 : 0 ≤ x) (dom : Dom (Y.all.rich H) (δ • l) g) (ray : ∀ n ∈ Icc 1 C, len (V.obj (n • l)) ≤ ρ)
      (k : ∀ n j : ℕ, n + 3 ≤ C → j * δ ≤ 1 → letI c := (n + 2) • l + j • g
        len (V.obj c) ≤ ρ ∧ ((j + 1 : ℕ) * δ ≤ 1 → len (V.obj (c + g)) ≤ RamanujanBound.rank (V.act c (c + g) s) + x)) : Transport.loss (𝔸 := Y.all.axes H) l g s Q ≤ C * (x + δ * ρ) :=
    q.loss_ray s (fun _ => 0) a b x0 dom ray fun n j m => ⟨fun b => ⟨le_rfl, (add_zero _).trans_le (k n j m b).1⟩,
      fun b => add_le_add ((k n j m (by push_cast at b; linarith only [a, b])).2 b) le_rfl⟩
  refine ⟨Q, ⟨⟨fun c => inv (u.app c.1) ≫ v.app c.1, fun a b s _ => ?_, fun c => ?_⟩, fun c m => ?_⟩, ⟨(q.size_ray bound).trans (by gcongr), fun {s g δ} m deg x y dom => ?_⟩,
    fun g s δ ρ x a b dom k => ?_⟩
  · exact inv_comm u v (iso a) (iso b) s
  · grw [isoError_comp_le, isoError_of_isIso (inv _), ← l₁, zero_add]; exact le_of_add_le_of_nonneg_left (all c).2 (Transport.Frame.irreg_nonneg ..)
  · grw [← l₁]; exacts [le_of_add_le_of_nonneg_right (all ⟨c, m⟩).2 (isoError_nonneg _)]
  · obtain ⟨h, t, sec, unit, rfl⟩ := m
    obtain rfl : h = g := DirectSum.degree_eq_of_mem_mem (Y.all.deg H) (Tests.Filtration.of_mem ..) deg fun z =>
      unit.ne_zero (by simpa [Tests.Filtration.value_of sec] using congrArg Y.all.value z)
    have mem {n j : ℕ} (a : n + 3 ≤ C) (b : j * δ ≤ 1) : (n + 2) • l + j • h - l ∈ (Y.all.rich H).nef ∧ N • l - ((n + 2) • l + j • h) ∈ (Y.all.rich H).nef :=
      have k := Robustness.Ranks.dom_nsmul nef dom b
      ⟨Set.mem_of_eq_of_mem (by module) (add_mem (nsmul_mem nef n) k.1), Set.mem_of_eq_of_mem (by module) (add_mem (Robustness.Ranks.nef_sub nef (a.trans l₀)) k.2)⟩
    have := x.trans (le δ)
    grw [loss x y (mul_nonneg this μ0) dom bound fun n j a b => ⟨size (mem a b), fun b => (key ..).2.trans (add_le_add le_rfl ((ex_mono le_rfl (sup_le_sup_left bot_le _)).trans
      (((row (by rw [add_assoc, ← succ_nsmul]; exact mem a b)).2 δ x).mono dom.2 t sec unit)))⟩, ← l₂]
    linarith only [mul_le_mul_of_nonneg_right (le δ) (mul_nonneg C.cast_nonneg μ0)]
  obtain ⟨ρ0, x0⟩ := (k 1 (mem_Icc.2 (by omega)) 0 (by simp)).imp (ex_nonneg ..).trans (ex_nonneg ..).trans
  replace k (n) (m : 1 ≤ n ∧ n ≤ N) (j b) := (k n (mem_Icc.2 m) j b).imp (key _ g s).1.trans_le fun l => (key (n • _ + j • g) g s).2.trans (add_le_add le_rfl l)
  grw [loss a b x0 dom (fun n m => by simpa only [zero_smul, add_zero] using (k n ((mem_Icc.1 m).imp_right (·.trans l₀)) 0 (by simp)).1)
    fun n j m b => (k (n + 2) (by omega) j b).imp_right fun x _ => x, l₁]

theorem _root_.FormsAsCovers.Summit.Fibres.Finer.Rounds.isNear {W V ω L} {Q : (Y.all.axes H).Mod Kᵐᵒᵖ} (k : Rounds W V Q η) (rows : ∀ n ∈ Icc 1 L, n • l ∈ W) (under : (Strong.thicks Y H).Under l ω Q)
    (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) : Summit.Generic.IsNear (Strong.thicks Y H) l L V Q η :=
  ⟨⟨squeeze_zero' (.of_forall fun _ => Transport.thin_nonneg ..) (mem_of_superset (Ioc_mem_nhdsGT one_pos) fun θ m =>
    le_of_add_le_of_nonneg_left (under θ ⟨m.1.le, m.2⟩) (mul_nonneg m.1.le (Transport.size_nonneg ..))) lim, fun _ m => m.elim, fun _ m => m.elim⟩,
    (k.1.mono (by rintro _ ⟨n, m, rfl | ⟨_, ⟨⟩, _⟩⟩; exact rows n m) le_rfl).span_of_nearIso_on_window fun _ => ⟨fun _ m => m.elim, fun _ m => m.elim⟩, fun n m => k.2 _ (rows n m)⟩

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
