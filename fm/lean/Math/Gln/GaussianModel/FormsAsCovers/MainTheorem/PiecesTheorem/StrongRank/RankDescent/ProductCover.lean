import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Restriction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.RankFromLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.AlmostRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.AlmostRegularity

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound RamanujanBound.Axes Filter Topology Tests.Filtration Robustness Robustness.Link Finset
open GaussianFoundations.Laurent (UltraPower)
open GenericFibreTheory.Rational (toQuot)
open Summit.Model (dim)
open Summit.Model.Over (IsOver Kernels mem_step)
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths)
open Transport (IsAmple)
open Diagonal.PartialClassEmbedding (ground groundMap ground_mem)
open Robustness.Values (Bed Hall)
open Robustness.Covers (Cvx)

variable {P : Type} [Divisors P] {d k N : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a h : Deg H} {M F : Y.Mod H} {ε η m r c : ℝ}

theorem exists_root (Γ : Bed H (copier Y)) {ι} (of : Γ.R.IsRowMatrixModel M ι) : ∃ (Δ : Bed H (rooted Y)) (ι : _), Δ.R.IsRowMatrixModel ((groundMap Y H).res M) ι ∧
    ∀ a, Δ.R.dim a = Γ.R.dim a ∧ ∀ ⦃v ω⦄, Hall Γ.R a v ω → Hall Δ.R a v ω := by
  let R : Weak.Rows Y.C Γ.G Γ.n X.self.all.sec := ⟨fun a b s => Γ.R.act a b (ground Y s), fun m n => by rw [map_add, Γ.R.add (ground_mem Y m) (ground_mem Y n)],
    fun g m n => by rw [map_mul, Γ.R.mul g (ground_mem Y m) (ground_mem Y n)], fun _ => Γ.R.off _, X.self.all.one_mem_sub⟩
  have one a : R.act a a 1 = Γ.R.act a a 1 := congrArg (Γ.R.act a a) (ground Y).map_one
  have hall a ⦃v ω⦄ (h : Hall Γ.R a v ω) : Hall R a v ω := ⟨fun s m u => by rw [Weak.Rows.dim, one]; exact h.unit _ (ground_mem Y m) (u.map _), h.large.mono fun _ h ι _ s fixed Ξ Z Λ ρ m p l => by
    replace fixed := fixed.spread (Z := X.self) (Y := Y) Y.change fun _ => rfl
    have := h (s := (ground Y <| s ·)) fixed Ξ (ground_mem Y <| m ·) p l
    simp only [Diagonal.PartialClassEmbedding.fn_ground] at this
    rwa [one, ← (rooted Y).change.excess _ (Set.finite_range _) Λ p, ← Set.range_comp]⟩
  refine ⟨⟨R, fun g m => (congrArg _ (funext fun _ => map_smul (UltraPower.map _ Y.change.hom) g _)).trans (Γ.smul g (ground_mem Y m)), fun a c => ?_,
    fun a g ω p => (Γ.hall g ω p).imp fun _ => .imp_right fun k x i θ j => hall _ (k x i θ j), Γ.good⟩, ι,
    ⟨fun g => (one _).symm ▸ of.shows g, fun p q m v => (of.comm p q (ground_mem Y m) v).trans congr(ι _ ($(((groundMap Y H).res_act M m).symm) v))⟩, fun a => ⟨congrArg Mx.rk (one a), hall a⟩⟩
  refine .trans (congrArg (Γ.R.act a a) (funext fun n => (eachTerm Y.change).const (c n))) ((Γ.const a _).trans ?_)
  exact congrArg₂ (Grand.Variety.ev · • ·) (UltraPower.map_mk (eachTerm Y.change).j c).symm (one a).symm

theorem kos_eq {K : Type} [GaussianFoundations.Laurent.OpField K] {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] (𝔸 : Axes (Y.all.deg H) d) (a) :
    kos Rk M 𝔸.cen 𝔸.h a = .ofReal (Products.Rough.submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) a) := by
  rw [Products.Rough.submoduleKoszulLength, show Products.Rough.chains 𝔸.h (⊤ : Products.GradedSubmodules M) 0 a = ⊤ from eq_top_iff.2 fun _ _ _ _ => by simp only [zero_le, ↓reduceIte]; trivial,
    Products.Rough.homol_eq (U := ⊤) (fun _ => by exact Summit.Model.koszul_koszul ..) fun _ _ => trivial, top_inf_eq, Submodule.map_top]
  exact (ENNReal.ofReal_toReal (Rk.ne_top _ _)).symm

structure IsFree (F : Y.Mod H) (h : Deg H) (r c : ℝ) : Prop where
  pos : 0 ≤ r
  mem : c ∈ Set.Icc 1 (d + 2 : ℝ)
  space (a : Deg H) : IsLat Y.C (F.obj a)
  rows (a : Deg H) : IsOver F a ∧ tame F a = ⊤
  size {a : Deg H} : Cvx a → dim F a = r * X.vol (a + c • h).1
  kernels (a v : Deg H) : Kernels F a v 0

namespace IsFree

variable (f : IsFree F h r c) (cv : Cvx h)
include f cv

theorem dim_le {x : ℝ} (p : 0 ≤ x) (low : Cvx a) (high : Cvx (x • h - a)) : dim F a ≤ (x + (d + 2)) ^ d * (r * X.vol h) := by
  rw [f.size low, mul_left_comm, ← X.vol_smul cv (by positivity)]
  exact mul_le_mul_of_nonneg_left (Robustness.Covers.vol_le X (b := (x + (d + 2)) • h) (low.add (cv.smul (zero_le_one.trans f.mem.1))) (high.add (cv.smul (sub_nonneg.2 f.mem.2))).congr) f.pos

theorem exists_modulus (K : ℝ) : ∃ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ HasModulus F h K ω := by
  refine ⟨fun θ => (|(1 + θ) ^ d - 1| + θ) * ((|K| + (d + 2)) ^ d * (r * X.vol h)), (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds,
    fun a v low high θ ⟨z, _⟩ k l => ?_⟩
  have le := f.dim_le cv (abs_nonneg K) low (high.add (cv.smul (sub_nonneg.2 (le_abs_self K)))).congr
  have pos := Summit.Model.dim_nonneg (M := F) (a := a)
  have : dim F (a + v) ≤ (1 + θ) ^ d * dim F a := by
    have c0 := cv.smul (zero_le_one.trans f.mem.1)
    rw [f.size low, f.size (low.add k), mul_left_comm, ← X.vol_smul (low.add c0) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Robustness.Covers.vol_le X (b := (1 + θ) • (a + c • h)) ((low.add k).add c0) (l.add ((low.add (cv.smul (sub_nonneg.2 f.mem.1))).smul z.le)).congr) f.pos
  beta_reduce
  exact ⟨(f.kernels a v).mono (mul_nonneg (by positivity) (pos.trans le)), by grw [← le, ← le_abs_self]; nlinarith, by grw [← le, ← abs_nonneg, zero_add]⟩

end IsFree

structure IsReady (M : Y.Mod H) (h : Deg H) (D : Set (P → ℝ)) (K : ℕ) (η m B : ℝ) : Prop where
  cover : ∃ (F : _) (π : F ⟶ M) (r c : _), IsFree F h r c ∧ r * X.vol h = B ∧ ∀ a, Function.Surjective (π.app a)
  rows : ∃ y : Fin (d + 1) → Subring.center Y.Ring, (∀ i, (y i).1 ∈ Y.all.sec h) ∧ ∀ i ∈ Icc 1 K, rowKoszulLength M y h (i • h) ≤ .ofReal η ∧ dim M (i • h) ≤ m
  kills ⦃g : Deg H⦄ : g.1 ∈ D → ∀ i ∈ Icc 1 K, Summit.Model.Over.mul M (i • h) (i • h + g) 1 = 0

theorem IsReady.plain {D K B} : IsReady M h D K η m B → ∀ a, IsOver M a ∧ tame M a = ⊤ := fun ⟨⟨_, π, _, _, f, _, s⟩, _, _⟩ a =>
  ⟨(f.rows a).1.quot π (Rk.eq_zero fun v _ => s a v), tame_of_onto π (f.rows a).2 (s a)⟩

def zeroSlices (D : Set (P × ℝ → ℝ)) : Set (P → ℝ) := (fun z p => z (p, 0)) '' D

set_option maxHeartbeats 1600000 in
theorem exists_covers (d : ℕ) : ∃ n : ℕ, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H H'} {h : Deg H} {p : Deg H'} {N K J : ℕ} {ε η m B D} (s : SmallSlopeLinePolarisation h p N ε) (T : ShiftRepresentation Y)
    {M : Y.Mod H} [HasLengths M], 2 * J + n < K → K ≤ N → 0 ≤ η → 0 ≤ ε * m → IsAmple (X.line.self.all.rich H') p → Transport.AreSmall X.line.self D ((J : ℝ)⁻¹ • p) →
    IsReady M h (zeroSlices D) K η m B → ∃ Γ : Bed H' (rooted Y.line), Values.Covers Γ D p J (n * (η + ε * m)) (Values.spaces ((lined (s.toCircleProduct T)).obj M)) ∧
      ∀ x ∈ Set.Icc (1 : ℝ) J, Γ.R.dim (x • p) ≤ (J + (d + 2)) ^ d * B ∧ ∀ θ ≥ (0 : ℝ), ∀ ω ≥ 0, Hall Γ.R (x • p) (θ • p) ω := by
  refine (exists_koszulLength_times_le (d + 1) (d + 1)).imp fun n reg P _ X Y H H' h p N K J ε η m B D s T M _ low high η0 ε0 am small ready => ?_
  obtain ⟨F, π, r, c, f, rfl, onto⟩ := ready.cover
  have := f.space
  have _ : HasLengths F := fun a => ⟨(f.rows a).1.finite⟩
  have mid := (s.mid_eq T).1
  have cv : Cvx h := mid ▸ Summit.Line.isConvex_middle s.nef
  obtain ⟨Γ₀, _, -, of, bed⟩ := exists_freeCoverSubspace_of_convex_rows (Y := Y.line) (M := (s.toCircleProduct T).times F) am (fun K => let ⟨ω, lim, k⟩ := f.exists_modulus cv K
    ⟨_, by simpa using lim.const_mul 2, HasModulus.times (ω := ω) _ (mid.symm ▸ k) (fun a _ => f.rows a)
      ((le_mul_of_one_le_left (breadth_nonneg s.nef) (Nat.one_le_cast.2 (by omega))).trans s.short)⟩) fun a _ => ((s.toCircleProduct T).isOver_times (f.rows _).1 (f.rows _).2).2
  obtain ⟨Γ, ι, of, root⟩ := exists_root Γ₀ of
  obtain ⟨u, null⟩ := Exact.exists_points (N := (lined (s.toCircleProduct T)).obj M) (Iso.refl (Values.spaces _))
  refine ⟨Γ, ⟨⟨_, ι, (lined _).map π ≫ u, of, fun i _ => ?_⟩, ?_, small, fun g k i l => ?_⟩, fun x ⟨one, l⟩ => ?_⟩
  · refine (Rk.anti_right (Y' := (u.app (i • p)).hom.range) ?_).trans ((le_add_self.trans_eq (null _)).trans bot_le)
    rintro _ ⟨v, rfl⟩; exact ((s.toCircleProduct T).map_onto π (f.rows _).2 (onto _) v).imp fun _ => congrArg (u.app _)
  · obtain ⟨y, chart, old⟩ := Diagonal.PartialClassEmbedding.exists_ground Y.line s.nef
    choose _ z mem e using old
    obtain ⟨x, deg, good⟩ := ready.rows
    let w i : Subring.center X.line.self.Ring := ⟨z i, Subring.mem_center_iff.2 fun t => (UltraPower.map _ Y.line.change.hom).injective.comp_left (by
      change ground Y.line _ = ground Y.line _; rw [map_mul, map_mul, e, Subring.mem_center_iff.1 (y i).2])⟩
    refine ⟨Values.axesOf am w, rfl, fun i ⟨a, b⟩ => (Values.flaw_spaces_le_flaw_top ..).trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_)⟩
    rw [← kos_eq, ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast, ENNReal.ofReal_add η0 ε0]
    refine le_of_eq_of_le ?_ (reg s T high ready.plain deg (Products.Spans.divides_of_isChart _ chart) good i a (by omega))
    refine congrArg (fun D : Module.End _ _ => Rk D.ker D.range) (LinearMap.ext fun v => funext fun U =>
      (Products.Whole.diff_apply ..).trans (.trans (sum_congr rfl fun j o => congrArg _ ?_) (Products.Whole.diff_apply (M := (s.toCircleProduct T).times M) ..).symm))
    have key {a b} (k : b - a = p) : ((lined (s.toCircleProduct T)).obj M).act a b (X.line.self.all.of p (z j)) = ((s.toCircleProduct T).times M).act a b (Y.line.all.of p (y j)) := by
      have := (groundMap Y.line H').res_act (a := a) (b := b) ((s.toCircleProduct T).times M) (k.symm ▸ mem j)
      rw [← map_sub, k] at this; rwa [← e]
    exact congr($(key (a := i • p + #(U.erase j) • p) (b := i • p + #U • p) (by rw [← card_erase_add_one o]; module)) (v (U.erase j)))
  · have pos : 0 ≤ (i • p + g - i • p).1 := by simpa using (small _ k).1
    have zero : Summit.Model.Over.mul M ((s.toCircleProduct T).mid (i • p)) ((s.toCircleProduct T).mid (i • p + g)) 1 = 0 := by
      rw [map_add, map_nsmul, mid]; exact ready.kills ⟨_, k, rfl⟩ i (mem_Icc.2 ⟨l.1, l.2.trans (by omega)⟩)
    refine ObjectProperty.hom_ext _ ((congrArg (toQuot _).map (?_ : ((lined (s.toCircleProduct T)).obj M).act _ _ _ = 0)).trans (Functor.map_zero ..))
    refine (congrArg (_ ∘ (X.line.self.all.of · 1)) (add_sub_cancel_left (i • p) g).symm).trans (((groundMap Y.line H').res_act _ (X.line.self.all.one pos)).trans ?_)
    refine ModuleCat.hom_ext (LinearMap.ext fun v => (s.toCircleProduct T).incl_injective ?_)
    exact ((s.toCircleProduct T).incl_mul (ground_mem Y.line (X.line.self.all.one pos)) (Y.all.one fun _ => pos _) (by simp only [map_one]) v).trans congr($zero _)
  have x0 := one_pos.trans_le one
  obtain ⟨size, hall⟩ := bed (show Weak.ample H' (x • p) from am.smul x0)
  refine ⟨?_, fun θ z ω k => (root _).2 (hall (s.nef.smul z) (kernels_turn.2 ((s.toCircleProduct T).kernels_long (f.rows _).1.finite (s.nef.smul z) ((f.kernels _ _).mono k))))⟩
  rw [(root _).1, size, dim_turn, PolarisedCircleProduct.dim_long _ (f.rows _).1 (f.rows _).2, map_smul (s.toCircleProduct T).mid, mid]
  exact (mul_le_of_le_one_left Summit.Model.dim_nonneg width_mem.2).trans (f.dim_le cv J.cast_nonneg (cv.smul x0.le) (cv.smul (sub_nonneg.2 l)).congr)

end FormsAsCovers.Summit.Prime.StrongRankDescent
