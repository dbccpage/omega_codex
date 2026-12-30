import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.RelationInLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.BaseChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.AlmostIsomorphisms

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.RegularPairs
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt)
open scoped ENNReal NNReal
open Covers (Cvx Respects Ultra total next)
open Diagonal.PartialClassEmbedding (groundFn)

variable {P V : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b p e : Deg H} {θ δ : ℝ}

theorem respects_comap {M N : Y.Mod H} (i : M ⟶ N) {R f} (h : Respects p R θ δ a b f) : Respects p (fun a => (R a).comap (i.app a).hom) θ δ a b f := fun e σ q k => by
  refine (Rk.mono_left ?_).trans ((Rk.comap_le (i.app b).hom ..).trans (h k))
  rintro _ ⟨v, m, rfl⟩
  exact ⟨i.app _ v, (congrArg (· ∈ R a) (map_mul_apply i v)).mp m, (map_mul_apply i ..).symm⟩

section
variable {M N : Bool → Y.Mod H} (L : ∀ k, Flat fun _ => M k)

abbrev totalMap (i : ∀ k, M k ⟶ N k) : total M ⟶ total N := Covers.homOf (fun a => .piMap fun k => ((i k).app a).hom) fun _ _ _ _ _ => funext fun k =>
  (congrArg _ (Covers.act_total ..)).trans ((map_mul_apply (i k) ..).trans (Covers.act_total (M := N) _ (fun k => (i k).app _ _) k).symm)

include L in
theorem finite_total (a) : elen ((total M).obj a) ≠ ∞ := by
  have := Rk.pi (fun k => (⊤ : Submodule Y.Cᵐᵒᵖ ((M k).obj a))) fun _ => ⊥
  rw [Submodule.pi_top, Submodule.pi_univ_bot] at this
  exact this.trans_ne (ENNReal.sum_ne_top.2 fun k _ => (L k).finite 0 a)

include L in
theorem areThick_total (h : ∀ k, AreUniformlyThick tripleUltrafilter.1 fun _ => M k) : AreUniformlyThick tripleUltrafilter.1 fun _ => total M := fun a ε pos => by
  choose δ z small using fun k => h k a _ (half_pos pos)
  have sum a b t := (Covers.reach_total (M := M) (a := a) (b := b) t).resolve_right fun ⟨k, e⟩ => (L k).finite 0 a e
  refine ⟨_, lt_min (z true) (z false), (eventually_all.2 small).mono fun _ small θ m s k l => ?_⟩
  have le k : min (δ true) (δ false) ≤ δ k := by cases k <;> simp
  replace small j := small j θ ⟨m.1, m.2.trans (le j)⟩ s k (by linarith [le j])
  simp only [loss_eq (finite_total L _) (finite_total L _), loss_eq ((L _).finite 0 _) ((L _).finite 0 _), ← reach_one, sum, Fintype.sum_bool] at small ⊢
  linarith [small true, small false]

def both : Ultra (fun _ => total M) fun a => ∀ k, (Over.spread (L k).mod).obj a where
  l a := ⟨(next (L true) a).κ, .mk' (fun v k => (next (L k) a).vec (v · k)) fun _ _ => funext fun k => map_add (next (L k) a).vec _ _, fun c _ => funext fun k => (next (L k) a).smul c _⟩
  whole a := ⟨(Covers.isWhole_next (L true) a).1, fun w => by choose v e using fun k => (Covers.isWhole_next (L k) a).2 (w k); exact ⟨fun q k => v k q, funext e⟩, fun {v} z => by
    refine Covers.squeeze (Finset.sum_const_zero (M := ℝ≥0∞) (s := .univ (α := Bool)) ▸ tendsto_finsetSum _ fun k _ => (Covers.isWhole_next (L k) a).3 (congrFun z k)) fun q => ?_
    rw [← Rk.pi, Submodule.pi_univ_bot]; exact Rk.mono_left ((Submodule.span_singleton_le_iff_mem ..).2 fun _ _ => Submodule.mem_span_singleton_self _)⟩
  finite _ := finite_total L
  act a b s := .piMap fun k => (Covers.ultraNext (L k)).act a b s
  comp m n := LinearMap.ext fun v => funext fun k => LinearMap.congr_fun ((Covers.ultraNext (L k)).comp m n) (v k)
  tracks m n _ := funext fun k => ((Covers.ultraNext (L k)).tracks m n _).trans (congrArg (next (L k) _).vec (funext fun _ => (Covers.act_total ..).symm))

theorem isoDefect_limit_inverseImage_le (R : Submodule Y.Cᵐᵒᵖ ((total M).obj a)) (k) : letI S := ((both L).l a).lim fun _ => R; letI r := Exact.projectionDefect (V := fun k => (M k).obj a) Rk k R
    Rk ⊤ (S.map (.proj k)) ≤ r ∧ Rk (S.comap (.single _ _ !k)) ⊥ ≤ r := by
  have proj : ((both L).l a).Tracks (next (L k) a) (fun _ => .proj (φ := fun k => (M k).obj a) k) (.proj k) := fun _ => rfl
  have single j : (next (L j) a).Tracks ((both L).l a) (fun _ => .single _ (fun k => (M k).obj a) j) (.single _ (fun k => (Over.spread (L k).mod).obj a) j) := fun v => funext fun k => by
    cases j <;> cases k <;> first | rfl | exact (map_zero (next (L _) a).vec).symm
  constructor
  · rw [← Rk.closure_right, ← proj.map, ← (next (L k) a).lim_top (Covers.isWhole_next ..).2]; exact Covers.Limit.los _ (.of_forall fun _ => le_self_add)
  rw [(single _).comap (Covers.isWhole_next ..).2 ((both L).whole a), ← (next (L !k) a).Rk_bot]
  refine Covers.Limit.los _ (.of_forall fun _ => le_add_left ((Rk.map_eq (f := .single Y.Cᵐᵒᵖ (fun k => (M k).obj a) !k)
    (Pi.single_injective (M := fun k => (M k).obj a) !k) ..).ge.trans (Rk.mono ?_ bot_le)))
  exact Submodule.map_le_iff_le_comap.2 fun v m => ⟨m, by cases k <;> rfl⟩

end

variable (Y) in
def term : X.self.Fn →+* Y.flat.Fn := ev.comp (groundFn Y.flat).toRingHom

theorem term_mk₂ (c : ℕ × ℕ → X.F) : term Y (mk₂ c) = mk₃ fun q => Transport.ground Y (ev (c (q.1, q.2.1))) :=
  (map_ev (groundFn Y.flat) _).symm.trans ((congrArg (groundFn Y.flat) (move_mk₂ TestsBoundedBy.even c)).trans (by
    simp only [groundFn, mk₂_apply, mk₃_apply]; erw [UltraPower.map_mk]; exact congrArg _ (funext fun _ => UltraPower.map_mk ..)))

theorem term_mem {D s} : s ∈ X.self.secs D → term Y s ∈ Y.wideSec D
  | ⟨s, m, e⟩ => e ▸ Set.mem_of_eq_of_mem (congrArg ev (Diagonal.PartialClassEmbedding.fn_ground Y.flat s).symm) (Covers.ev_mem_wide (Diagonal.PartialClassEmbedding.ground_mem Y.flat m))

variable {N : Y.Mod H} {W : Deg H → Type} [∀ a, AddCommGroup (W a)] [∀ a, Module Y.flat.Cᵐᵒᵖ (W a)] [AddCommGroup V] [Module Y.flat.Cᵐᵒᵖ V]

structure Lifts (U : Ultra (fun _ => N) W) (y : X.self.Fn →+* Module.End Y.flat.Cᵐᵒᵖ V) where
  F : Deg H → ModuleCat.{0} Y.flat.Cᵐᵒᵖ
  ι (a : Deg H) : F a →ₗ[Y.flat.Cᵐᵒᵖ] V
  ψ (a : Deg H) : F a →ₗ[Y.flat.Cᵐᵒᵖ] W a
  injective (a : Deg H) : Function.Injective (ι a)
  acts ⦃a b : Deg H⦄ ⦃s : X.self.Fn⦄ : s ∈ X.self.secs ↑(b - a) → ∃ f, ι b ∘ₗ f = y s ∘ₗ ι a ∧ ψ b ∘ₗ f = U.act a b (term Y s) ∘ₗ ψ a

namespace Lifts
variable {U : Ultra (fun _ => N) W} {y : X.self.Fn →+* Module.End Y.flat.Cᵐᵒᵖ V} (Λ : Lifts U y) (R : ∀ a, Submodule Y.Cᵐᵒᵖ (N.obj a))

def pre (a : Deg H) := (((U.l a).lim fun _ => R a).comap (Λ.ψ a)).map (Λ.ι a)

variable {R}

theorem rank_map_comap_le_rank_map_act {s} (m : s ∈ X.self.secs ↑(b - a)) (S : Submodule _ (W a)) :
    Rk (((S.comap (Λ.ψ a)).map (Λ.ι a)).map (y s)) (Λ.pre R b) ≤ Rk (S.map (U.act a b (term Y s))) ((U.l b).lim fun _ => R b) := by
  obtain ⟨f, x, z⟩ := Λ.acts m
  rw [← Submodule.map_comp, ← x, Submodule.map_comp]
  refine (Rk.map_le ..).trans ?_
  rw [Rk.map_left, Rk.map_left, ← Submodule.comap_comp, z, Submodule.comap_comp]; exact Rk.comap_le ..

theorem const (h : ∀ c, R a ≤ (R a).comap (mul N a a (Y.const c)).hom) (c : X.self.C) : Rk ((Λ.pre R a).map (y (emb _ _ c))) (Λ.pre R a) = 0 := by
  have m : emb _ _ c ∈ X.self.secs ↑(a - a) := by simpa using emb_const_mem_sections c
  obtain ⟨c, rfl⟩ := mk₂_surjective c
  have e : term Y (emb X.self.C _ (mk₂ c)) = Y.seq fun q => Y.const fun _ => UltraPower.diag late (Y.change.j (ev (c (q.1, q.2.1)))) := by
    erw [emb_mk₂, term_mk₂]; refine congrArg mk₃ (funext fun q => ?_)
    exact .trans (congrArg Y.embed (by rw [← map_ev]; exact Y.change.const _)) ((emb_mk₂ fun _ => Y.change.j (ev (c (q.1, q.2.1)))).symm.trans (fn_const Y _).symm)
  refine le_zero_iff.1 ((Λ.rank_map_comap_le_rank_map_act m _).trans (Rk.eq_zero (Submodule.map_le_iff_le_comap.2 ?_)).le)
  exact e ▸ (U.tracks (fun _ => const_mem_sub ..) (e ▸ term_mem m)).le fun _ => h _

variable (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => N) (am : IsAmple (Y.all.rich H) p)
include big thick am

theorem exact {c} (m : mk₂ c ∈ X.self.secs ↑(b - a)) (h : ∀ δ > 0, ∃ θ > 0, ∀ᶠ q in iteratedPairUltrafilter, Respects p R θ δ a b (ev (c q))) : Rk ((Λ.pre R a).map (y (mk₂ c))) (Λ.pre R b) = 0 := by
  refine le_zero_iff.1 ((Λ.rank_map_comap_le_rank_map_act m _).trans (ENNReal.le_of_forall_pos_le_add fun δ pos _ => ?_))
  obtain ⟨θ, z, h⟩ := h δ pos
  have k := U.respects (R := fun _ => R) (f := fun q => ev (c (q.1, q.2.1))) (c := a) (σ := 1) big thick am
    (eventually_threefoldUltrafilter.2 (Eventually.mono (f := late.1) h fun _ k => Eventually.mono (f := late.1) k fun _ k => Eventually.of_forall (f := late.1) fun _ => k)) z
    Cvx.zero.congr Cvx.zero.congr (Y.wide.one_mem_sub a) (term_mem m) (by simp) (by rw [mul_one]; erw [term_mk₂, sub_self, norm_zero])
  refine (Rk.mono_left (Submodule.map_mono ?_)).trans (k.trans (by simp))
  exact Y.seq.map_one ▸ (U.tracks (s := 1) (fun _ => Y.all.one_mem_sub a) (Y.seq.map_one ▸ Y.wide.one_mem_sub a)).le fun _ => by simp [Over.mul, of_one]

theorem letter {c τ β θ'} (h : Respects p R θ δ a b (ev c)) (lt : θ' < θ) (cv : Cvx (a - e)) (narrow : Cvx (θ' • p - (a - e))) (unit : IsUnit τ) (x : τ ∈ X.self.secs ↑(a - e))
    (z : β ∈ X.self.secs ↑(b - e)) (near : ‖X.self.embed c * τ - β‖ ≤ θ') (fin : Rk (Λ.ι e).range ⊥ ≠ ∞) :
    Rk ((Λ.pre R a).map (y (X.self.embed c))) (Λ.pre R b ⊔ (y (X.self.embed c * τ - β)).range) ≤ Rk (Λ.ι a).range (Λ.ι e).range + .ofReal δ := by
  have k := (Λ.rank_map_comap_le_rank_map_act z _).trans (U.respects (R := fun _ => R) (f := fun _ => ev c) big thick am (.of_forall fun _ => h) lt cv narrow (term_mem x) (term_mem z)
    (by rw [norm_hom, isUnit_iff_rank.1 unit]; exact sub_le_self _ ((norm_nonneg _).trans near)) (by rwa [← term_mk₂ fun _ => c, ← map_mul, ← map_sub, norm_hom]))
  obtain ⟨f, u, v⟩ := Λ.acts x
  rw [← Submodule.comap_comp, ← v, Submodule.comap_comp] at k
  refine (Rk.triangle _ (((((((U.l a).lim fun _ => R a).comap (Λ.ψ a)).comap f).map (Λ.ι e)).map (y τ)).map (y (X.self.embed c))) _).trans (add_le_add ((Rk.map_le ..).trans ?_) ?_)
  · have range : f.range.map (Λ.ι a) = (Λ.ι e).range.map (y τ) := by rw [← LinearMap.range_comp, u, LinearMap.range_comp]
    have size := Rk.map_eq ((Module.End.isUnit_iff _).1 (unit.map y)).1 (Λ.ι e).range ⊥
    rw [Submodule.map_bot, ← range] at size
    rw [← Submodule.map_comp, ← u, Submodule.map_comp, Submodule.map_comap_eq, pre, Rk.map_eq (Λ.injective a), Rk.inf_self, ← Rk.map_eq (Λ.injective a)]
    exact (Rk.mono_left LinearMap.map_le_range).trans (ENNReal.le_of_add_le_add_right fin ((size ▸ Rk.add_of_le LinearMap.map_le_range bot_le).trans_le (Rk.triangle ..)))
  refine (Rk.mono_left ?_).trans ((Rk.sup_sup _ (y (X.self.embed c * τ - β)).range ..).trans (add_le_of_le_of_nonpos k (Rk.self _).le))
  rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨v, m, rfl⟩, _, ⟨v, rfl⟩, by simp⟩

end Lifts
end FormsAsCovers.Summit.Robustness.RegularPairs
