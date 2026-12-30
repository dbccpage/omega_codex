import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.FineSheafDeepModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.FreeLatticeLimit

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Robustness.Bridge (Same Same.inf Same.map)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

section
variable {K U U' V V' : Type} [OpField K] [AddCommGroup U] [Module Kᵐᵒᵖ U] [AddCommGroup U'] [Module Kᵐᵒᵖ U'] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup V'] [Module Kᵐᵒᵖ V']
  {f : U →ₗ[Kᵐᵒᵖ] U'} {g : V →ₗ[Kᵐᵒᵖ] V'} {s : U →ₗ[Kᵐᵒᵖ] V} {s' : U' →ₗ[Kᵐᵒᵖ] V'} {A B : Submodule Kᵐᵒᵖ U} {A' B' : Submodule Kᵐᵒᵖ U'}

variable (f) in
def IsRankIsomorphism : Prop := Rk f.ker ⊥ = 0 ∧ Rk ⊤ f.range = 0

namespace IsRankIsomorphism

theorem pi {V V' : Bool → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module Kᵐᵒᵖ (V j)] [∀ j, AddCommGroup (V' j)] [∀ j, Module Kᵐᵒᵖ (V' j)] {f : ∀ j, V j →ₗ[Kᵐᵒᵖ] V' j}
    (h : ∀ j, IsRankIsomorphism (f j)) : IsRankIsomorphism (.piMap f) := by
  have x : (LinearMap.piMap f).ker ≤ .pi .univ (f · |>.ker) := fun v m j _ => congrFun (m : LinearMap.piMap f v = 0) j
  have y : .pi .univ (f · |>.range) ≤ (LinearMap.piMap f).range := fun v m => by choose w e using fun j => m j trivial; exact ⟨w, funext e⟩
  exact ⟨bot_unique ((Rk.mono x Submodule.pi_univ_bot.le).trans ((Rk.pi ..).trans (Finset.sum_eq_zero fun j _ => (h j).1)).le),
    bot_unique ((Rk.mono (Submodule.pi_top .univ).ge y).trans ((Rk.pi ..).trans (Finset.sum_eq_zero fun j _ => (h j).2)).le)⟩

variable (h : IsRankIsomorphism f)
include h

theorem map_eq (A B) : Rk (.map f A) (.map f B) = Rk A B := Robustness.Bridge.map_eq_of_ker Rk f (C := ⊤) (Rk.eq_zero le_top) (Rk.eq_zero le_top) (by rw [top_inf_eq, h.1])

theorem eq (a : Same Rk (A.map f) A') (b : Same Rk (B.map f) B') : Rk A B = Rk A' B' := (h.map_eq ..).symm.trans (a.eq b)

theorem back (A') : Same Rk ((Submodule.comap f A').map f) A' := by
  simpa only [Submodule.map_comap_eq, top_inf_eq] using Same.inf ⟨Rk.eq_zero le_top, h.2⟩ (.of_eq (rfl : A' = _))

theorem same (a : Same Rk (A.map f) A') : Same Rk A (A'.comap f) := ⟨(h.eq a (h.back _)).trans (Rk.self _), (h.eq (h.back _) a).trans (Rk.self _)⟩

theorem inf (a : Same Rk (A.map f) A') (b : Same Rk (B.map f) B') : Same Rk ((A ⊓ B).map f) (A' ⊓ B') := (((h.same a).inf (h.same b)).map f).trans (h.back (_ ⊓ _))

theorem comap {C C'} (k : IsRankIsomorphism g) (e : g ∘ₗ s = s' ∘ₗ f) (c : Same Rk (Submodule.map g C) C') : Same Rk ((C.comap s).map f) (C'.comap s') := by
  refine (Same.map ?_ f).trans (h.back _)
  rw [← Submodule.comap_comp, ← e, Submodule.comap_comp]
  exact ⟨bot_unique ((Rk.comap_le ..).trans (k.same c).1.le), bot_unique ((Rk.comap_le ..).trans (k.same c).2.le)⟩

end IsRankIsomorphism

theorem same_map (e : g ∘ₗ s = s' ∘ₗ f) (a : Same Rk (A.map f) A') : Same Rk ((A.map s).map g) (A'.map s') := by
  rw [← Submodule.map_comp, e, Submodule.map_comp]; exact a.map _

theorem IsRankIsomorphism.projectionDefect_eq_of_isRankIsomorphism {V V' : Bool → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module Kᵐᵒᵖ (V j)] [∀ j, AddCommGroup (V' j)] [∀ j, Module Kᵐᵒᵖ (V' j)] {f : ∀ j, V j →ₗ[Kᵐᵒᵖ] V' j}
    (fair : ∀ j, IsRankIsomorphism (f j)) {A A'} (a : Same Rk (Submodule.map (LinearMap.piMap f) A) A') (j) : Exact.projectionDefect Rk j A = Exact.projectionDefect Rk j A' := by
  have h := IsRankIsomorphism.pi fair
  have e : f j ∘ₗ LinearMap.proj j = LinearMap.proj j ∘ₗ LinearMap.piMap f := rfl
  rw [Exact.projectionDefect, Exact.projectionDefect, ← (fair j).eq ((fair j).back ⊤) (same_map e a), h.eq (h.inf a (h.comap (C := ⊥) (fair j) e (.of_eq (Submodule.map_bot _)))) (.of_eq (Submodule.map_bot _)) (A := A ⊓ (LinearMap.proj j).ker)]
  rfl

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Bool → Y.Mod H} (f : ∀ j, M j ⟶ N j) {a b p : Deg H} {K θ δ : ℝ}
  {R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)} {R' : ∀ a, Submodule Y.Cᵐᵒᵖ ((total N).obj a)}

def onTotal (a) : (total M).obj a →ₗ[Y.Cᵐᵒᵖ] (total N).obj a := .piMap fun j => ((f j).app a).hom

theorem onTotal_mul (a b s) : onTotal f b ∘ₗ (mul (total M) a b s).hom = (mul (total N) a b s).hom ∘ₗ onTotal f a := LinearMap.ext fun v => funext fun j =>
  (congrArg ((f j).app b) (act_total (M := M) _ v j)).trans ((map_mul_apply (f j) _).trans (act_total (M := N) _ (onTotal f a v) j).symm)

theorem isoDefect_eq_of_same (fair : ∀ j, IsRankIsomorphism ((f j).app a).hom) (same : Same Rk ((R a).map (onTotal f a)) (R' a)) (j) :
    Exact.projectionDefect (V := fun j => (M j).obj a) Rk j (R a) = Exact.projectionDefect (V := fun j => (N j).obj a) Rk j (R' a) := IsRankIsomorphism.projectionDefect_eq_of_isRankIsomorphism fair same j

theorem respects_iff (fair : ∀ a, In (K + 1) p a → ∀ j, IsRankIsomorphism ((f j).app a).hom) (same : ∀ a, In (K + 1) p a → Same Rk ((R a).map (onTotal f a)) (R' a))
    (c : Cvx p) (l : θ ≤ 1) (x : In K p a)
    (y : In K p b) {g} : Respects p R θ δ a b g ↔ Respects p R' θ δ a b g := forall₄_congr fun e σ q r => by
  have low : In (K + 1) p (a - e) := (x.add ((In.of (K := θ) r.convex r.narrow).mono c l).neg).congr
  replace x : In (K + 1) p a := x.mono c (by simp)
  replace y : In (K + 1) p b := y.mono c (by simp)
  replace fair (a i) : IsRankIsomorphism (onTotal f a) := .pi (fair a i)
  rw [(fair b y).eq (same_map (onTotal_mul f (a - e) b q) ((fair _ low).comap (fair a x) (onTotal_mul f (a - e) a σ) (same a x))) (same b y)]

variable (X) in
set_option maxHeartbeats 1000000 in
theorem exists_deep_pair (z : 0 ≤ K) : ∀ᶠ K' : ℝ in atTop, ∀ {Y : X.Over} {H} {p : Deg H} {𝒵 ω s} {E : Bool → Y.Cx H} (R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total (Transport.Frame.rowsOf <| E ·)).obj a)),
    X.IsBig H → IsAmple (Y.all.rich H) p → (∀ j, Transport.IsFine 𝒵 (K' • p) (E j) ∧ Transport.HasModulus p ω s (E j)) → Tendsto ω (𝓝[>] 0) (𝓝 0) →
    ∃ (M : Bool → Y.Mod H) (R' : _), (∀ j, IsDeep p K (s * ω ·) 𝒵 (M j) s ∧ ∀ a, In K p a → dim (M j) a = (E j).obj.chi a) ∧
      (∀ {Q Z 𝓕 J 𝓣 𝓑 ε}, (∀ t ∈ 𝓣, ∀ b ∈ 𝓑, In K p (t • Q + b • Z)) → Alike (K' • p) Q Z 𝓕 J 𝓣 𝓑 ε (Transport.Frame.rowsOf <| E ·) R → Alike p Q Z 𝓕 J 𝓣 𝓑 ε M R') ∧
      ∀ {θ δ a b f}, θ ∈ Set.Icc 0 1 → In K p a → In K p b → Respects (K' • p) R θ δ a b f → Respects p R' θ δ a b f := by
  filter_upwards [exists_deep X z, eventually_ge_atTop 1] with K' deep one Y H p 𝒵 ω s E R big am fine lim
  choose M deep chi N f g null bij using fun j => deep big am (fine j).1 (fine j).2 lim
  have cp := cvx am
  have fair (a) (i : In (K + 1) p a) (j) : IsRankIsomorphism ((g j).app a).hom := have k := bij j a (i.mono cp (by simp))
    ⟨Rk.eq_zero (LinearMap.ker_eq_bot.2 k.1).le, Rk.eq_zero (LinearMap.range_eq_top.2 k.2).ge⟩
  let R₁ a : Submodule Y.Cᵐᵒᵖ ((total N).obj a) := (R a).map (onTotal (M := (Transport.Frame.rowsOf <| E ·)) f a)
  let R' a : Submodule Y.Cᵐᵒᵖ ((total M).obj a) := (R₁ a).comap (onTotal g a)
  have key {θ δ a b u} (m : θ ∈ Set.Icc 0 1) (x : In K p a) (y : In K p b) (h : Respects (N := total (Transport.Frame.rowsOf <| E ·)) (K' • p) R θ δ a b u) :
      Respects p R' θ δ a b u := by
    have weak : Respects (N := total (Transport.Frame.rowsOf <| E ·)) p R θ δ a b u := fun e σ q r =>
      have c : Cvx (θ • K' • p - e) := ((Cvx.of r.narrow).add ((cp.smul (sub_nonneg.2 one)).smul m.1)).congr
      @h e σ q { r with narrow := c }
    exact (respects_iff g (R' := R₁) fair (fun a i => (IsRankIsomorphism.pi (fair a i)).back _) cp m.2 x y).2
      ((respects_iff f (R := R) (R' := R₁) (fun a _ j => null j a) (fun _ _ => .of_eq rfl) cp m.2 x y).1 weak)
  refine ⟨M, R', fun j => ⟨deep j, chi j⟩, fun rows h => ⟨fun t x b y j => ?_, fun t x b y b' y' l δ q => ?_⟩, key⟩
  · have k := fair _ ((rows t x b y).mono cp (by simp))
    exact (isoDefect_eq_of_same g (R := R') (R' := R₁) k ((IsRankIsomorphism.pi k).back _) j).trans_le ((isoDefect_eq_of_same f (R := R) (R' := R₁) (null · _) (.of_eq rfl) j).ge.trans (h.graph t x b y j))
  obtain ⟨θ, q, h⟩ := h.base t x b y b' y' l δ q
  exact ⟨_, lt_min q one_pos, h.mono fun _ k => key ⟨by positivity, min_le_right ..⟩ (rows t x b y) (rows t x b' y') (k.mono (cp.smul (by linarith)) (min_le_left ..) le_rfl)⟩

end FormsAsCovers.Summit.Robustness.Covers
