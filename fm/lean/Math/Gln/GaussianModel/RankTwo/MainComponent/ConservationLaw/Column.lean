import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.CollisionLevels
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.ExplicitRing

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Polynomial Points.Grid
open Integers.Orbits (Ordinary)
open GaussianFoundations.Motives (Qbar)
open Module (End)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {B : Primes τ} {𝒜 : Ordinary Q R K} {M n : ℕ}
  {E : Plane B 𝒜 M} {ι κ μ ρ γ : Type} [Finite ι] [Finite κ] [Finite μ] {ε : ℝ} {ε' i w v θ Θ : ℝ}

def Plane.stairs (E : Plane B 𝒜 M) (Θ v : ℝ) : K.Mod Unit := (steps Θ v).sup fun t => twist t (lat (E.fst.polys ((t + v) / M)))

theorem Plane.eventually_le (E : Plane B 𝒜 M) {a b a' b' : τ → ℕ} {x y x' y' : ℝ} (h : Tendsto (fun j => (a j / E.var.ℓ j / B.N j : ℝ)) τ.𝒰 (𝓝 x))
    (k : B.base.Ratio b y) (h' : Tendsto (fun j => (a' j / E.var.ℓ j / B.N j : ℝ)) τ.𝒰 (𝓝 x')) (k' : B.base.Ratio b' y') (l : x + y < x' + y') :
    ∀ᶠ j in τ.𝒰, a j + B.p j * b j ≤ a' j + B.p j * b' j := by
  filter_upwards [(h.add k).eventually_lt (h'.add k') l, B.tendsto_N.eventually_gt_atTop 0] with j l p
  have := E.var.level_pos j; rw [← E.level]; field_simp at l; exact mod_cast l.le

namespace Mesh
variable (G : Mesh E ρ γ n ε) (N : K.Mod Unit)

variable (κ) in
abbrev ring : K.Mod κ := E.mod (fun j => sections (G.π j) _ _) N

variable [g : G.Good] [Avoids E.all N]

theorem box_le_ring (hw : 0 ≤ w) (z : 0 ≤ θ) (hi : 0 ≤ i) (l : w * M + θ < 2 * (i * E.unit)) : E.mod (E.box κ i w) N ≤ G.ring κ N ⊔ (twist θ N).pow κ := by
  rw [← Lax.map_pow, ← E.mod_top, ← E.mod_times N (B.base.ratio_nat z)]; apply E.mod_le_sup
  filter_upwards [g.prime, E.eventually_le (a' := fun _ => 0) (x' := 0) (E.var.ratio_floor hw) (B.base.ratio_nat z) (by simp)
    (Base.ratio_add (E.ratio_len hi) (E.ratio_len hi)) (by linarith)] with j o l
  rw [Plane.times, Submodule.map_top]; exact le_sections o (by linarith)

variable [Bounded N] [Full N] [PolyClosed R] [Q.Linear] (s : Finset ρ) (c : γ) (wide : M / n + ε * E.unit < ε' * E.unit) (fit : ε' ≤ Nat.card κ)
include wide

theorem eventually_spot [Finite ρ] (L : τ → ℕ) : 0 ≤ ε' ∧ ∀ᶠ j in τ.𝒰,
    Nonempty (∀ r, Spot (G.π j) (G.y r j) (G.x c j) (E.var.Q j / n) (Q.len ε j) (Q.len ε' j) (L j) (E.var.Q j)) := by
  have := g.pos; have u := E.unit_pos; have z := nonneg_of_mul_nonneg_left (le_trans (by positivity) wide.le) u
  use z; filter_upwards [g.prime, eventually_all.2 (g.cross · c), E.eventually_le (a' := fun _ => 0) (x' := 0) (E.var.ratio_order n) (E.ratio_len g.pos.le) (by simp)
    (E.ratio_len z) (by linarith)] with j o h l
  exact ⟨fun r => (nonempty_spot o (h r) (by linarith)).some⟩

include fit

omit wide in
theorem le_of_factors {U : E.PolynomialSubmodules κ} {V z} (p : 0 ≤ Θ) (q : 0 ≤ ε') (h : ∀ᶠ j in τ.𝒰,
    Factors (G.π j) (G.x c j) (E.var.Q j / n) (Q.len ε j) (Q.len ε' j) (G.y · j) (z · j) ((B.p j : ℕ) ^ B.base.nat Θ j) (U j) (V j)) :
    len (E.mod U N) (G.van s (G.level κ N {c} Θ)) ≤ ε' * len (E.fst.mod V * N) (G.column N Θ z s c) ∧
    gens (E.mod U N) (G.van s (G.level κ N {c} Θ)) ≤ ε' * gens (E.fst.mod V * N) (G.column N Θ z s c) := by
  obtain ⟨f, h⟩ := skolem.1 h
  have o := lies E.all N; have a := g.off; unfold Plane.all at o a
  have := E.disjoint; have := E.fst.lies_mod V; have (r : _) := E.fst.on_zeros (z r) n
  have : Full (G.column N Θ z s c) := by unfold column; infer_instance
  have : Bounded (E.fst.mod V * N) := ⟨(Bounded.out (Y := N)).mono (smul_le_self E.fst.mod_le_ball) le_rfl⟩
  have : Avoids 𝒜.sites (E.fst.mod V * N) := ⟨by sites⟩
  have : Avoids 𝒜.sites (G.column N Θ z s c) := ⟨by unfold column; sites⟩
  have key := E.shorter N (s := s) (U := U) (U' := fun j => coeffs _ (V j) ⊓ .pi {l | Q.len ε' j ≤ l.1} fun _ => ⊥) (V := E.times (B.base.nat Θ) fun _ => ⊤)
    (a := fun r j => ofOper (valAt (G.π j) (G.ζ r c j) (Q.len ε j)) ∘ₗ G.ev κ r j) (G := fun r j => f j r) (Z := fun r => (twist Θ N ⊔ sub (G.A r c)).pow κ)
    (Z' := (G.column N Θ z s c).pow κ) (h.mono fun j h F m => (h.2 F m).imp fun _ => And.imp_right fun h r _ => (h r).imp fun _ => .intro trivial) fun r m => by
      refine sup_le ((act_mono _ (Lin.Sub.pow_mono (inf_le m))).trans ?_) (by
        rw [E.mod_times N (B.base.ratio_nat p), E.mod_top, Lax.map_pow]; gcongr; exact le_sup_left)
      rw [Hom.map_sup, sup_left_comm, Lin.Sub.pow_sup, act_sup]; refine sup_le ?_ (E.act_le ..)
      have := span.toLax.mono (E.mod_le_ker (ball 0) (h.mono fun j h => h.1 r) ⊥)
      simp only [E.mod_coeffs, mul_ball_eq, twist_zero, Lax.map_pow, span_preact, Lax.map_bot, ← Lin.Map.image_le_iff, le_bot_iff] at this
      rw [← Lax.map_pow, act_sub, Rep.zeros, Rep.space, this]; simp
  have l : E.mod (fun j => coeffs _ (V j) ⊓ .pi {l | Q.len ε' j ≤ l.1} fun _ => ⊥) N ≤ (E.fst.mod V * N).pow κ ⊓ sub (𝒜.polys κ ε') := by
    rw [← E.mod_coeffs, Acts.polys, ← act_sub, E.cut_eq]
    refine le_inf (E.mod_mono N (.of_forall fun _ => inf_le_left)) (le_trans ?_ (act_mono (M := N.pow κ) _ (by simp)))
    rw [← E.mod_range]; exact E.mod_mono N (.of_forall fun j F m => ⟨F, funext fun l => by
      rw [cut_apply, ite_eq_left_iff]; exact fun h => (m.2 l (not_lt.1 h)).symm⟩)
  simp only [← E.op_comp, preact_comp] at key; simp only [van, level, Disc.level, inf_singleton]
  refine ⟨key.1.trans ((len_mono_left l _).trans ?_), key.2.trans ((gens_mono l le_rfl).trans ((gens_pow_inf 𝒜.on_polys ..).trans ?_))⟩
  · rw [len_pow_inf 𝒜.on_polys _ _ within_of_full, 𝒜.rk_polys q fit]
  · rw [𝒜.rk_polys q fit]

variable [Finite ρ]

theorem gens_column_le (p : 0 ≤ Θ) (z : 0 ≤ w) (l : w * M + Nat.card κ * E.unit < v * M) (l' : v ≤ 1) :
    gens (E.mod (E.low κ w) N) (G.van s (G.level κ N {c} Θ)) ≤ ε' * gens (lat (E.fst.polys v) * N) (G.column N Θ G.y s c) := by
  obtain ⟨q, h⟩ := G.eventually_spot c wide fun j => Nat.card κ * Q j
  have u := E.unit_pos; have hv : 0 ≤ v := nonneg_of_mul_nonneg_left (le_trans (by positivity) l.le) (mod_cast E.var.pos)
  rw [Rep.lat_polys]; refine (G.le_of_factors N s c fit p q ?_).2
  filter_upwards [h, E.eventually_le (b := fun j => Nat.card κ * Q j) (b' := fun _ => 0) (y := Nat.card κ * E.unit) (y' := 0) (E.var.ratio_floor z)
    (by simpa [Base.Ratio, mul_div_assoc] using E.ratio.const_mul _) (E.var.ratio_floor hv) (by simp [Base.Ratio]) (by linarith)] with j P l
  exact factors_plain P.some (Nat.floor_le_of_le (by push_cast; gcongr)) l (Nat.floor_le_of_le (mul_le_of_le_one_left (by simp) l'))

theorem len_column_le (nat : ∀ j, ∃ k : ℕ, G.x c j = k) (p : 0 ≤ Θ) (z : 0 < v) (l : θ + 2 * (ε' * E.unit) ≤ Θ) (l' : Θ < M) :
    len (G.ring κ N) (G.van s (G.level κ N {c} θ)) ≤ ε' * len (E.stairs Θ v * N) (G.column N Θ (fun r j => (LocalRingAtPrime.muInv _).1 * G.ζ r c j) s c) := by
  obtain ⟨q, h⟩ := G.eventually_spot c wide fun j => Nat.card κ * Q j
  obtain ⟨V, e, k⟩ := E.var.exists_stairs E.fst l' z
  rw [Plane.stairs, ← e]; refine le_trans ?_ (G.le_of_factors N s c fit (U := E.times (fun j => Q.len ε' j + Q.len ε' j) fun j => sections (G.π j) _ _) p q ?_).1
  · rw [E.mod_times N (Base.ratio_add (E.ratio_len q) (E.ratio_len q)), len_twist_left _ _ _ within_of_full, twist_van]
    exact len_mono_right _ (G.van_mono subset_rfl fun r => by rw [Disc.twist_level]; exact Disc.level_mono _ _ subset_rfl (by linarith))
  filter_upwards [h, k, g.prime, eventually_all.2 (g.cross · c)] with j P k o u
  exact factors_sections P.some (Nat.floor_le_of_le (by push_cast; gcongr)) (nat j).choose_spec o u (E.level j ▸ k)

end Mesh
end RankTwoForms.Component.JetRanks
