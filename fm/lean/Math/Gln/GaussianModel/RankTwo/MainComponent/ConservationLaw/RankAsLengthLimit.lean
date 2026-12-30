import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.CollisionLevels

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Polynomial Points.Grid
open Integers.Orbits (Ordinary)
open GaussianFoundations.Motives (Qbar)
open Module (End)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {B : Primes τ} {𝒜 : Ordinary Q R K} {M n : ℕ}
  {E : Plane B 𝒜 M} {ι κ μ ρ γ : Type} [Finite ι] [Finite κ] [Finite μ] {ε : ℝ} {i i' w : ℝ} [PolyClosed R] [Q.Linear]

theorem red_deep (z : 0 ≤ i) : red (𝒜.deep κ i) = 𝒜.res.deep κ i := by
  have := Integers.Orbits.red_le_preimage (f := 𝒜.cut κ i) (g := 𝒜.res.cut κ i) (𝒜.red_oper (.jet .zero (Q.len i))) (Z := ⊥) le_rfl
  rw [Lax.map_bot] at this; exact eq_of_le_of_rk_le (a := red (𝒜.deep κ i)) (b := 𝒜.res.deep κ i) this (by rw [Spec.rk_eq, Acts.rk_deep _ z, Acts.rk_deep _ z])

theorem tail_ball : tail 𝒜 κ i (ball 0) = lat (𝒜.deep κ i) := by rw [tail, ball_pow, inf_comm, lat]

theorem len_add_nat (z : 0 ≤ i) (m : ℕ) (j) : Q.len (i + m) j = Q.len i j + m * Q j := by
  rw [Width.len, add_mul, ← Nat.cast_mul, Nat.floor_add_natCast (by positivity), Width.len]

namespace Plane
variable (E)

variable (κ μ) in
def raise (i : ℝ) : E.Maps μ κ := fun j => ofOper (X ^ Q.len i j * · : (LocalRingAtPrime (B.p j))[X] → _)

theorem res_raise (z : 0 ≤ i) : E.res (E.raise κ μ i) = 𝒜.res.raise μ κ i := Lin.Map.graph_injective <| by
  have : IsOper R fun j p => X ^ Q.len i j * p := .mul (.X_pow (Q.short_len i))
  rw [← red_op, Acts.raise, ← 𝒜.red_oper this, E.oper_eq this (fun j => (X ^ Q.len i j * ·)) (by simp)]; rfl

theorem res_congr {a b : E.Maps ι κ} (h : ∀ j F, a j F = b j F) : E.res a = E.res b := congrArg _ (funext fun j => LinearMap.ext (h j))

theorem res_mem {a : E.Maps ι κ} {X : K.Sub ι} {x} (m : x ∈ red X) : E.res a x ∈ fib ((E.op a).act (lat X)) := by
  rw [fib_act (E.red_op a) (lat_le_ball X), fib_lat]; exact Lin.Map.mem_image.2 ⟨x, m, rfl⟩

end Plane

namespace Mesh
variable [Fintype γ] (G : Mesh E ρ γ n ε) [g : G.Good] (s : Finset ρ) (fit : Fintype.card γ * ε < Nat.card κ) (z : 0 ≤ i)
include fit z

theorem mulPoly_mem {r} (l : i ≤ i') {u : ∀ j, (Jet _ (G.y r j) (E.var.Q j / n))[X]} (d : ∀ j, X ^ Q.len i' j ∣ u j * X ^ Q.len i j) {x}
    (m : x ∈ red ((G.disc r).rel κ) ⊔ 𝒜.res.deep κ i) : E.res (fun j => mulPoly _ _ (u j)) x ∈ red ((G.disc r).rel κ) ⊔ 𝒜.res.deep κ i' := by
  obtain ⟨x, a, y, b, rfl⟩ := Lin.Sub.mem_sup.1 m
  have p := g.pos; have q := E.unit_pos
  refine Lin.Sub.mem_sup.2 ⟨_, ?_, _, ?_, (map_add ..).symm⟩; swap
  · rw [← red_deep (z.trans l), ← fib_lat]; refine fib.mono ?_ (E.res_mem ((red_deep z).ge b))
    simp only [← tail_ball, ← E.mod_deep]
    exact E.act_mod_le _ (.of_forall fun j F m => ofPoly_mem_deep ((d j).trans (mul_dvd_mul_left _ (dvd_value m _ fun _ => dvd_rfl))))
  rw [← fib_sub]; refine fib_le_of_le_sup_ball (t := (Nat.card κ - Fintype.card γ * ε) * E.unit) ?_ (mul_pos (sub_pos.2 fit) q) (E.res_mem a)
  have := (G.disc r).level_le (Θ := (Nat.card κ - Fintype.card γ * ε) * E.unit) (ball 0) le_rfl fit.le
  rw [twist_ball, ball_pow, add_zero, ← add_mul, sub_add_cancel, sup_comm] at this
  refine le_trans (Finset.le_inf fun c _ => act_le_iff.1 ?_) this
  have : ε ≤ Nat.card κ := (le_mul_of_one_le_left p.le (mod_cast Fintype.card_pos_iff.2 ⟨c⟩)).trans fit.le
  obtain ⟨f, e⟩ := skolem.1 (g.prime.mono fun j o => valAt_mulPoly (ζ := G.ζ r c j) (e := Q.len ε j) (L := Nat.card κ * Q j) (Nat.div_le_self (E.var.Q j) n)
    (Nat.floor_le_of_le (by push_cast; gcongr)) o (u j))
  let v : E.Maps κ κ := fun j => ofOper (valAt (G.π j) (G.ζ r c j) (Q.len ε j))
  let h : E.Maps κ κ := fun j => f j ∘ₗ v j ∘ₗ (mulJet _ (1 : Jet _ (G.y r j) (E.var.Q j / n))).compLeft _
  rw [← act_comp, E.op_comp, ← E.op_congr (a := fun j => (v j ∘ₗ mulPoly _ _ (u j) - h j) + h j) (by simp [v]), E.op_add, Lin.Sub.pow_sup]
  refine (act_add_le ..).trans (sup_le_sup ((act_mono (N := (ball 0).pow κ) _ (by simp)).trans ?_) ?_)
  · rw [← Lax.map_pow, ← E.mod_top, ← E.mod_times _ (E.ratio_len (by simp))]
    refine E.act_mod_le _ (e.mono fun j e F _ => (e F).imp fun w e => ⟨trivial, ?_⟩)
    simp only [Width.len, ← Nat.cast_mul, Nat.floor_natCast]; exact (sub_eq_of_eq_add' e).symm
  simp only [h, ← E.op_comp, act_comp]; refine (act_mono _ (act_le_iff.2 ?_)).trans (E.act_le (sub ((G.disc r).A c)) _)
  exact (act_mono _ (lat_le_sub _)).trans ((E.act_compLeft ..).trans ((sub_le_sub_iff_le.2 (inf_le (mem_univ c))).trans ((G.disc r).cond_eq c).le))

theorem preimage_window_le (r) (l : i ≤ i') : (E.res (G.ev μ r)).preimage (G.window κ μ i r) ≤ (E.res (G.ev μ r)).preimage (G.window κ μ i' r) := by
  intro x m
  simp only [window, Acts.window, Lin.Map.mem_preimage, ← E.res_raise z, ← E.res_raise (z.trans l)] at m ⊢
  have le (j) : Q.len i j ≤ Q.len i' j := by unfold Width.len; gcongr
  convert G.mulPoly_mem fit (by positivity) (add_le_add_left l _) (u := fun j => X ^ (Q.len i' j - Q.len i j)) (fun j => by
    rw [← pow_add, len_add_nat z, len_add_nat (z.trans l), ← add_assoc, Nat.sub_add_cancel (le j)]) m using 1
  simp only [E.res_comp]; refine DFunLike.congr_fun (E.res_congr fun j F => ?_) x
  simp only [LinearMap.comp_apply, ev, ev_apply, Plane.raise]
  rw [ofOper_ofPoly (.mulLeft _ (X ^ Q.len i' j)) (by simp) (degree_moebius F), ofOper_ofPoly (.mulLeft _ (X ^ Q.len i j)) (by simp) (degree_moebius F),
    mulPoly_ofPoly (Nat.div_le_self ..)]
  simp only [LinearMap.mulLeft_apply, ← mul_assoc, pow_sub_mul_pow _ (le j)]

theorem rank_anti (l : i ≤ i') : G.rank μ (G.window κ μ i') w s ≤ G.rank μ (G.window κ μ i) w s :=
  excess_mono₃ le_rfl (Finset.inf_mono_fun fun r _ => G.preimage_window_le fit z r l)

theorem tendsto_rank (l : i + Nat.card μ ≤ Nat.card κ) : Tendsto (fun θ => len (E.mod (E.box κ i w) (ball 0))
    (G.van s fun r => tail 𝒜 κ (i + Nat.card μ) (ball 0) ⊔ (ball θ ⊔ sub ((G.disc r).rel κ))) / θ) (𝓝[>] 0) (𝓝 (G.rank μ (G.window κ μ i) w s)) := by
  have le (j) : Q.len i j + Nat.card μ * Q j ≤ Nat.card κ * Q j := len_add_nat (Q := Q) z _ j ▸ Nat.floor_le_of_le (by push_cast; gcongr)
  have low : E.mod (E.low μ w) (ball 0) = lat ((E.fst.polys w).pow μ) := (E.mod_coeffs ..).trans (by simp [Rep.lat_polys])
  have z' : 0 ≤ i + Nat.card μ := by positivity
  convert tendsto_len_preact (s := s) (fun r => E.red_op (G.ev κ r)) ((act_mono _ (lat_le_ball ((E.fst.polys w).pow μ))).trans (E.act_ball (E.raise κ μ i) 0))
    fun r => tail 𝒜 κ (i + Nat.card μ) (ball 0) ⊔ sub ((G.disc r).rel κ) using 3 with θ
  · simp only [sup_comm (ball θ), ← sup_assoc]; apply len_congr_left
    have t := G.tail_le_van (s := s) (i := i + Nat.card μ) (ball 0) fun r => le_sup_of_le_left (b := ball θ) (le_sup_left (b := sub ((G.disc r).rel κ)))
    rw [← low, E.act_mod]; refine le_antisymm (sup_le (le_trans ?_ (sup_le_sup_left t _)) le_sup_right) (sup_le_sup_right (E.mod_mono _ (.of_forall ?_)) _)
    · rw [← E.mod_deep]; refine E.mod_le_sup _ (.of_forall fun j F m => Submodule.mem_sup.2
        ⟨_, ⟨fun l => F ⟨Q.len i j + l, by have := le j; omega⟩, fun _ _ => m.2 _ trivial, rfl⟩, _, mem_deep.2 fun k h => ?_, add_sub_cancel ..⟩)
      rw [len_add_nat z] at h; rw [Pi.sub_apply, Plane.raise, raise_apply]; split_ifs with c
      exacts [by simp [c.1], by simpa using mem_deep.1 m.1 k (by omega)]
    rintro j _ ⟨F, m, rfl⟩; refine ⟨mem_deep.2 fun k h => ?_, mem_coeffs.2 fun k => ?_⟩ <;> rw [Plane.raise, raise_apply] <;> split_ifs
    exacts [by omega, rfl, m _ trivial, zero_mem _]
  rw [fib_act (E.red_op _) (lat_le_ball _), fib_lat, excess_image₂, Lax.map_pow, rank]; congr 1; ext x
  simp only [Lin.Map.mem_preimage, Lin.Sub.mem_finsetInf, window, Acts.window, ← E.res_raise z, tail_ball, fib_sup (lat_le_ball _), fib_lat, fib_sub, red_deep z',
    sup_comm (𝒜.res.deep ..)]
  refine forall₂_congr fun r _ => ?_
  choose u v a b using fun j => exists_ev_raise (π := G.π j) (a := G.y r j) (Nat.div_le_self (E.var.Q j) n) (le j)
  constructor <;> intro m
  · convert G.mulPoly_mem fit z' le_rfl (u := u) (by simp) m using 1; simp only [E.res_comp]; exact DFunLike.congr_fun (E.res_congr a) x
  · convert G.mulPoly_mem fit z' le_rfl (u := v) (by simp) m using 1; simp only [E.res_comp]; exact DFunLike.congr_fun (E.res_congr b) x

end Mesh
end RankTwoForms.Component.JetRanks
