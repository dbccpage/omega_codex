import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.RowComparison
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Fibre

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Polynomial Points.Grid
open Integers.Orbits (Ordinary)
open GaussianFoundations.Motives (Qbar)
open Module (End)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {B : Primes τ} {𝒜 : Ordinary Q R K} {M n : ℕ}
  {E : Plane B 𝒜 M} {ι κ μ ρ γ : Type} [Finite ι] [Finite κ] [Finite μ] {ε : ℝ} {i : ℝ}

section
variable {f : K.Map ι κ} (o : Function.Surjective f) (X Y : K.Mod κ)
include o

theorem act_preact : f.act (f.submodulePreimage X) = X := by
  have := act_inf_preact f (sub ⊤) X; rw [act_sub, ← Lin.Map.range, f.surjective_iff.1 o] at this; simpa

theorem preact_sup : f.submodulePreimage (X ⊔ Y) = f.submodulePreimage X ⊔ f.submodulePreimage Y := by rw [← preact_sup_act, act_preact o]

end

theorem rk_preimage {L : Lin} [Ranked L] {f : L.Map ι κ} (b : Function.Bijective f) (X) : rk (f.preimage X) = rk X := by
  rw [← f.rk_image_eq _ b.1, f.image_preimage, f.surjective_iff.1 b.2, top_inf_eq]

theorem preact_inf (f : K.Map ι κ) (X Y) : f.submodulePreimage (X ⊓ Y) = f.submodulePreimage X ⊓ f.submodulePreimage Y := Lin.Map.preimage_inf ..

theorem Plane.exists_commute {φ : K.Map Unit Unit} (b : Function.Bijective φ) (o : On E.allᶜ φ.graph) : ∃ Φ : K.Map κ κ, Function.Bijective Φ ∧
    (∀ Y : K.Mod Unit, Φ.submodulePreimage (Y.pow κ) = (φ.submodulePreimage Y).pow κ) ∧ ∀ a X, Φ.submodulePreimage ((E.op a).submodulePreimage X) = (E.op a).submodulePreimage (Φ.submodulePreimage X) := by
  let Φ : K.Map κ κ := .comp (.ofMat (.pull (·, ()))) (.comp (φ.right κ) (.ofMat (.pull Prod.fst)))
  have e (x) : Φ x = fun k => φ (fun _ => x k) () := by simp [Φ]
  refine ⟨Φ, funext e ▸ ((Equiv.funUnique Unit _).bijective.comp (b.comp (Equiv.funUnique Unit _).symm.bijective)).comp_left,
    fun Y => by ext; simp [mem_preact, Φ], fun a X => ?_⟩
  rw [← preact_comp, ← preact_comp]; congr 1; ext x : 1
  have := mem_of_rk_tens (Tensor.rk_tens o (On.mono (E.on_op a) (by simp))) (Lin.Map.rel_graph (f := E.op a) (x := x).2 rfl)
  simpa [e] using Lin.Map.mem_graph.1 this

namespace Disc
variable [Fintype γ] [PolyClosed R] [Q.Linear] (G : Disc E γ ε)

theorem count_preact {φ : K.Map Unit Unit} (b : Function.Bijective φ) (o : On E.allᶜ φ.graph) (N) :
    count κ ({ G with A := (φ.preimage <| G.A ·) } : Disc E γ ε) (φ.submodulePreimage N) i = G.count κ N i := by
  obtain ⟨Φ, b, p, c⟩ := E.exists_commute (κ := κ) b o
  have d : Φ.submodulePreimage (sub (𝒜.deep κ i)) = sub (𝒜.deep κ i) := by
    rw [Acts.deep, E.cut_eq, ← preact_sub, c, preact_sub Φ, ← Lin.Map.ker, Φ.injective_iff.1 b.1]
  rw [count.eq_1 _ G, ← act_preact b.2 (N.pow κ), ← gens_preact]
  simp only [count, tail, rel, cond, Hom.map_finsetInf, preact_sup b.2, preact_inf, preact_finsetInf, d]
  simp only [← preact_sub, c, Lax.map_pow, p]

theorem count_eq [g : G.Good] {π : B.Num} (h : ∀ᶠ j in τ.𝒰, Associated (π j) (B.p j : ℕ)) (N) [Avoids E.all N] [Bounded N] [Full N] : count κ ({ G with π } : Disc E γ ε) N i = G.count κ N i := by
  have le (G : Disc E γ ε) [g : G.Good] (π : B.Num) [k : Good ({ G with π } : Disc E γ ε)] : G.count κ N i ≤ count κ ({ G with π } : Disc E γ ε) N i := by
    obtain ⟨u, e⟩ := skolem.1 ((g.prime.and k.prime).mono fun _ h => (h.1.trans h.2.symm).dvd)
    obtain ⟨v, f⟩ := skolem.1 ((g.prime.and k.prime).mono fun _ h => (h.2.trans h.1.symm).dvd)
    let a (u : B.Num) : E.Maps κ κ := fun j => .pi fun l => u j ^ l.1 • .proj l
    have : N.pow κ ≤ (E.op (a u)).act (N.pow κ) := by
      rw [← E.mod_range, ← E.mod_top]; apply E.mod_mono; filter_upwards [e, f, g.prime] with j e f o F _
      have : u j * v j = 1 := mul_left_cancel₀ (o.ne_zero_iff.2 (mod_cast (B.p j).2.ne_zero)) (by rw [← mul_assoc, ← e, ← f, mul_one])
      exact ⟨a v j F, funext fun l => by simp [a, smul_smul, ← mul_pow, this]⟩
    refine (gens_mono this le_rfl (.trans_le within_of_full le_sup_right)).trans (gens_preact.ge.trans (gens_anti _ (act_le_iff.1 ?_)))
    rw [act_sup, ← E.mod_deep]; refine sup_le_sup (E.act_mod_le N (by simp +contextual [a])) (act_le_iff.2 (le_of_eq ?_))
    simp only [rel, Hom.map_finsetInf, preact_finsetInf, cond_eq, ← preact_comp, E.op_comp]
    refine inf_congr rfl fun c _ => congrArg (Lin.Map.submodulePreimage · _) (E.op_congr (e.mono fun j e F => funext fun l => ?_))
    simp only [LinearMap.comp_apply, ofOper, ofMatrix_apply, Matrix.of_apply, valAt_apply, X_pow_comp, mul_pow (C _), ← C_pow]
    simp [← smul_eq_C_mul, smul_modByMonic, a, smul_smul, show π j = _ from e, mul_pow, mul_right_comm, -map_pow, -map_mul]
  have : Good ({ G with π } : Disc E γ ε) := ⟨g.pos, h, g.apart, g.off⟩
  exact le_antisymm (le ({ G with π } : Disc E γ ε) G.π) (le G π)

theorem count_mono {i'} (N) (l : i ≤ i') : G.count κ N i ≤ G.count κ N i' := gens_anti _ (by unfold tail; gcongr)

theorem count_ball (z : 0 ≤ i) : G.count κ (ball 0) i = 𝒜.res.count (red (G.rel κ)) i := by
  rw [count, ball_pow, gens_ball, lead_zero, tail_ball, fib_sup (lat_le_ball _), fib_lat, fib_sub, red_deep z, Acts.count_eq, sup_comm]

theorem cond_eq_cond {c} {z : τ → Qbar} (p : 0 ≤ ε) (m : (fun j => C (z j)) ∈ Integers.Orbits.powerSeqs R) (e : ∀ᶠ j in τ.𝒰, z j = LocalRingAtPrime.toQbar _ (G.π j * G.ζ c j)) :
    G.cond κ c = 𝒜.cond κ (fun j => (X - C (z j)) ^ Q.len ε j) (G.A c) :=
  congrArg (Lin.Map.preimage · _) (E.oper_eq (Integers.Orbits.isMonic_pow m (Q.ratio_len p)).rem _ (e.mono fun j e n => by
    rw [map_modByMonic _ ((monic_X_sub_C _).pow _)]; simp [e])).symm

theorem rel_eq (x : Integers.Orbits.Row γ 𝒜) {D : γ →₀ ℝ} (p : 0 < ε) (h : ∀ c, D c = ε) (e : ∀ c, ∀ᶠ j in τ.𝒰, x.pt c j = LocalRingAtPrime.toQbar _ (G.π j * G.ζ c j)) :
    G.rel κ = x.relations κ G.A D := by
  rw [rel, Integers.Orbits.Row.relations]; exact inf_congr (by ext; simp [h, p.ne']) fun c _ => by rw [G.cond_eq_cond p.le (x.pt_mem c) (e c), h]; unfold Integers.Orbits.Row.root; rfl

theorem inf_cond_le [G.Good] {θ Θ} (fit : Fintype.card γ * ε ≤ Nat.card κ) (l : θ + Fintype.card γ * ε * E.unit ≤ Θ) :
    (univ.inf fun c => ball Θ ⊔ sub (G.cond κ c)) ≤ ball θ ⊔ sub (G.rel κ) := by
  refine le_trans (Finset.inf_mono_fun fun c _ => sup_le ?_ ?_) (((G.level_mono (ball 0) subset_rfl l).trans (G.level_le _ le_rfl fit)).trans (by simp))
  · exact act_le_iff.1 ((E.act_ball ..).trans (by rw [← ball_pow]; gcongr; simp))
  · rw [cond_eq]; gcongr; exact le_sup_right

end Disc

theorem Mesh.rank_map [Fintype γ] {ρ' : Type} {s w} (H : Mesh E ρ' γ n ε) (G : Mesh E ρ γ n ε) (e : ρ' ↪ ρ) (h : H = ⟨G.π, (G.y <| e ·), G.x, (G.A <| e ·)⟩) :
    H.rank μ (H.window κ μ i) w s = G.rank μ (G.window κ μ i) w (s.map e) := by rw [h, rank, rank, inf_map]; rfl

end RankTwoForms.Component.JetRanks
