import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.Defs
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

namespace RankTwoForms.Integers
open GaussianFoundations hiding red
open GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {θ : ℝ} {b : K.Map μ κ} {J : K.Sub κ}

theorem len_preact {M : K.Mod μ} {Z : K.Mod κ} (w : b.act M ≲ Z) : len M (b.submodulePreimage Z) = len (b.act M) Z := by
  have k : sub b.ker ≤ b.submodulePreimage Z := by rw [← preact_sub]; gcongr; simp
  have v : M ≲ b.submodulePreimage Z := w.imp fun t h => by rwa [← act_le_iff, act_twist]
  rw [← len_inf _ Z, ← act_inf_preact, len_act_act _ _ _ ((Within.rfl.inf v).trans_le le_sup_left)]
  exact len_congr_right (by order)

theorem le_preact (e : b.act (ball 0) ≤ ball 0) (J : K.Sub κ) (θ : ℝ) : sub (b.preimage J) ⊔ ball θ ≤ b.submodulePreimage (sub J ⊔ ball θ) := by
  grw [← act_le_iff, act_sup, act_ball, e, act_sub, Lin.Map.image_preimage, inf_le_right, twist_ball, add_zero]

theorem len_preact_preimage (e : b.act (ball 0) = lat b.range) (J : K.Sub κ) (p : 0 < θ) :
    len (ball 0 ⊓ b.submodulePreimage (sub J ⊔ ball θ)) (lat (b.preimage J) ⊔ ball θ) = θ * (exc b.range J - excMod θ b.range J) := by
  have l := le_preact (e.trans_le (lat_le_ball _)) J θ
  have a := len_eq_of_le_right (ball 0) ((sup_le_sup_right (lat_le_sub _) _).trans l)
  have c := len_eq_of_le_left (lat_le_ball (b.preimage J)) (ball θ)
  rw [len_preact (by rw [e]; within), e, ← mul_excMod _ _] at a
  rw [len_ball_ball p.le, len_lat_ball _ p.le, Lin.Map.rk_preimage] at c
  linarith

@[simp] theorem rel_fraction {L : Lin} {a : L.Map μ κ} {c : L.Map ι κ} {J x y} : (fraction a c J).Rel x y ↔ a x - c y ∈ J := by
  simp [fraction, Lin.Sub.Rel, sub_eq_add_neg]

@[simp] theorem map_fraction {L L' : Lin} (φ : Hom L L') (a : L.Map μ κ) (c : L.Map ι κ) (J) :
    φ (fraction a c J) = fraction (φ.onMap a) (φ.onMap c) (φ J) := by simp [fraction]

theorem range_copair {L : Lin} (a : L.Map μ κ) (c : L.Map ι κ) : (a.copair (-c)).range = a.range ⊔ c.range := by
  have : (-c).range = c.range := by ext; simpa using ⟨fun ⟨x, h⟩ => ⟨-x, by simpa⟩, fun ⟨x, h⟩ => ⟨-x, by simpa⟩⟩
  rw [← this, Lin.Sub.sup_eq_map, ← Lin.Map.image_prod]; simp [Lin.Map.copair, Lin.Map.range]

theorem exists_integral_graph {X : K.Sub (μ ⊕ ι)} (r : rk X ≤ Nat.card μ) (h : ball 0 ≤ (lat X).map .fst ⊔ ball 1) :
    ∃ a : K.Map μ ι, a.graph = X ∧ a.act (ball 0) = (lat X).map .snd := by
  replace h : ball 0 ≤ (lat X).map .fst := nakayama (t := 1) (by simpa) one_pos
  have t : X.map .fst = ⊤ := by simpa using span.mono h
  have k : X ⊓ Lin.Sub.ker .fst = ⊥ := by have := rk_exact .fst X; rw [t, rk_top] at this; exact rk_eq_zero.1 (by linarith [rk_nonneg (X ⊓ Lin.Sub.ker .fst)])
  let a := Lin.Map.ofGraph X t (by have := congr(Lin.Sub.comap .inr $k); ext y; simpa [funext_iff] using congr(y ∈ $this))
  have e : a.graph = X := by simp [a]
  refine ⟨a, e, ?_⟩
  rw [h.antisymm (map_le_ball _ (lat_le_ball _)), ← e]
  ext; simp [mem_act, mem_map_fst, mem_map_snd, -Lin.Sub.mem_map, lat]; grind

end RankTwoForms.Integers
