import Gln.GaussianModel.RankTwo.Multipliers.Jets.LineBundles
import Gln.GaussianModel.RankTwo.TameSystems.Norm.SubspaceTails

noncomputable section
namespace RankTwoForms.Jets
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Lin.Sub Filter Topology

section
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {G X : Sys Ω} {Λ : ℝ}

theorem sys_source_bot (N A : Ω.Sub Unit) : sys (sys N A).source ⊥ = sys N ⊥ :=
  (sys_eq_iff.2 <| (Sys.exists_perm N A).imp fun _ h => by simp [h]).symm

structure Trivial (k F : SubField Ω) (G : Sys Ω) : Prop extends G.Over k F where
  eq : G.rank = G.size

theorem Trivial.inf_eq (g : Trivial k F G) : G.source ⊓ G.kernel = ⊥ := by simpa [Sys.rank, Sys.size, excess_eq_rank_sub_rank_inf₂] using g.eq

theorem Trivial.hull_mul [Complete Ω] (g : Trivial k F G) (r : k.Rich) (x : k X.source) (l : 0 ≤ Λ) : (G * X).hull k Λ = X.hull k Λ := by
  rw [← G.sys_source, Sys.hull_mul_congr (A' := ⊥) g.source x l (by simp [g.inf_eq]), mul_comm]
  exact Sys.hull_mul_const r x (Sys.over_const g.source fun e => g.pos.ne' (by simp [Sys.rank, e])) l

end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {G X : ∀ n, Sys (Ω n)} {κ : I → ℝ} {a : Fin 2 → ℝ} {Λ : ℝ}

section
variable (g : ∀ᶠ n in 𝓕.𝒰, Trivial (𝓕.const n) (𝓕.field n) (G n))
include g

theorem box_trivial : 𝓕.Box G 0 := by
  have (i) (Λ : ℕ) : 𝓕.tilt G i Λ = 0 := (𝓕.lim_congr <| g.mono fun n g => by
    have l : 0 ≤ Λ * 𝓕.unit n := mul_nonneg Λ.cast_nonneg (𝓕.unit_pos n).le
    have : tiltHt (Λ * 𝓕.unit n) (⊥ : ((𝓕.term n).height i).L.Sub Unit) = 0 := by
      rw [← Norms.skewHt_self]
      exact ((Norms.skewHt_le l l (Class.bot _) ⊥).trans (by simp)).antisymm (Norms.skewHt_nonneg l l _)
    simp [Height.tilt, g.inf_eq, this]).trans (𝓕.lim_const 0)
  exact (Rational.even_zero ⟨g.mono fun _ g => g.toOver, by simp [this]⟩ (by simp [Varieties.deg, this])).box (i := 0) (by simp)

theorem hullIn_trivial (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) : 𝓕.hullIn (G * X) κ Λ = 𝓕.hullIn X κ Λ := 𝓕.lim_congr <| by
  filter_upwards [g, x] with n g x
  rw [Pi.mul_apply, g.hull_mul (𝓕.term n).rich x.source (mul_nonneg l (p n).le)]

theorem cls_trivial (x : 𝓕.Rational X) : 𝓕.cls (G * X) = 𝓕.cls X := by simp [cls_mul (box_trivial g).even.rational x, (box_trivial g).cls_eq]

theorem isPad_trivial (x : 𝓕.IsPad X κ a) : 𝓕.IsPad (G * X) κ a := by
  have o := x.box.even.over
  refine ⟨x.pos, x.unit_pos, by simpa using (box_trivial g).mul x.box, (hullIn_trivial g o x.unit_pos (Finset.prod_pos fun i _ => x.pos i).le).trans x.full, fun ε e => ?_⟩
  filter_upwards [g, o, x.absorbed ε e] with n g o ⟨V, t, p, v, h⟩
  have l := (mul_pos (x.unit_pos n) (Finset.prod_pos (s := .univ) fun i _ => p i)).le
  have {Λ} := g.hull_mul (Λ := Λ) (𝓕.term n).rich (o.mul (.prod (s := .univ) fun i _ => v.over i)).source
  exact ⟨V, t, p, v, by rwa [Pi.mul_apply, mul_assoc, this l, this (by linarith)]⟩

theorem counts_trivial {T T' : 𝓕.Frame} (e : T'.sys = G * T.sys) (k : T'.κ = T.κ) (x : T.Counts X) : T'.Counts X := ⟨x.line, fun l => by
  have r := (T.line.mul x.line).rational
  rw [e, k, mul_assoc, hullIn_trivial g r.over T.isPad.unit_pos l, cls_trivial g r, x.hull l]⟩

end

theorem rational_source (x : 𝓕.Over X) : 𝓕.Rational fun n => sys (X n).source ⊥ :=
  (box_trivial <| x.mono fun _ x => ⟨Sys.over_const x.source fun e => x.pos.ne' (by simp [Sys.rank, e]), by simp⟩).even.rational

@[simps] def twist (T : 𝓕.Frame) (g : ∀ n, Trivial (𝓕.const n) (𝓕.field n) (G n)) : 𝓕.Frame where
  sys := G * T.sys
  κ := T.κ
  isPad := isPad_trivial (.of_forall g) T.isPad
  swallows := by
    obtain ⟨k, B, p, b, h⟩ := T.swallows
    refine ⟨k, B, p, b, fun Λ l => ?_⟩
    rw [mul_assoc, hullIn_trivial (.of_forall g) (T.line.over.mul (b.box p).even.over) (fun n => mul_pos (T.isPad.unit_pos n) (by have := p n; positivity)) l]
    exact h Λ l
  «over» n := (g n).toOver.mul (T.over n)
  split δ d := by
    obtain ⟨P, F, t, l, p, f, h⟩ := T.split δ d
    exact ⟨_, F, t, l, isPad_trivial (.of_forall g) p, f, h.mono fun _ h => by simp [mul_assoc, h]⟩

end RankTwoForms.Jets
