import Gln.GaussianModel.Ramanujan.Lifting.IntersectionNumbers
import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.Main
import Gln.GaussianModel.Ramanujan.Cycles.Degree.Basic
import Gln.GaussianModel.Ramanujan.Field.Brackets.Main

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Variety Filter Topology

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {P : Variety k} {S : Set P.Point} {w w' : P.Mod → ℝ}

theorem exists_unit (F : Fld p) : ∃ W : F.spaces k, len W = 1 := by unfold Fld.spaces; exact ⟨_, @Space.len_W ..⟩

theorem rootEuler_twist (V : P.Mod) (g b : P.G) : (V.twist g).rootEuler p b = V.rootEuler p (b + g) := by
  have (N : P.Mod) := Mod.euler_congr (V.twistTensor N g).hom (.of_bijective (Mod.equiv (V.twistTensor N g)).bijective)
  simp only [Mod.rootEuler, this, Mod.euler_twist]

variable (p S) in
structure IsRoots (N : ℕ → P.Mod) : Prop where
  finite (n : ℕ) : Module.Finite P.A (N n)
  flat (n : ℕ) : P.FlatOn S (N n)
  rank (n : ℕ) : ∀ x ∈ S, x.freeRank (N n) = (p ^ n) ^ P.dim

variable (p S) in
def Tends (N : ℕ → P.Mod) (w w' : P.Mod → ℝ) : Prop :=
  ∀ x ∈ S, ∀ V : P.Mod, V.Over x → Tendsto (fun n => (((p : ℝ) ^ n) ^ P.dim)⁻¹ * w (V.tensor (N n))) (hyperfilter ℕ) (𝓝 (w' V))

variable [P.Projective]

theorem Tends.isWeight {N} (t : Tends p S N w w') (r : IsRoots p S N) (up : IsUpperSet S) (h : IsWeight S w) : IsWeight S w' :=
  have := r.finite
  have a (n) := h.tensor up (r.flat n)
  ⟨fun m o z => tendsto_nhds_unique (t _ m _ o) (by simp [(a _).null m o z]), fun f g m o i e s => tendsto_nhds_unique (t _ m _ o) (by
    simpa only [(a _).exact f g m o i e s, mul_add] using (t _ m _ (o.left ⟨f, g, i, e, s⟩)).add (t _ m _ (o.right ⟨f, g, i, e, s⟩))), fun _ _ _ => rfl⟩

theorem isWeight_euler (up : IsUpperSet S) : IsWeight S fun V : P.Mod => V.euler 0 :=
  .of_additive ((isAdditive_euler S 0).map (Int.castAddHom ℝ)) up fun _ _ _ _ => rfl

variable {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] {π : P.Covering Γ} {F : Fld p}

omit [P.Projective] in
theorem upper : IsUpperSet π.Z := fun _ _ l m => Covering.mem_Z_of_le m l

variable [PerfectField k] [P.Integral] [sm : π.Smooth]

theorem isRoots_push : IsRoots p π.Z fun n => (P.frobenius p n).push P.O :=
  ⟨inferInstance, sm.out.regular.flatOn_push_frobenius p, fun n x m => x.freeRank_push_frobenius p (sm.out.regular x m) n⟩

variable [π.Small] (Λ : π.Lamination 𝒞 F) (lef : P.WeakLefschetz₃ π.I)
include Λ lef

theorem tends_rootEuler : Tends p π.Z (fun n => (P.frobenius p n).push P.O) (·.euler 0) (·.rootEuler p 0) := fun _ z V o => by
  obtain ⟨_, _, -, H⟩ := Start.exists_standard lef Λ
  obtain ⟨W, one⟩ := exists_unit (k := k) F
  have S (e) := (H (Start.iterateFrobeniusInv k p e) ((p ^ e : ℕ) ^ P.dim)⁻¹ (by positivity) _ (F.spaces_over k)).some
  have := o.finite
  have t := (Start.seed S W).tendsto_euler sm.out (V := V) (Covering.onClosure z o).supp_subset 0
  simp only [show (Start.seed S W).size = 1 from one, mul_one] at t
  exact (tendsto_nhds_limUnder ⟨_, t⟩).congr fun _ => by simp [div_eq_inv_mul]

theorem isWeight_rootEuler : IsWeight π.Z fun V : P.Mod => V.rootEuler p 0 := (tends_rootEuler Λ lef).isWeight isRoots_push upper (isWeight_euler upper)

theorem additive_rootEuler : Variety.IsAdditive π.Z fun V : P.Mod => V.rootEuler p 0 := by
  obtain ⟨χ, add, val⟩ := (isWeight_rootEuler Λ lef).exists_additive
  have a (n) := (isAdditive_euler π.Z 0).tensor .of_finite ((isRoots_push (p := p) (π := π)).flat n)
  have e {V : P.Mod} (o : V.IsCoherentSupportedIn π.Z) : V.rootEuler p 0 = χ V := Tendsto.limUnder_eq <| by
    refine o.induction (fun N n => by simp [(a _).null n, add.null n]) (fun x m g => ?_) fun _ _ _ o e u v => ?_
    · simpa [val x (o.supp m) _ (x.over.twist g), div_eq_inv_mul] using tends_rootEuler Λ lef x (o.supp m) _ (x.over.twist g)
    · simpa only [(a _).ext o e, add.ext o e, Int.cast_add, add_div] using u.add v
  exact ⟨fun n => (e (.of_null n)).trans (add.null n), fun f g o i x s => by
    rw [e o, e (o.left ⟨f, g, i, x, s⟩), e (o.right ⟨f, g, i, x, s⟩), add.exact f g o i x s]⟩

end RamanujanBound.Lift
