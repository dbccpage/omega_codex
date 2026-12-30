import Gln.GaussianModel.RankTwo.Leaf.Columns.AuxiliaryFactors
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ChangeOfBasis

noncomputable section
namespace RankTwoForms.Leaf.Column.Setting
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Congruence Rows MeasureTheory
open Lattices hiding move Lat

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {A A' : G × Pt → K.Sub Unit}
  {I R : G × Pt → K.Sub Unit} {M Λ : K.Mod Unit} {r v n n' ϱ : ℝ} {S : Set Site}

theorem System.aux (h : T.System A r n) (a : T.Aux R ϱ n' Λ S) (o : ∀ z, On Sᶜ (A z)) : T.System (fun z => A z ⊔ R z) (r * ϱ) (n + n') :=
  h.sup a.1 o (by simpa using a.3)

theorem Sized.rebased {C} (h : T.Sized C v fun _ => n) : T.Rebased (T.V.tube C) v n := 
  ⟨C, 1, ball 0, ⟨relOfMat 1, by simpa using (graphIso_refl (⊤ : K.Sub Unit)).1, by simpa using (graphIso_refl (⊤ : K.Sub Unit)).2, by ext; simp⟩, h, .refl _,
    by ext; simp⟩

namespace Rebased

theorem mono (h : T.Rebased I v n) (l : n ≤ n') : T.Rebased I v n' :=
  have ⟨C, σ, Λ, b, s, i⟩ := h; ⟨C, σ, Λ, b, ⟨s.pos, s.rank, s.sharp.mono (.of_forall fun _ => l)⟩, i⟩

theorem copy (h : T.Rebased I v n) (g) : T.Rebased (fun z => perm g (I z)) v n := by
  obtain ⟨C, σ, Λ, b, s, w, rfl⟩ := h
  have i := b.iso.hom (perm g).toHom
  exact ⟨C, g * σ, move g Λ, ⟨perm g b.rel, by simpa using i.1, by simpa using i.2, by simpa using congrArg (move g ·) b.image⟩, s, lattice_move w g,
    by simp [perm_mul]⟩

theorem exists_iso (h : T.Rebased I v n) :
    ∃ C, ∃ Φ : K.Sub (Unit ⊕ Unit), T.System C v n ∧ GraphIso Φ ⊥ ⊤ ⊥ ⊤ ∧ (∀ z, Φ.relImage (I z) = C z) ∧ (sub Φ).relImage (ball 0) ≋ ball 0 := by
  obtain ⟨C, σ, Λ, b, s, w, rfl⟩ := h
  have i : GraphIso b.rel ⊥ ⊤ ⊥ ⊤ := by simpa [w.span_eq, w.core_eq] using b.iso
  exact ⟨_, _, s.system.copy σ, i, by simp [i.relImage_relPreimage], by rwa [b.image]⟩

theorem isSystem (h : T.Rebased I v n) : IsSystem T.𝒰 (T.S.point T.ρ) ⊤ I v := by
  obtain ⟨_, Φ, ⟨X, σ, _, s, -, -, rfl⟩, i, e, -⟩ := h.exists_iso
  have k := Tube.isSystem T.V X (T.generic T.ρ) s.pos s.rank
  have a z : exc ⊤ (I z) = exc ⊤ (T.V.tube X z) := by rw [← i.excess_relImage le_rfl bot_le, i.relImage_source, e]; simp [exc]
  have b z z' : dist (I z) (I z') = dist (T.V.tube X z) (T.V.tube X z') := by rw [← i.dist_relImage (by simp) (by simp)]; simp [e]
  exact ⟨by obtain ⟨_, _, _, _, -, -, rfl⟩ := h; infer_instance, by simpa only [TubeContinuous, b] using k.continuous, s.pos, by simpa only [a] using k.rank⟩

theorem straighten (i : T.Rebased I v n') (h : T.System A r n) (c : S.Countable) (o : ∀ z, On S (I z)) (a : ∀ z, On Sᶜ (A z)) (m : Lies Sᶜ M) :
    ∃ C Λ S, ∃ f : SupHom (K.Mod Unit) (K.Mod Unit), T.Aux C v n' Λ S ∧ (∀ z, On Sᶜ (A z)) ∧ Lies Sᶜ M ∧ (∀ L, Lies Sᶜ L → f L = L * Λ) ∧
      ∀ {L L'}, L ≲ L' → f L ≲ f L' ∧ ∀ P, tubeLen P (fun z => A z ⊔ I z) L L' = tubeLen P (fun z => A z ⊔ C z) (f L) (f L') := by
  obtain ⟨C, Φ, s, i, e, w⟩ := i.exists_iso
  obtain ⟨S₁, c₁, o₁⟩ := h.exists_on
  obtain ⟨S₂, c₂, o₂⟩ := exists_lies M
  obtain ⟨V, cV, d, oV⟩ := exists_lies_union S (sub Φ)
  obtain ⟨σ, f, d⟩ := exists_copy c cV (c₁.union c₂) d
  replace oV : On (S ∪ σ '' V) (perm σ Φ) := by simpa using Lies.copy oV f
  replace i : GraphIso (perm σ Φ) ⊥ ⊤ ⊥ ⊤ := by simpa using i.hom (perm σ).toHom
  replace e z : (perm σ Φ).relImage (I z) = perm σ (C z) := by simp [← e, On.fixed (o z) f]
  replace w : (sub (perm σ Φ)).relImage (ball 0) ≋ ball 0 := by simpa using lattice_move w σ
  generalize perm σ Φ = Φ at *
  let b : Basis ((sub Φ).relImage (ball 0)) (⊤ : K.Sub Unit) := ⟨Φ, i.1, i.2, rfl⟩
  have oA z : On (S ∪ σ '' V)ᶜ (A z) := by sites [a z, o₁ z]
  have fix {Z} (z : On (S ∪ σ '' V)ᶜ Z) : Φ.relImage Z = Z := by simpa [i.relImage_source] using relImage_inf_pow i (On.indep_compl oV z) ⊤
  refine ⟨_, (sub Φ).relImage (ball 0), S ∪ σ '' V, ⟨b.up, fun _ => b.sub_iso.relImage_sup (by simp)⟩,
    ⟨s.copy σ, c.union (cV.image σ), fun z => by rw [← e]; sites [o z], by sites, w⟩, oA, by sites, fun L l => ?_, fun {L L'} w => ⟨b.up_within w, fun P => ?_⟩⟩
  · change b.up L = _
    rw [mul_eq_smul, smul_relImage]
    simpa [Basis.up, b, ← span_le_iff] using (fix (Z := span L) (by sites)).le
  · ext g; refine Weight.congr _ fun q => ?_
    rw [← b.len_up (by simp)]
    refine congrArg _ ((b.sub_iso.relImage_sup (by simp) _).trans (congrArg _ ((b.up_sub _).trans ?_)))
    rw [i.relImage_sup le_top, fix (oA _), e]

theorem tame_len (i : T.Rebased I v n') (h : T.System A r n) (c : S.Countable) (o : ∀ z, On S (I z)) (a : ∀ z, On Sᶜ (A z)) (t) (L L' : K.Mod Unit)
    (w : L ≲ L' := by within) : Tame (tubeLen (T.S.point t) (fun z => A z ⊔ I z) L L') := by
  obtain ⟨C, Λ, S, f, x, o, -, -, e⟩ := i.straighten (M := ⊥) h c o a (by sites)
  rw [(e w).2]; exact (h.aux x o).tame_len _ _ _ (e w).1

end Rebased
end RankTwoForms.Leaf.Column.Setting
