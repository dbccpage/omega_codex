import Gln.GaussianModel.Ramanujan.Sheaf.Elements
import Gln.GaussianModel.Ramanujan.Variety.Points.Coherent
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Sections
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

namespace RamanujanBound.Average.Edge
open CategoryTheory Limits Variety Function

variable {k : Type} [Field k] {X : Variety k} {a b : X.A} (ha : a ∈ X.irr.radical) (hb : b ∈ X.irr.radical)
include ha hb

theorem bijective_of_regular {M : Type} [AddCommGroup M] [Module X.A M] (inj : IsSMulRegular M a)
    (reg : ∀ m m' : M, b • m = a • m' → ∃ w, a • w = m) : Bijective (X.toH M) := by
  have i : Injective (X.toH M) := (injective_iff_map_eq_zero _).2 fun m h =>
    let ⟨n, e⟩ := Ideal.radical_le_radical_iff.2 (mem_torsion_iff_radical.1 (toH_eq_zero.1 h)) ha
    (inj.pow n).right_eq_zero_of_smul e
  have i' : IsSMulRegular (X.H 0 M) a := .of_right_eq_zero_of_smul fun c h => (X.torsion_H M).le fun s hs => by
    obtain ⟨n, m, e⟩ := exists_toH_eq_pow_smul (Ideal.le_radical hs) c
    obtain rfl : m = 0 := inj.right_eq_zero_of_smul (i (by rw [map_smul, e, smul_comm, h]; simp))
    exact ⟨n, by simp [← e]⟩
  have key (m n : ℕ) (c : X.H 0 M) (h : ∃ y, X.toH M y = a ^ m • c) (h' : ∃ y, X.toH M y = b ^ n • c) : ∃ y, X.toH M y = c := by
    induction m generalizing c with
    | zero => simpa using h
    | succ m ih =>
      obtain ⟨z, hz⟩ := h'
      obtain ⟨y, hy⟩ := ih (a • c) (by rwa [← mul_smul, ← pow_succ]) ⟨a • z, by rw [map_smul, hz, smul_comm]⟩
      have reg (n : ℕ) : ∀ z, b ^ n • y = a • z → ∃ w, a • w = y := by
        induction n with
        | zero => exact fun z e => ⟨z, by simp [← e]⟩
        | succ n ih => exact fun z e => let ⟨w, q⟩ := reg (b ^ n • y) z (by rwa [← mul_smul, ← pow_succ']); ih w q.symm
      obtain ⟨w, rfl⟩ := reg n z (i (by rw [map_smul, map_smul, hy, hz, smul_comm]))
      exact ⟨w, i' (by simpa using hy)⟩
  exact ⟨i, fun c => key _ _ c (exists_toH_eq_pow_smul ha c).choose_spec (exists_toH_eq_pow_smul hb c).choose_spec⟩

theorem bijective_of_pullback {C : Type} [SmallCategory C] [Abelian C] {W : X.Sheaf C} {h : X.G} (ma : a ∈ X.deg h) (mb : b ∈ X.deg h)
    (mono : ∀ g, Mono (W.act g (h + g) a))
    (sq : ∀ g, IsPullback (W.act g (h + g) a) (W.act g (h + g) b) (W.act _ (h + (h + g)) b) (W.act _ _ a)) : Bijective (X.toH W.el) := by
  have part {x} (hx : x ∈ X.deg h) (g m) : W.part (FreydMitchellEmbedding C) (h + g) (x • m) = (FreydMitchellEmbedding C).map (W.act g _ x) (W.part _ g m) :=
    W.of_injective _ _ (by rw [← W.smul_of _ hx rfl, W.of_part, W.of_part, W.el.proj_add_smul hx])
  refine bijective_of_regular ha hb (fun m m' e => W.part_ext (FreydMitchellEmbedding C) fun g => ?_) fun m m' e =>
    W.el.mem_of_proj_mem (S := (LinearMap.lsmul X.A W.el a).range) fun g => ?_
  · exact (ModuleCat.mono_iff_injective ((FreydMitchellEmbedding C).map (W.act g (h + g) a))).1 inferInstance (by simpa [part ma] using congr(W.part _ (h + g) $e))
  · obtain ⟨g, rfl⟩ := add_left_surjective h g
    obtain ⟨w, q, -⟩ := Types.exists_of_isPullback (((sq g).map (FreydMitchellEmbedding C)).map (forget _)) (W.part (FreydMitchellEmbedding C) _ m) (W.part (FreydMitchellEmbedding C) _ m')
      ((part mb ..).symm.trans ((congrArg _ e).trans (part ma ..)))
    exact ⟨W.of _ _ w, by rw [LinearMap.lsmul_apply, W.smul_of _ ma rfl, ← W.of_part]; exact congrArg _ q⟩

end RamanujanBound.Average.Edge
