import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField
import Gln.GaussianModel.SteinbergRankThree.Surface.Frames
import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {I J : Type} {N N' : Ω.Sub Unit} {X X' : J → Ω.Sub Unit} {δ : ℝ}

theorem _root_.Maass.NearIso.finsetInf [Fintype J] {k : SubField Ω} (h : NearIso k δ N X N' X') (p : 0 ≤ δ) (s : I → Finset J) :
    NearIso k (Fintype.card J * δ) N (fun i => N ⊓ (s i).inf X) N' fun i => N' ⊓ (s i).inf X' := nearIso_iff.2 fun R c => by
  obtain ⟨Q, Q', Θ, q, q', w⟩ := nearIso_iff.1 h R c
  have (s : Finset J) : dist (Θ.relImage (N ⊓ s.inf X ⊓ Q)) (N' ⊓ s.inf X' ⊓ Q') ≤ #s * δ * rk (N ⊓ Q) := by
    induction s using Finset.cons_induction with
    | empty => simp [w.iso.relImage_source]
    | cons j s _ h =>
      grw [inf_cons, inf_cons, inf_left_comm N, inf_left_comm N', inf_inf_distrib_right (X j), inf_inf_distrib_right (X' j),
        w.iso.relImage_inf bot_le, dist_inf_inf, h, w.near j, card_cons]
      exact le_of_eq (by push_cast; ring)
  exact ⟨_, _, _, q, q', w.mem, w.ne, w.iso, fun i => (this _).trans (by have := rk_nonneg (N ⊓ Q); gcongr; exact card_le_univ _)⟩

variable [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}

theorem _root_.Maass.NearIso.act [IsRich Ω] (h : NearIso v.const δ N X N' X') (x : ∀ j, v.field (X j)) (x' : ∀ j, v.field (X' j)) (g : J → G) :
    NearIso v.const δ N (fun j => v.act (g j) (X j)) N' fun j => v.act (g j) (X' j) := nearIso_iff.2 fun R c => by
  obtain ⟨Q, Q', Θ, o, o', w⟩ := nearIso_iff.1 h R c
  obtain ⟨q, q', t⟩ := w.mem
  refine ⟨_, _, _, o, o', w.mem, w.ne, w.iso, fun j => (w.near j).trans_eq' ?_⟩
  have a := v.field.inf (x j) (v.const_le q)
  rw [← (v.act (g j)).dist_eq (Class.relImage _ (v.const_le t) a) (v.field.inf (x' j) (v.const_le q'))]
  simp [PHom.map_relImage, PHom.map_inf, v.act_const, x, x', q, q', t, a, v.const_le q, v.const_le q', v.const_le t]

theorem exists_small_cells [Fintype I] (ψ : I → Profile G) {V : Set G} (n : V ∈ 𝓝 1) : ∃ (J : Type) (_ : Fintype J) (χ : J → Profile G) (g : J → G)
    (s : I → Finset J), (∀ j, χ j ≠ 0 ∧ tsupport (χ j) ⊆ V ∧ ∃ i, (χ j).peak ≤ (ψ i).peak) ∧ ∀ i, ((s i).sup fun j => (χ j).about (g j)) = ψ i := by
  classical
  choose k χ g small e using fun i => (ψ i).exists_sup_about n
  refine ⟨{p : Σ i, Fin (k i) // χ p.1 p.2 ≠ 0}, inferInstance, fun p => χ _ p.1.2, fun p => g _ p.1.2, fun i => {p | p.1.1 = i},
    fun p => ⟨p.2, (small ..).1, _, (small ..).2⟩, fun i => Eq.trans (le_antisymm (Finset.sup_le ?_) (Finset.sup_le fun j _ => ?_)) (e i)⟩
  · rintro ⟨⟨a, j⟩, _⟩ m
    obtain rfl : a = i := by simpa using m
    exact le_sup_of_le (mem_univ j) le_rfl
  · by_cases z : χ i j = 0
    · simp [z]
    · exact le_sup_of_le (b := ⟨⟨i, j⟩, z⟩) (by simp) le_rfl

end SteinbergRankThree
