import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Subspace
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.Tables
import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Displacement.Main

namespace LanglandsGroupTheory.Hard
open GaussianFoundations GaussianFoundations.Galois Maass Finset Equiv
open Maass.Anchored (IsChart)
open Maass.Anchored.Displacement (Graph displacement displacement_mix isChart_mix)
open scoped BigOperators

variable {L : Lin} [Tensor L] {k : SubField L} {C ε δ : ℝ} {n b : ℕ} {α : Type} [Fintype α]

theorem displacement_diagonal {R : ℕ} {Q : Partition L (Perm (Fin R))} {U : L.Sub Unit} {S : Set Site} {P : Fin R → Set Site} {T : Fin R → Partition L α}
    {X : Fin R → Fin R → α → Graph L} (q : Q.In (On S)) (u : On S U) (x : ∀ i j c, On S (X i j c)) (off : ∀ i, Disjoint S (P i))
    (apart : Pairwise fun i i' => Disjoint (P i) (P i')) (t : ∀ i, (T i).In (On (P i))) (uniform : ∀ i a, rk (T i a) = (Fintype.card α : ℝ)⁻¹) :
    (displacement Q U fun i j => (T i).mix (X i j)) = 𝔼 c : Fin R → α, displacement Q U fun i j => X i j (c i) := by
  classical
  obtain ⟨E, o, e⟩ := Maass.HardSubspace₂.Permutations.exists_product apart t
  have O {ι : Type} [Finite ι] {Y : L.Sub ι} (y : On S Y) : E.Off Y := o.off_of_disjoint (Set.disjoint_iUnion_right.2 off) y
  have m i j : (T i).mix (X i j) = E.mix fun c => X i j (c i) := by
    have l a : E.map (· i) a ≤ T i a := by rw [Partition.map_apply]; exact Finset.sup_le fun c m => (mem_filter.1 m).2 ▸ (e c).2 i
    rw [E.mix_comp (· i) fun a => O (x i j a)]; congr 1
    exact Maass.Partition.ext fun a => (eq_of_le_of_rk_le (l a) ((sum_eq_sum_iff_of_le fun a _ => rk_mono (l a)).1 (by simp) a (mem_univ a)).ge).symm
  simp only [m]
  rw [displacement_mix (θ := fun c i j => X i j (c i)) (fun π => O (q π)) (O u) fun _ _ _ => O (x ..), Fintype.expect_eq_sum_div_card, sum_div]
  simp [(e _).1, uniform, inv_mul_eq_div]

theorem HardSubspace.exists_list (H : HardSubspace k C n ε) {S P : Set Site} {G : Fin H.R → α → Fin H.R → Graph L} {T : Fin H.R → Partition L α}
    {g : Fin H.R → Perm Site} (card : Fintype.card α = 2 ^ b) (cS : S.Countable) (cP : P.Countable) (d : Disjoint S P)
    (chart : ∀ i a j, IsChart (G i a j)) (on : ∀ i a j, On S (G i a j)) (onT : ∀ i, (T i).In (On P)) (uniform : ∀ i a, rk (T i a) = (Fintype.card α : ℝ)⁻¹)
    (near : ∀ i i' j, dist ((T i).mix (G i · j)) ((T i').mix (G i' · j)) ≤ δ)
    (off : ∀ j, Disjoint H.sites (g j '' S)) (apart : Pairwise fun j j' => Disjoint (g j '' S) (g j' '' S)) :
    ∃ c : Fin H.R → α, displacement H.Q H.U (fun i j => perm (g j) (G i (c i) j)) ≤ 2 * ε * b + C * √δ := by
  obtain ⟨h, c, new⟩ := exists_copies (Fin H.R) cS cP (H.countable.union (Set.countable_iUnion fun j => cS.image (g j))) d
  have sub j : g j '' S ⊆ H.sites ∪ ⋃ j, g j '' S := fun s m => .inr (Set.mem_iUnion_of_mem j m)
  have S_P j i := (new i).mono_left (sub j)
  have x i a j := On.image (on i a j) (g j)
  have t i' i := (onT i').copy (h i)
  let θ (s : Fin H.R → Fin H.R) i j := ((T (s i)).image (perm (h i))).mix fun a => perm (g j) (G (s i) a j)
  have mean s : displacement H.Q H.U (θ s) = _ := displacement_diagonal (H.Q_on.subset Set.subset_union_left) (On.inl H.U_on)
    (fun i j a => On.mono (x (s i) a j) (sub j)) new c.pairwise (fun i => t (s i) i) (by simp [uniform])
  have table s i j : IsChart (θ s i j) ∧ On (g j '' S ∪ h i '' P) (θ s i j) :=
    ⟨isChart_mix (fun _ => (chart ..).map _) fun _ => (t _ i).off_of_disjoint (S_P j i) (x ..), ((t _ i).subset Set.subset_union_right).mix fun _ => On.inl (x ..)⟩
  have := H.near (δ := δ) ⟨off, fun i => (new i).mono_left Set.subset_union_left, apart, c.pairwise, S_P⟩ (table id) (table fun _ => ⟨0, H.R_pos⟩) fun i j => by
    obtain ⟨f, fS, fP⟩ := Site.exists_glue₂ cS cP (g j) (h i) d (S_P j i)
    have a i' : (T i').image (perm f) = (T i').image (perm (h i)) := Maass.Partition.ext fun c => On.congr (onT i' c) fP
    have := near i ⟨0, H.R_pos⟩ j
    rw [← (perm f).dist_eq] at this
    simpa only [Partition.map_mix, a, On.congr (on ..) fS, θ, id] using this
  rw [mean, mean] at this
  have _ : Nonempty α := Fintype.card_pos_iff.1 (by simp [card])
  obtain ⟨c, -, l⟩ := exists_le_of_expect_le univ_nonempty (this.trans (add_le_add
    (H.diagonal (φ := fun j a => perm (g j) (G ⟨0, H.R_pos⟩ a j)) card off apart fun j a => ⟨(chart ..).map _, x ..⟩) le_rfl))
  exact ⟨c, l⟩

end LanglandsGroupTheory.Hard
