import Gln.Reciprocity.FontaineMazur.JetTransfer.Defs

open Finset Filter Topology MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

variable {Λ : DepthSpace} {G : Ground Λ} {T : Type}

section Lattice
variable {L : Type*} [CompleteMetricLattice L] {X X' N : L} {s : Finset T} {U V : T → L}

theorem relVal_le_split (le : X' ≤ X) (le' : X' ≤ N) (B : L) : relVal X N ≤ relVal X (X' ⊔ B) + relVal (X ⊓ B) N := by
  have := relVal_triangle X ((X' ⊔ B) ⊓ X) N
  rwa [relVal_inf_eq_of_le le_rfl, sup_inf_assoc_of_le _ le, sup_comm X' (B ⊓ X), relVal_sup_eq_of_le le', inf_comm] at this

theorem val_sup_sub (le : X' ≤ X) (N : L) : val (N ⊔ X) - val (N ⊔ X') = relVal X (N ⊔ X') := by
  rw [relVal_eq_val_sup_sub, sup_left_comm, sup_of_le_left le]

def dependence (s : Finset T) (U : T → L) : ℝ := ∑ γ ∈ s, (val (⊤ : L) - val (U γ)) - (val (⊤ : L) - val (s.inf U))

@[simp] theorem dependence_empty : dependence ∅ U = 0 := by simp [dependence]

theorem dependence_cons {γ : T} (h : γ ∉ s) :
    dependence (s.cons γ h) U = dependence s U + (val (⊤ : L) - val (U γ ⊔ s.inf U)) := by
  simp only [dependence, sum_cons, inf_cons]
  linarith [val_sup_add_val_inf (U γ) (s.inf U)]

theorem dependence_anti (le : ∀ γ ∈ s, U γ ≤ V γ) : dependence s V ≤ dependence s U := by
  induction s using cons_induction with
  | empty => simp
  | cons γ s h ih =>
    rw [forall_mem_cons] at le
    simp only [dependence_cons]
    linarith [ih le.2, val_mono (sup_le_sup le.1 (inf_mono_fun le.2))]

theorem dependence_nonneg : 0 ≤ dependence s U :=
  le_trans (by simp [dependence]) (dependence_anti (V := fun _ => ⊤) fun _ _ => le_top)

theorem dependence_map (f : BoundedLatticeHom L L) (h : ∀ X, val (f X) = val X) :
    dependence s (fun γ => f (U γ)) = dependence s U := by
  simp only [dependence, h, ← h (s.inf U), map_finset_inf, Function.comp_def]

end Lattice

section Reduce
variable {δ : Λ} (h : 0 < δ) (Γ A X X' Y : G.Sub)

theorem val_sub_top : val (⊤ : G.Sub) = 1 := G.dim_eq

include h in
theorem depth_smul_pos {t : ℝ} (pos : 0 < t) : 0 < t • δ := (smul_nonneg pos.le h.le).lt_of_ne' (smul_ne_zero pos.ne' h.ne')

theorem val_red_top : val (⊤ : G.Red h) = 1 := by simp

theorem cod_eq : cod δ X Y = 1 - val (G.reduce h X ⊔ G.reduce h Y) := by
  rw [cod, Bundle.val_reduce_sup_reduce]; ring

include h in
theorem le_cod : 1 - val (X ⊔ Y) ≤ cod δ X Y :=
  le_add_of_nonneg_right (div_nonneg (contact_nonneg h.le ..) (size_pos h).le)

include h in
theorem cod_anti {X Y : G.Sub} (le : X ≤ Y) : cod δ Γ Y ≤ cod δ Γ X := by
  rw [cod_eq h, cod_eq h]
  exact sub_le_sub_left (val_mono (sup_le_sup_left (Bundle.reduce_mono h le) _)) _

include h in
theorem cod_smul_le {s t : ℝ} (pos : 0 < s) (le : s ≤ t) : cod (t • δ) X Y ≤ cod (s • δ) X Y := by
  have := contact_smul_le (smul_nonneg pos.le h.le) ((one_le_div pos).2 le) X Y
  have := size_pos h
  have := pos.trans_le le
  simp only [smul_smul, div_mul_cancel₀ _ pos.ne', cod, size_smul] at *
  grw [‹contact _ _ _ ≤ _›]
  exact le_of_eq (by field_simp)

include h in
theorem contact_factors : contact δ (G.tensor.left X) (G.tensor.right Y) = 0 := by
  have := G.tensor.val_reduce_inf_redRight h (G.reduce h Y) X
  rw [← Tensor.reduce_right, Bundle.val_reduce_inf_reduce] at this
  simpa [(size_pos h).ne'] using this

theorem reduce_left_sup : G.reduce h (G.tensor.left X ⊔ G.tensor.right Y) =
    G.reduce h (G.tensor.left X) ⊔ G.reduce h (G.tensor.right Y) := Bundle.reduce_sup h (contact_factors h X Y)

theorem reduce_left_inf : G.reduce h (G.tensor.left X ⊓ G.tensor.right Y) =
    G.reduce h (G.tensor.left X) ⊓ G.reduce h (G.tensor.right Y) := Bundle.reduce_inf h (contact_factors h X Y)

theorem miss_eq : miss δ Γ A X X' = relVal (G.reduce h (G.tensor.left X) ⊓ G.reduce h (G.tensor.right A))
    (G.reduce h Γ ⊔ G.reduce h (G.tensor.left X')) := by
  rw [← reduce_left_inf, Bundle.Red.relVal_eq]; rfl

theorem con_eq (s : Finset T) (U : T → G.Sub) :
    con δ s U = size δ * (dependence s (fun γ => G.reduce h (U γ)) - dependence s U) := by
  simp only [con, dif_pos h, dependence, Bundle.val_reduce, val_sub_top, val_red_top]; ring

end Reduce

namespace IsJets
variable [Fintype T] {a u t : ℝ} {J : T → ℝ → G.Sub} (hJ : IsJets a u J) (ha : 0 ≤ a)
include hJ ha

theorem eq_top (γ : T) (le : t ≤ 0) : J γ t = ⊤ := by
  have : (univ.inf fun γ => J γ 0) = ⊤ :=
    eq_of_le_of_val_le le_top (by rw [hJ.val_inf (fun _ => 0) fun _ => ⟨le_rfl, ha⟩, val_sub_top]; simp)
  exact top_unique (this.ge.trans ((inf_le (mem_univ γ)).trans (hJ.antitone γ le)))

theorem val_finset (s : Finset T) (t : T → ℝ) (mem : ∀ γ, t γ ∈ Set.Icc 0 a) :
    val (s.inf fun γ => J γ (t γ)) = 1 - u * ∑ γ ∈ s, t γ := by
  classical
  simpa [apply_ite, hJ.eq_top ha _ le_rfl, inf_ite] using
    hJ.val_inf (fun γ => if γ ∈ s then t γ else 0) fun γ => by split_ifs; exacts [mem γ, ⟨le_rfl, ha⟩]

theorem val_full (s : Finset T) : val (s.inf (J · a)) = 1 - u * (#s * a) := by
  simpa using hJ.val_finset ha s (fun _ => a) fun _ => ⟨ha, le_rfl⟩

theorem val_max (γ : T) (le : t ≤ a) : val (J γ t) = 1 - u * max t 0 := by
  obtain h | h := le_total t 0
  · simp [hJ.eq_top ha γ h, h]
  · simpa [h] using hJ.val_finset ha {γ} (fun _ => t) fun _ => ⟨h, le⟩

omit ha in
theorem val_eq (γ : T) (nonneg : 0 ≤ t) (le : t ≤ a) : val (J γ t) = 1 - u * t := by
  rw [hJ.val_max (nonneg.trans le) γ le, max_eq_left nonneg]

theorem dependence_eq (s : Finset T) (f : BoundedLatticeHom G.Sub G.Sub) (hf : ∀ X, val (f X) = val X) {U : T → G.Sub}
    (le : ∀ γ, f (J γ a) ≤ U γ) : dependence s U = 0 := by
  refine le_antisymm ((dependence_anti fun γ _ => le γ).trans_eq ?_) dependence_nonneg
  rw [dependence_map f hf, dependence, hJ.val_full ha]
  simp [hJ.val_eq _ ha le_rfl]
  ring

end IsJets

theorem Generates.mono {δ : Λ} {a u ε ε' : ℝ} {s : Finset T} {J Γ} {A : T → G.Sub} (h : Generates δ a u ε s J Γ A)
    (hu : 0 ≤ u) (le : ε ≤ ε') : Generates δ a u ε' s J Γ A := fun f c step => (h f c step).trans (by gcongr)

end FontaineMazurTheory.Transfer
