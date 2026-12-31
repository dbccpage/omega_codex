import Gln.GaussianModel.MaassForms.Curve.Defs
import Gln.GaussianModel.Foundations.Flag.CompleteLattice

noncomputable section

namespace Maass.Frames

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Divisor

variable {k k' : Lin} [Tensor k] [Tensor k'] {G : HaarGroup} {P : Type} [MulAction G P] [LocallyFree G P]
  (T T' : Frame k G P) {E E' A B : Divisor G P} {ψ φ : Profile G}

theorem K_anti (h : E ≤ E') : T.K E' ≤ T.K E := by rw [← sup_eq_right.2 h, T.K_sup]; exact inf_le_left
theorem K_le (E) : T.K E ≤ T.K 0 := K_anti T E.nonneg
theorem K_add (h : Disjoint E E') : T.K (E + E') = T.K E ⊓ T.K E' := by rw [← sup_eq_add h, T.K_sup]

theorem rk_K_of_le (h : E.mass ≤ T.width) : rk (T.K E) = T.unit * (T.width - E.mass) := by
  rw [T.rk_K, max_eq_left (sub_nonneg.2 h)]

theorem K_inf (h : (E ⊔ E').mass ≤ T.width) : T.K (E ⊓ E') = T.K E ⊔ T.K E' := by
  refine (eq_of_le_of_rk_le (sup_le (K_anti T inf_le_left) (K_anti T inf_le_right)) ?_).symm
  have r {A} (l : A ≤ E ⊔ E') := rk_K_of_le T ((mass_mono l).trans h)
  have := rk_sup_add_inf (T.K E) (T.K E')
  rw [← T.K_sup, r le_rfl, r le_sup_left, r le_sup_right] at this
  rw [r inf_le_sup]; linear_combination -this - T.unit * mass_sup_add_inf E E'

theorem K_eq_bot : T.K E = ⊥ ↔ T.width ≤ E.mass := by rw [← rk_eq_zero, T.rk_K]; simp [T.unit_pos.ne']

theorem excess_kernel_le_mass (E E') : exc (T.K E) (T.K E') ≤ T.unit * (E' - E).mass := by
  have := mass_mono (sup_le le_self_add le_add_tsub : E ⊔ E' ≤ E + (E' - E))
  rw [excess_eq_rank_sub_rank_inf₂, ← T.K_sup, T.rk_K, T.rk_K, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ T.unit_pos.le
  rw [mass_add] at this; have := (E' - E).mass_nonneg; grind

theorem excess_kernel_about_le (ψ φ : Profile G) (x : P) : exc (T.K (ψ.about x)) (T.K (φ.about x)) ≤ T.unit * (φ - ψ).mass := by
  refine (excess_kernel_le_mass ..).trans (mul_le_mul_of_nonneg_left ?_ T.unit_pos.le)
  rw [← mass_about (φ - ψ) x]
  exact mass_mono (tsub_le_iff_left.2 (about_add ψ _ x ▸ about_mono le_add_tsub x))

theorem box_comm (A B) : T'.box T B A = T.box T' A B := by simp only [Frame.box]; ac_rfl
theorem box_le (A B) : T.box T' A B ≤ T.K 0 ⊓ T'.K 0 := sup_le (inf_le_inf_right _ (K_le ..)) (inf_le_inf_left _ (K_le ..))
theorem box_le_sup (A B) : T.box T' A B ≤ T.K A ⊔ T'.K B := sup_le_sup inf_le_left inf_le_right

section

variable {T T'} (d : Disjoint T.sites T'.sites)
include d

theorem indep_K (A B) : Indep (T.K A) (T'.K B) := On.indep (T.on_K A) (T'.on_K B) d

theorem sup_inf_K (A B E E') : (T.K A ⊔ T'.K B) ⊓ (T.K E ⊓ T'.K E') = T.K (E ⊔ A) ⊓ T'.K E' ⊔ T.K E ⊓ T'.K (E' ⊔ B) := by
  have i := indep_K d
  have p (Q : k.Sub Unit) : Q.pow Unit = Q := by ext x; simp [Unique.forall_iff]
  have s {X Y Q : k.Sub Unit} (h : Indep X Q) (h' : Indep Y Q) : X ⊓ (Y ⊔ Q) ≤ X ⊓ Y ⊔ Q := by
    have := inf_sup_pow h h'; rw [p] at this; rw [this]; exact inf_le_inf_right _ le_sup_left
  have a := s (i E B) (i A B)
  have b := s (i (E ⊔ A) E').symm (i (E ⊔ A) B).symm
  rw [← Frame.K_sup] at a b
  have l := K_anti T (le_sup_left : E ≤ E ⊔ A)
  have l' := K_anti T' (le_sup_left : E' ≤ E' ⊔ B)
  refine le_antisymm ?_ (by simp only [Frame.K_sup]; order)
  have e : (T'.K (E' ⊔ B) ⊔ T.K (E ⊔ A)) ⊓ T'.K E' ⊓ T.K E = T.K (E ⊔ A) ⊓ T'.K E' ⊔ T.K E ⊓ T'.K (E' ⊔ B) := by
    rw [sup_inf_assoc_of_le _ l', sup_comm, sup_inf_assoc_of_le _ (inf_le_left.trans l), inf_comm (T.K E)]
  rw [← e]; intro x h
  exact ⟨⟨b ⟨h.2.2, sup_comm (T.K _) _ |>.le (a ⟨h.2.1, h.1⟩)⟩, h.2.2⟩, h.2.1⟩

theorem excess_box_kernel_le (A B) : exc (T.box T' A B) (T'.K B) ≤ rk (T.K A) * (T'.unit * B.mass) := by
  refine (excess_sup_le₂ ..).trans ?_
  have := excess_kernel_le_mass T' 0 B
  rw [excess_of_ge₂ (K_le ..), tsub_zero] at this
  rw [excess_eq_zero₂.2 inf_le_right, add_zero, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (K_le T' B), (indep_K d ..).rk_inf, (indep_K d ..).rk_inf, ← mul_sub]
  exact mul_le_mul_of_nonneg_left this (rk_nonneg _)

end

variable [Complete k]

variable (P) in
abbrev Boxes (ψ : Profile G) := {p : Divisor G P × Divisor G P // IsBox ψ p.1 p.2}

theorem le_D {X} : X ≤ T.D T' ψ ↔ ∀ A B, IsBox ψ A B → X ≤ T.box T' A B := by
  unfold Frame.D
  exact Classical.epsilon_spec (p := fun D => ∀ X, X ≤ D ↔ ∀ A B, IsBox ψ A B → X ≤ T.box T' A B)
    ⟨GaussianFoundations.Flag.glb fun p : Boxes P ψ => T.box T' p.1.1 p.1.2, fun X =>
      ⟨fun l A B h => l.trans (GaussianFoundations.Flag.glb_le _ (⟨(A, B), h⟩ : Boxes P ψ)), fun h => GaussianFoundations.Flag.le_glb fun p => h _ _ p.2⟩⟩ X

theorem D_le_box (h : IsBox ψ A B) : T.D T' ψ ≤ T.box T' A B := (le_D T T').1 le_rfl A B h
theorem D_le (ψ) : T.D T' ψ ≤ T.K 0 ⊓ T'.K 0 := (D_le_box T T' (A := 0) (B := 0) (by simp [IsBox])).trans (box_le ..)

theorem tendsto_D (ψ) : Tendsto (fun s : Finset (Boxes P ψ) => s.inf fun p => T.box T' p.1.1 p.1.2) atTop (𝓝 (T.D T' ψ)) := by
  convert GaussianFoundations.Flag.tendsto_finset_inf_glb fun p : Boxes P ψ => T.box T' p.1.1 p.1.2
  exact le_antisymm (GaussianFoundations.Flag.le_glb fun p => D_le_box T T' p.2) ((le_D T T').2 fun A B h => GaussianFoundations.Flag.glb_le _ (⟨(A, B), h⟩ : Boxes P ψ))

theorem D_emb [Complete k'] (j : Emb k k') {U U' : Frame k' G P} (e : ∀ E, U.K E = j (T.K E)) (e' : ∀ E, U'.K E = j (T'.K E)) (ψ) :
    U.D U' ψ = j (T.D T' ψ) :=
  tendsto_nhds_unique (tendsto_D U U' ψ) (((j.continuous.tendsto _).comp (tendsto_D T T' ψ)).congr fun s => by simp [Frame.box, e, e'])

theorem D_symm (ψ : Profile G) : T'.D T ψ.star = T.D T' ψ :=
  eq_of_forall_le_iff fun X => by rw [le_D, le_D, forall_comm]; simp only [isBox_star, box_comm T T']

theorem D_translate (g g' : G) (ψ : Profile G) : (T.translate g).D (T'.translate g') ψ = T.D T' (g • ψ.about g'⁻¹) := by
  refine eq_of_forall_le_iff fun X => ?_
  rw [le_D, le_D]
  refine (MulAction.toPerm g).forall₂_congr (MulAction.toPerm g') fun {A B} => imp_congr ?_ (by simp [Frame.box])
  exact (MulAction.toPerm g).forall₂_congr (MulAction.toPerm g') (by simp [← translate_about, about_about])

end Maass.Frames
