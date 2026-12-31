import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.Defs
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.SlopeLawConvolution

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Product
open Lin.Sub MeasureTheory

theorem corner {α : Type*} [Lattice α] [IsModularLattice α] {a' a b' b : α} (h : a' ≤ a) (k : b' ≤ b) : a ⊓ b ⊓ (a' ⊔ b') = a' ⊓ b ⊔ a ⊓ b' := by
  rw [inf_right_comm, inf_comm a, sup_inf_assoc_of_le _ h, sup_comm, sup_inf_assoc_of_le _ (inf_le_left.trans k), sup_comm, inf_comm b']

theorem corner_between {α : Type*} [Lattice α] [IsModularLattice α] {a' a b' b n : α} (h : a' ≤ a) (k : b' ≤ b) (l : a' ⊓ b ⊔ a ⊓ b' ≤ n) (u : n ≤ a' ⊔ b') :
    a ⊓ b ⊓ n = a' ⊓ b ⊔ a ⊓ b' :=
  le_antisymm ((inf_le_inf_left _ u).trans (corner h k).le) (le_inf (sup_le (inf_le_inf_right _ h) (inf_le_inf_left _ k)) l)

theorem map_conv (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (a b : ℝ) : (μ ∗ ν).map (· - (a + b)) = μ.map (· - a) ∗ ν.map (· - b) := by
  rw [Measure.conv, Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext; simp; ring

variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {X' X : L.Sub ι} {Y' Y : L.Sub κ} {N : L.Sub (ι × κ)} {S : Set Site}

theorem ht_modular (x : Bdl X) (y : Bdl Y) (o : On S X) (p : On Sᶜ Y) :
    ht (X.left κ ⊔ Y.right ι) = (Nat.card κ - rk Y) * ht X + (Nat.card ι - rk X) * ht Y := by
  simpa using (adds_tens_quot x y (On.indep_compl o p)).ht_eq

theorem alike_between (h : IsSubbundlePair X' X) (k : IsSubbundlePair Y' Y) (o' : On S X') (o : On S X) (p' : On Sᶜ Y') (p : On Sᶜ Y) (n : Bdl N)
    (l : X'.tens Y ⊔ X.tens Y' ≤ N) (u : N ≤ X'.left κ ⊔ Y'.right ι) : Alike (X'.tens Y ⊔ X.tens Y') (X.tens Y) N (X.tens Y ⊔ N) 1 := by
  have t := adds_tens h k
  obtain ⟨x', x, h⟩ := h
  obtain ⟨y', y, k⟩ := k
  have a : X'.left κ ≤ X.left κ := by gcongr
  have b : Y'.right ι ≤ Y.right ι := by gcongr
  refine alike_of_sup_inf t.isSubbundlePair_tensor ⟨n, by in_class, le_sup_right⟩ rfl (corner_between a b l u) ?_
  have h₁ := ht_sup_add_inf (X := X.tens Y ⊔ N) (Y := X'.left κ ⊔ Y'.right ι) (by in_class) (by in_class)
  have h₂ := ht_sup_add_inf (X := X.tens Y ⊔ (X'.left κ ⊔ Y'.right ι)) (Y := X.left κ) (by in_class) (by in_class)
  have h₃ := ht_sup_add_inf (X := X.tens Y ⊔ X'.left κ) (Y := Y.right ι) (by in_class) (by in_class)
  have e₁ : (X.tens Y ⊔ N) ⊓ (X'.left κ ⊔ Y'.right ι) = N := by
    rw [sup_comm, sup_inf_assoc_of_le _ u, tens, corner a b]; exact sup_eq_left.2 l
  have e₂ : (X.tens Y ⊔ (X'.left κ ⊔ Y'.right ι)) ⊓ X.left κ = X.tens Y ⊔ X'.left κ := by
    rw [← sup_assoc, tens, sup_inf_assoc_of_le _ (sup_le inf_le_left a)]; order
  have e₃ : (X.tens Y ⊔ X'.left κ) ⊓ Y.right ι = X.tens Y := by rw [tens, sup_inf_assoc_of_le _ inf_le_right]; order
  rw [e₁, sup_assoc, sup_eq_right.2 u, ht_modular x' y' o' p'] at h₁
  rw [e₂, show X.tens Y ⊔ (X'.left κ ⊔ Y'.right ι) ⊔ X.left κ = X.left κ ⊔ Y'.right ι by rw [tens]; order, ht_modular x y' o p', ht_left x] at h₂
  rw [e₃, show X.tens Y ⊔ X'.left κ ⊔ Y.right ι = X'.left κ ⊔ Y.right ι by rw [tens]; order, ht_modular x' y o' p, ht_right y] at h₃
  linarith [t.ht_eq, ht_tens x y]

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {V V₁ V₂ : Vars c} {x v x₁ x₂ : Axis c → c.spectrum.N}

instance : IsFiniteMeasure (V.slopes x X' X) := inferInstanceAs (IsFiniteMeasure (Measure.map ..))

theorem isSubbundlePair_ev_lift (h : V.IsFiniteDegreeSubquotient x X' X) : IsSubbundlePair (V.ev (V.lift x) X') (V.ev (V.lift x) X) :=
  ⟨h.left.2.2, h.right.2.2, PHom.mono _ h.left.2.1 h.right.2.1 h.le⟩

theorem slopes_univ (h : V.IsFiniteDegreeSubquotient x X' X) : (V.slopes x X' X).real .univ = rk X - rk X' := by
  rw [Vars.slopes, map_measureReal_apply (by fun_prop) .univ, Set.preimage_univ, GaussianFoundations.slopes_univ (isSubbundlePair_ev_lift h), PartialRankEmbedding.rk_eq _ h.left.2.1,
    PartialRankEmbedding.rk_eq _ h.right.2.1]

theorem isLaw_slopes (h : V.IsFiniteDegreeSubquotient x X' X) : SlopeLawConvolution.IsLaw (V.slopes x X' X) :=
  ⟨inferInstance, (integrable_map_measure (by fun_prop) (by fun_prop)).2 ((integrable_slopes (isSubbundlePair_ev_lift h)).add (integrable_const _))⟩

theorem integral_slopes (h : V.IsFiniteDegreeSubquotient x X' X) : ∫ σ, σ ∂V.slopes x X' X = V.deg x X - V.deg x X' := by
  rw [Vars.slopes, integral_map (by fun_prop) (by fun_prop), integral_add (integrable_slopes (isSubbundlePair_ev_lift h)) (integrable_const _),
    GaussianFoundations.integral_slopes (isSubbundlePair_ev_lift h), integral_const, GaussianFoundations.slopes_univ (isSubbundlePair_ev_lift h), PartialRankEmbedding.rk_eq _ h.left.2.1, PartialRankEmbedding.rk_eq _ h.right.2.1]
  simp only [Vars.deg, smul_eq_mul]; ring

theorem slopes_reindex (h : V.IsFiniteDegreeSubquotient x X' X) (e : ι ≃ κ) : V.slopes x (X'.reindex e) (X.reindex e) = V.slopes x X' X := by
  simp [Vars.slopes, h.left.2.1, h.right.2.1, (alike_reindex e (isSubbundlePair_ev_lift h)).slopes_eq]

theorem integral_conv_id {μ ν : Measure ℝ} (m : SlopeLawConvolution.IsLaw μ) (n : SlopeLawConvolution.IsLaw ν) :
    ∫ σ, σ ∂(μ ∗ ν) = ν.real .univ * (∫ σ, σ ∂μ) + μ.real .univ * ∫ σ, σ ∂ν := by
  have := m.1; have := n.1
  rw [Measure.conv, integral_map (by fun_prop) (by fun_prop), integral_add (m.2.comp_fst ν) (n.2.comp_snd μ), integral_fun_fst fun σ => σ,
    integral_fun_snd fun σ => σ]; rfl

theorem lifts_of_le (l : V₁ ≤ V) {D} (d : V.Lifts x D) (e : ∀ F ∈ V₁.axes, x F = x₁ F) : V₁.Lifts x₁ D :=
  ⟨fun m => d.divisor (l m).1, fun m => (d.classOf (l m).1).trans (e _ m), fun m => (l m).2 ▸ d.lt (l m).1⟩

variable [c.spectrum.Growth]

theorem fin_extend (l : V₁ ≤ V) (e : ∀ F ∈ V₁.axes, x F = x₁ F) (h : V₁.Fin x₁ X) (a : X ≤ V₁.amb.pow ι) (o : On (V.sites \ V₁.sites)ᶜ X) : V.Fin x X :=
  have s := Vars.sh_extend l h.1 o
  ⟨s, Vars.moving_of_subsheaf s, (congrArg (Bdl ·) ((V.lifts x).fits.ev_extend l h.2.1 o)).mpr (((lifts_of_le l (V.lifts x) e).fin_iff h.1 a).1 h)⟩

structure Joins (V₁ V₂ V : Vars c) (S : Set Site) (x₁ x₂ x : Axis c → c.spectrum.N) : Prop where
  union : V₁.IsUnion V₂ V S
  left : ∀ F ∈ V₁.axes, x F = x₁ F
  right : ∀ F ∈ V₂.axes, x F = x₂ F

namespace Joins
variable (j : Joins V₁ V₂ V S x₁ x₂ x)
include j

theorem symm : Joins V₂ V₁ V Sᶜ x₂ x₁ x := ⟨j.union.symm, j.right, j.left⟩

theorem fin (h : V₁.Fin x₁ X) (a : X ≤ V₁.amb.pow ι) (o : On S X) : V.Fin x X := by
  refine fin_extend j.union.left j.left h a (On.mono o fun s m ⟨p, q⟩ => ?_)
  obtain ⟨F, f, p⟩ := Set.mem_iUnion₂.1 p
  exact (Finset.mem_union.1 (j.union.axes ▸ f)).elim (fun f => q (V₁.sites_subset f p)) fun f => j.union.sub' (V₂.sites_subset f p) m

theorem on_ev (h : V₁.Fin x₁ X) (o : On S X) : On S (V.ev (V.lift x) X) :=
  j.union.ev (V.lifts x).fits h.2.1 o ▸ (lifts_of_le j.union.left (V.lifts x) j.left).fits.on_ev h.2.1 j.union.sub o

theorem slopes (h : V₁.IsFiniteDegreeSubquotient x₁ X' X) (k : V₂.IsFiniteDegreeSubquotient x₂ Y' Y) (o' : On S X') (o : On S X) (p' : On Sᶜ Y') (p : On Sᶜ Y) (n : V.Fin x N)
    (l : X'.tens Y ⊔ X.tens Y' ≤ N) (u : N ≤ X'.left κ ⊔ Y'.right ι) : V.slopes x N (X.tens Y ⊔ N) = V₁.slopes x₁ X' X ∗ V₂.slopes x₂ Y' Y := by
  have e₁ := Vars.lift_congr j.left
  have e₂ := Vars.lift_congr j.right
  have f₁ : V₁.Fin x = V₁.Fin x₁ := by simp only [Vars.Fin, e₁]
  have f₂ : V₂.Fin x = V₂.Fin x₂ := by simp only [Vars.Fin, e₂]
  have t := (j.union.slopes_tens (x := x) ⟨f₁ ▸ h.1, f₁ ▸ h.2, h.3, h.4⟩ ⟨f₂ ▸ k.1, f₂ ▸ k.2, k.3, k.4⟩ o' o p' p).2
  simp only [Vars.slopes, e₁, e₂] at t ⊢
  obtain ⟨-, a', c'⟩ := j.fin h.1 (h.3.trans h.4) o'
  obtain ⟨-, a, c⟩ := j.fin h.2 h.4 o
  obtain ⟨-, b', d'⟩ := j.symm.fin k.1 (k.3.trans k.4) p'
  obtain ⟨-, b, d⟩ := j.symm.fin k.2 k.4 p
  obtain ⟨-, m, n⟩ := n
  have l := (V.ev (V.lift x)).mono (by in_class) m l
  have u := (V.ev (V.lift x)).mono m (by in_class) u
  simp (disch := in_class) only [PHom.map_sup, PHom.map_tens, PHom.map_left, PHom.map_right] at t l u ⊢
  rw [← t, (alike_between ⟨c', c, PHom.mono _ a' a h.3⟩ ⟨d', d, PHom.mono _ b' b k.3⟩ (j.on_ev h.1 o') (j.on_ev h.2 o) (j.symm.on_ev k.1 p')
    (j.symm.on_ev k.2 p) n l u).slopes_eq]
  simp

theorem slopes_unit {X' X Y' Y N : L.Sub Unit} (h : V₁.IsFiniteDegreeSubquotient x₁ X' X) (k : V₂.IsFiniteDegreeSubquotient x₂ Y' Y) (o' : On S X') (o : On S X) (p' : On Sᶜ Y') (p : On Sᶜ Y)
    (n : V.IsFiniteDegreeSubquotient x N (X ⊓ Y ⊔ N)) (l : X' ⊓ Y ⊔ X ⊓ Y' ≤ N) (u : N ≤ X' ⊔ Y') : V.slopes x N (X ⊓ Y ⊔ N) = V₁.slopes x₁ X' X ∗ V₂.slopes x₂ Y' Y := by
  have a (A : L.Sub Unit) : A.reindex (Equiv.prodPUnit Unit).symm = A.left Unit := by ext; simp [Unique.forall_iff]
  have b (A : L.Sub Unit) : A.right Unit = A.left Unit := by ext; simp [Unique.forall_iff]
  have i (A B : L.Sub Unit) : A.tens B = (A ⊓ B).left Unit := by ext; simp [Unique.forall_iff]
  rw [← slopes_reindex n (Equiv.prodPUnit Unit).symm, a, a, left_sup, ← i]
  exact j.slopes h k o' o p' p (Class.left _ n.1) (by rw [i, i, ← left_sup]; gcongr) (by rw [b, ← left_sup]; gcongr)

theorem deg_unit {X' X Y' Y N : L.Sub Unit} (h : V₁.IsFiniteDegreeSubquotient x₁ X' X) (k : V₂.IsFiniteDegreeSubquotient x₂ Y' Y) (o' : On S X') (o : On S X) (p' : On Sᶜ Y') (p : On Sᶜ Y)
    (n : V.IsFiniteDegreeSubquotient x N (X ⊓ Y ⊔ N)) (l : X' ⊓ Y ⊔ X ⊓ Y' ≤ N) (u : N ≤ X' ⊔ Y') : rk (X ⊓ Y ⊔ N) - rk N = (rk X - rk X') * (rk Y - rk Y') ∧
      V.deg x (X ⊓ Y ⊔ N) - V.deg x N = (rk Y - rk Y') * (V₁.deg x₁ X - V₁.deg x₁ X') + (rk X - rk X') * (V₂.deg x₂ Y - V₂.deg x₂ Y') := by
  rw [← integral_slopes n, ← integral_slopes h, ← integral_slopes k, ← slopes_univ n, ← slopes_univ h, ← slopes_univ k, j.slopes_unit h k o' o p' p n l u]
  exact ⟨SlopeLawConvolution.conv_univ, integral_conv_id (isLaw_slopes h) (isLaw_slopes k)⟩

end Joins
end GaussianFoundations.Points.Construction.Flat.Product
