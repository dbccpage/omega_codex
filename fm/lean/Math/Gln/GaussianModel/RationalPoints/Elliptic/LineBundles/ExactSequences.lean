import Gln.GaussianModel.RationalPoints.Elliptic.LineBundles.VectorBundles

noncomputable section
namespace GaussianFoundations.Points
open Module
variable {k : Type} [Field k] [Ground k] {ι κ X Y G : Type} [Finite ι] [Finite κ] [Variety k X] [Variety k Y] [AddCommGroup G]
  {E K : X → Submodule k (ι → k)} {F : X → Submodule k (κ → k)}

namespace Vect
variable {x y z : Vect X}

inductive Exact : Vect X → Vect X → Vect X → Prop
  | mk {ι : Type} [Finite ι] {E₀ E₁ E₂ : X → Submodule k (ι → k)} (h₀ : Subbundle E₀) (h₁ : Subbundle E₁) (h₂ : Subbundle E₂)
      (l : ∀ p, E₀ p ≤ E₁ p) (l' : ∀ p, E₁ p ≤ E₂ p) : Exact (QuotientVectorBundle.cls ⟨h₁, h₀, l⟩) (QuotientVectorBundle.cls ⟨h₂, h₀, fun p => (l p).trans (l' p)⟩) (QuotientVectorBundle.cls ⟨h₂, h₁, l'⟩)

theorem _root_.GaussianFoundations.Points.QuotientVectorBundle.exact (A : QuotientVectorBundle X) : Exact (of A.bot) (of A.top) A.cls := by
  rw [of_eq A.bot_bundle, of_eq A.top_bundle]; exact .mk (.const ⊥) _ _ (fun _ => bot_le) A.le

theorem exact_comap (h : Subbundle E) (B : QuotientVectorBundle X) {f : Matrix B.ι ι k} (e : ∀ p, (E p).map (actₗ k f) = B.top p) :
    Exact (of fun p => E p ⊓ (B.bot p).comap (actₗ k f)) (of E) B.cls := by
  let A : QuotientVectorBundle X := ⟨h, QuotientVectorBundle.comap_bundle h B e, fun _ => inf_le_left⟩
  exact QuotientVectorBundle.Covers.cls_eq (A := A) ⟨e, fun _ _ => .rfl⟩ ▸ A.exact

theorem exact_of (b : Subbundle K) (h : Subbundle E) (h' : Subbundle F) (f : Matrix κ ι k) (e : ∀ p, (E p).map (actₗ k f) = F p)
    (ker : ∀ p v, v ∈ K p ↔ v ∈ E p ∧ act f v = 0) : Exact (of K) (of E) (of F) := by
  have _ := b
  rw [of_eq h']; convert exact_comap h (.sub h') e using 2; ext; simp [ker]

theorem exact_add (x y : Vect X) : Exact x (x + y) y := by
  induction x with | cls A => ?_
  induction y with | cls B => ?_
  have : Exact (A.cls + QuotientVectorBundle.cls ⟨B.bot_bundle, B.bot_bundle, fun _ => le_rfl⟩) (A.cls + B.cls) (QuotientVectorBundle.cls ⟨A.top_bundle, A.top_bundle, fun _ => le_rfl⟩ + B.cls) :=
    .mk (A.bot_bundle.subbundle_directSum B.bot_bundle) (A.top_bundle.subbundle_directSum B.bot_bundle) (A.top_bundle.subbundle_directSum B.top_bundle)
      (fun p _ m => ⟨A.le p m.1, m.2⟩) fun p _ m => ⟨m.1, B.le p m.2⟩
  simpa [cls_eq_zero, QuotientVectorBundle.rank] using this

protected theorem Exact.mul (h : Exact x y z) (w) : Exact (x * w) (y * w) (z * w) := by
  induction w with | cls W => ?_
  obtain @⟨ι, _, E₀, E₁, E₂, h₀, h₁, h₂, l, l'⟩ := h
  let A : QuotientVectorBundle X := ⟨h₁, h₀, l⟩
  let B : QuotientVectorBundle X := ⟨h₂, h₀, fun p => (l p).trans (l' p)⟩
  let C : QuotientVectorBundle X := ⟨h₂, h₁, l'⟩
  have mono {S T : Submodule k (ι → k)} (h : S ≤ T) (U : Submodule k (W.ι → k)) : tensor S U ≤ tensor T U := by
    rw [← sup_eq_right, ← QuotientVectorBundle.sup_tensor, sup_eq_right.2 h]
  let D : QuotientVectorBundle X := ⟨C.mul_bundle W, B.mul_bundle W, fun p => sup_le_sup_right (mono (l p) _) _⟩
  have one : actₗ k (scalarMatrixOf (ι := ι × W.ι) k fun x => x) = .id := LinearMap.ext (by simp)
  have e : A.cls * W.cls = D.cls := by
    refine QuotientVectorBundle.cls_eq_of_onto (A := A.mul W) (scalarMatrixOf (ι := ι × W.ι) k fun x => x) (fun p => ?_) (fun p => ?_) ?_
    · simp only [A, B, C, D, one, Submodule.map_id]
      rw [← sup_assoc, sup_eq_left.2 (mono (l p) _)]
    · simp only [A, B, C, D, one, Submodule.map_id]; exact sup_le_sup_left (mono (l' p) _) _
    have p : X := Variety.proj.symm 0
    have a : B.rank = A.rank + C.rank := by linarith! [A.finrank_eq p, B.finrank_eq p, C.finrank_eq p]
    have b := B.finrank_mul W p
    rw [a] at b; rw [QuotientVectorBundle.rank_mul]; linarith! [D.finrank_eq p, C.finrank_mul W p]
  rw [e]; exact .mk _ _ (h₂.tensor W.top_bundle) D.le (C.mul_le W)

protected theorem Exact.pull (h : Exact x y z) {φ : Y → X} (m : Morphism φ) : Exact (pull φ m x) (pull φ m y) (pull φ m z) := by
  obtain ⟨h₀, h₁, h₂, l, l'⟩ := h
  exact .mk (m.pull h₀) (m.pull h₁) (m.pull h₂) (fun _ => l _) fun _ => l' _

theorem exists_exact_quot (A : QuotientVectorBundle X) (h : Subbundle F) (f : Matrix κ A.ι k) (e : ∀ p, A.bot p = (F p).comap (actₗ k f)) :
    ∃ z, Exact A.cls (QuotientVectorBundle.quot h).cls z := by
  have r (p) : finrank k ↥((A.top p).map (actₗ k f) ⊔ F p) = finrank k (F p) + A.rank := by
    have a := Submodule.finrank_sup_add_finrank_inf_eq ((A.top p).map (actₗ k f)) (F p)
    have b := QuotientVectorBundle.finrank_ker_add (A.top p) (actₗ k f)
    have c := QuotientVectorBundle.finrank_ker_add (A.top p ⊓ (F p).comap (actₗ k f)) (actₗ k f)
    rw [← Submodule.map_inf_eq_map_inf_comap, inf_assoc, inf_eq_right.2 (LinearMap.ker_le_comap _), ← e, inf_eq_right.2 (A.le p)] at c
    rw [A.finrank_eq] at b; omega
  let B : QuotientVectorBundle X := ⟨QuotientVectorBundle.sup_bundle A.top_bundle h f (fun _ => rfl) fun p q => by rw [r, r, h.rank_eq p q], h, fun _ => le_sup_right⟩
  rw [QuotientVectorBundle.cls_eq_of_onto (B := B) f (fun _ => rfl) (fun p => Submodule.map_le_iff_le_comap.2 (e p).le)
    (add_left_cancel ((r _).symm.trans (B.finrank_eq (Variety.proj.symm 0))))]
  exact ⟨_, .mk h B.top_bundle (.const ⊤) B.le fun _ => le_top⟩

def Adds (χ : Vect X → G) : Prop := ∀ ⦃x y z⦄, Exact x y z → χ y = χ x + χ z

theorem Adds.map_add {χ : Vect X → G} (h : Adds χ) (x y) : χ (x + y) = χ x + χ y := h (exact_add x y)
def Adds.hom {χ : Vect X → G} (h : Adds χ) : Vect X →+ G := .mk' χ h.map_add
theorem Adds.natCast_mul {χ : Vect X → G} (h : Adds χ) (n : ℕ) (x) : χ (n * x) = n • χ x := by rw [← nsmul_eq_mul]; exact map_nsmul h.hom n x

theorem exists_adds (χ : ∀ {ι : Type} [Finite ι], (X → Submodule k (ι → k)) → G)
    (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {K E : X → Submodule k (ι → k)} {F}, Subbundle K → Subbundle E → Subbundle F →
      (∀ p, (E p).map (actₗ k f) = F p) → (∀ p v, v ∈ K p ↔ v ∈ E p ∧ act f v = 0) → χ E = χ K + χ F) :
    ∃ χ' : Vect X → G, Adds χ' ∧ (∀ A : QuotientVectorBundle X, χ' A.cls = χ A.top - χ A.bot) ∧
      ∀ {ι : Type} [Finite ι] {E : X → Submodule k (ι → k)}, Subbundle E → χ' (of E) = χ E := by
  refine ⟨lift (fun A => χ A.top - χ A.bot) fun A B f c => ?_, ?_, fun _ => rfl, fun {ι} _ E b => ?_⟩
  · have b := A.top_bundle.ker B.top_bundle f c.top
    rw [h f b A.top_bundle B.top_bundle c.top fun _ _ => .rfl, h f b A.bot_bundle B.bot_bundle c.map_bot (by simp +contextual [c.bot])]; abel
  · rintro _ _ _ ⟨⟩; simp
  · simpa [of_eq b] using h (0 : Matrix ι ι k) (.const ⊥) (.const ⊥) (.const ⊥) (by simp) (by simp)

def rank : Vect X →+* ℕ where
  toFun := lift QuotientVectorBundle.rank fun _ _ _ c => c.rank_eq
  map_one' := (QuotientVectorBundle.rank_sub (.const ⊤) (Variety.proj.symm 0)).trans (by simp)
  map_zero' := Nat.sub_self _
  map_add' := ind fun A => ind A.rank_add
  map_mul' := ind fun A => ind A.rank_mul

theorem rank_of (h : Subbundle E) (p) : rank (of E) = finrank k (E p) := by rw [of_eq h]; exact QuotientVectorBundle.rank_sub h p

theorem Exact.rank_eq (h : Exact x y z) : rank y = rank x + rank z := by
  obtain ⟨h₀, h₁, h₂, l, l'⟩ := h
  exact (Nat.sub_add_sub_cancel (Submodule.finrank_mono (l' _)) (Submodule.finrank_mono (l _))).symm.trans (add_comm ..)

theorem rank_cls (A : QuotientVectorBundle X) (p) : finrank k (A.top p) = finrank k (A.bot p) + rank A.cls := by
  rw [← rank_of A.top_bundle, ← rank_of A.bot_bundle, A.exact.rank_eq]

end Vect
end GaussianFoundations.Points
