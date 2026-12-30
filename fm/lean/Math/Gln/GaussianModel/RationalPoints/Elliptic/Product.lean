import Gln.GaussianModel.RationalPoints.Elliptic.CoordinateFormula
import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.CommutingProducts

noncomputable section
namespace GaussianFoundations.Points.VPoint
variable {k : Type} [Field k] [Ground k] {ι X Y V : Type} [Finite ι] [Variety k X] [Variety k Y] [AddCommGroup V] [Module k V]
  {P : VPoint X V} {Q : VPoint Y V} {R R' : VPoint (X × Y) V}

theorem Commute.exists_prod (h : P.Commute Q) : ∃ R, P.IsProd Q R := Pencils.exists_prod h

theorem _root_.GaussianFoundations.Points.Subbundle.sup_of_inf {E F : X → Submodule k (ι → k)} (h : Subbundle E) (h' : Subbundle F) (b : Subbundle fun p => E p ⊓ F p) :
    Subbundle fun p => E p ⊔ F p := by
  refine (h.subbundle_directSum h').map ((Mat.fst + Mat.snd).toK k) (fun p => ?_) fun p q => ?_
  · ext z
    simp only [Submodule.mem_sup, Submodule.mem_map, actₗ_apply, act_toK, Mat.pull_app, Mat.add_app]
    exact ⟨fun ⟨x, h, e⟩ => ⟨_, h.1, _, h.2, e⟩, fun ⟨x, hx, y, hy, h⟩ => ⟨Sum.elim x y, ⟨hx, hy⟩, h⟩⟩
  · have := (E p).finrank_sup_add_finrank_inf_eq (F p)
    rwa [b.rank_eq p q, h.rank_eq p q, h'.rank_eq p q, ← (E q).finrank_sup_add_finrank_inf_eq, add_left_inj] at this

namespace IsProd

theorem base (h : P.IsProd Q R) : R.base = P.base ⊓ Q.base := by
  have := h.tensor_eq (ι := Unit) (κ := Unit) (.const ⊤) (.const ⊤)
  rw [R.tensor_eq (.const ⊤) (.const ⊤)] at this
  ext v; simpa using SetLike.ext_iff.1 this fun _ => v

theorem mem_fst (h : P.IsProd Q R) {E : X → Submodule k (ι → k)} (b : Subbundle E) {x} : x ∈ R (fun p => E p.1) ↔ x ∈ P E ∧ ∀ i, x i ∈ Q.base := by
  have := h.tensor_eq (κ := Unit) b (.const ⊤)
  rw [R.tensor_eq (b.comp Prod.fst) (.const ⊤)] at this
  rw [← and_iff_left_of_imp R.mem_base]; simpa using SetLike.ext_iff.1 this fun i => x i.1

theorem mem_snd (h : P.IsProd Q R) {E : Y → Submodule k (ι → k)} (b : Subbundle E) {x} : x ∈ R (fun p => E p.2) ↔ x ∈ Q E ∧ ∀ i, x i ∈ P.base := by
  have := h.tensor_eq (ι := Unit) (.const ⊤) b
  rw [R.tensor_eq (.const ⊤) (b.comp Prod.snd)] at this
  rw [← and_iff_left_of_imp R.mem_base]; simpa [and_comm] using SetLike.ext_iff.1 this fun i => x i.2

theorem unique (h : P.IsProd Q R) (h' : P.IsProd Q R') : R = R' := ext_line (h.base.trans h'.base.symm) fun
  | Sum.inl j => have b := (Morphism.proj j).pull .line; SetLike.ext fun _ => (h.mem_fst b).trans (h'.mem_fst b).symm
  | Sum.inr j => have b := (Morphism.proj j).pull .line; SetLike.ext fun _ => (h.mem_snd b).trans (h'.mem_snd b).symm

theorem mem_pres (h : P.IsProd Q R) {E : X × Y → Submodule k (ι → k)} (b : Subbundle E) (e : Pres E) {x} :
    x ∈ R E ↔ (∀ i, x i ∈ R.base) ∧ act e.f x ∈ tensor (P e.E₁) (Q fun _ => ⊤) ⊔ tensor (P fun _ => ⊤) (Q e.E₂) := by
  have b₁ := (e.bundle₁.comp (Y := X × Y) Prod.fst).tensor (.const (⊤ : Submodule k (e.κ → k)))
  have b₂ := (Subbundle.const (⊤ : Submodule k (e.ι → k))).tensor (e.bundle₂.comp (Y := X × Y) Prod.snd)
  have c := b₁.sup_of_inf b₂ (((e.bundle₁.comp Prod.fst).tensor (e.bundle₂.comp Prod.snd)).congr fun _ => by ext; simp)
  rw [R.mem_comap e.f c b fun p v => (e.mem ..).trans (by simp [mixed, Set.mem_add, Submodule.mem_sup]), R.sup_eq b₁ b₂ c,
    h.tensor_eq e.bundle₁ (.const ⊤), h.tensor_eq (.const ⊤) e.bundle₂]

end IsProd
end GaussianFoundations.Points.VPoint
