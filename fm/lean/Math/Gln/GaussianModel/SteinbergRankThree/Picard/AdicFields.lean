import Gln.GaussianModel.SteinbergRankThree.Adic.BoundedOperators
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

noncomputable section

namespace SteinbergRankThree.Picard
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Lin.Sub Filter Topology

section
variable {Ω : Lin} [Ranked Ω] {ι α β R : Type} [Finite ι] [Finite α] [Finite β] [Ring R]

structure Torsion (ϖ : R) where
  L : Lin
  [ranked : Ranked L]
  act : R →+* L.Map Unit Unit
  nilpotent : IsNilpotent (act ϖ)

attribute [instance] Torsion.ranked

abbrev Test (ι : Type) := Σ n m, Mat (Fin n × ι) (Fin m)

def ranks (X : Ω.Sub ι) (t : Test ι) : ℝ := rk ((Lin.Sub.pi fun _ : Fin t.1 => X).map t.2.2)

def data (X : Ω.Sub ι) (b : α → Ω.Sub (Unit ⊕ Unit)) (Y : Ω.Sub β) : Ω.Sub (ι ⊕ α × (Unit ⊕ Unit) ⊕ β) := X.prod ((Lin.Sub.pi b).prod Y)

def Takes (f : Ω.Map Unit Unit) (X Y : Ω.Sub ι) : Prop := ∀ x ∈ X, (fun k => f (fun _ => x k) ()) ∈ Y

variable (graph : R → Ω.Sub (Unit ⊕ Unit)) (ϖ : R) (idle : Set R) (𝒴 : Class Ω)

variable (ι β) in
def torsionRanks (b : α → R) : Set (Test (ι ⊕ α × (Unit ⊕ Unit) ⊕ β) → ℝ) := {r | ∃ (T : Torsion ϖ) (X : T.L.Sub ι) (Y : T.L.Sub β),
  (∀ a ∈ idle, Takes (T.act a) Y Y) ∧ ranks (data X (fun a => (T.act (b a)).graph) Y) = r}

def Imitable : Prop := ∀ ⦃ι α β : Type⦄ [Finite ι] [Finite α] [Finite β] (X : Ω.Sub ι) (b : α → R) ⦃Y : Ω.Sub β⦄, 𝒴 Y →
  ranks (data X (graph <| b ·) Y) ∈ closure (torsionRanks ι β ϖ idle b)

structure Lifting where
  I : Type
  𝒰 : Ultrafilter I
  T : I → Torsion ϖ
  L : Lin
  [ranked : Ranked L]
  Λ : Ultra 𝒰 (fun i => (T i).L) L
  emb : Emb Ω L
  lim_graph (a) : Λ.lim (fun i => ((T i).act a).graph) = emb (graph a)
  stable {ι : Type} [Finite ι] {Y : Ω.Sub ι} : 𝒴 Y → ∃ X, Λ.lim X = emb Y ∧ ∀ i, ∀ a ∈ idle, Takes ((T i).act a) (X i) (X i)

attribute [instance] Lifting.ranked

end

variable [Datum] {K F : Lin} [Tensor K] [ValuedField K] [Tensor F] {I : Type} (𝒰 : Ultrafilter I)

variable (K) in
def integers (S : Set Site) : Subring (Bop K) where
  carrier := {b | ‖b‖ ≤ 1 ∧ b.On S}
  zero_mem' := by simp
  one_mem' := ⟨by simpa using (Bop.norm_le_iff (a := (1 : Bop K)) (t := 0)).2 .one, by simp⟩
  neg_mem' h := ⟨by simpa using h.1, h.2.neg⟩
  add_mem' h k := ⟨(IsUltrametricDist.norm_add_le_max ..).trans (max_le h.1 k.1), h.2.add k.2⟩
  mul_mem' h k := ⟨by grw [norm_mul_le, h.1, k.1, one_mul], h.2.mul k.2⟩

variable (K) in
def uniformiser (S : Set Site) : integers K S :=
  ⟨Bop.power K 1, (Bop.norm_power 1).trans_le (Real.rpow_le_one_of_one_le_of_nonpos Half.one_lt_ell.le (by simp)), by simp⟩

def Adic (j : SitedFieldEmbedding K F) : Prop := ∀ ⦃S U : Set Site⦄, S.Countable → U ⊆ S →
  Imitable (fun b => j (Bop.val b.1).graph) (uniformiser K S) {b | b.1.On U} (On Uᶜ)

def AdicOver (j : SitedFieldEmbedding (FieldUltrapower 𝒰 K) F) : Prop := ∀ ⦃S U : Set Site⦄, S.Countable → U ⊆ S →
  Imitable (fun b => j (ulim 𝒰 fun i => (Bop.val (b i).1).graph)) (fun _ : I => uniformiser K S) {b | ∀ i, (b i).1.On U} (On Uᶜ)

end SteinbergRankThree.Picard
