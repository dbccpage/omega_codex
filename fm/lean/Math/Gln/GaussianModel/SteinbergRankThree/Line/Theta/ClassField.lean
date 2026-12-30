import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.Defs
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

noncomputable section
namespace SteinbergRankThree.Line.Theta
open GaussianFoundations GaussianFoundations.Galois Maass
open GaussianFoundations.Integers (Cover)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} (N : Cover Θ Z) {Γ : Type} [CommGroup Γ] (R : Subgroup (Z × Γ))
  {ι : Type} [Finite ι] {X : L.Sub ι} {z z' : Z} {u : Γ}

def idelic : SubField L := ⨅ g : {g // (g, 1) ∈ R}, Integers.agree (N.act g) ((SitedFieldEmbedding.id L).toPartialFieldEmb ⊤)

variable {N R}

theorem mem_idelic : idelic N R X ↔ N.field X ∧ ∀ g, (g, 1) ∈ R → N.act g X = X := by
  have : idelic N R X ↔ ∀ g, (g, 1) ∈ R → N.field X ∧ N.act g X = X := by simp [idelic]
  exact this.trans ⟨fun h => ⟨(h 1 (one_mem _)).1, fun g m => (h g m).2⟩, fun h g m => ⟨h.1, h.2 g m⟩⟩

theorem act_congr (h : idelic N R X) (a : (z, u) ∈ R) (b : (z', u) ∈ R) : N.act z X = N.act z' X := by
  obtain ⟨m, f⟩ := mem_idelic.1 h
  rw [← inv_mul_cancel_right z z', ← N.act.apply_apply _ _ m, f _ (by simpa using mul_mem a (inv_mem b))]

theorem idelic_act (h : idelic N R X) (a : (z, u) ∈ R) : idelic N R (N.act z X) := mem_idelic.2 ⟨N.act.mem _ (mem_idelic.1 h).1, fun g m =>
  (N.act.apply_apply _ _ (mem_idelic.1 h).1).trans (act_congr h (by simpa using mul_mem a m) a)⟩

variable (𝔽 : SmallField N)

variable (R) in
def part : SubField L := 𝔽.field ⊓ idelic N R

instance : IsRich (part R 𝔽).lin :=
  have m {ι : Type} [Finite ι] {X : L.Sub ι} (h : (𝔽.field ⊓ Integers.constants L) X) : part R 𝔽 X :=
    ⟨h.1, mem_idelic.2 ⟨𝔽.le h.1, fun _ _ => N.act.const _ h.2⟩⟩
  SubField.Rich.isRich_lin ⟨fun ι _ _ => (𝔽.packings ι).imp fun _ => .imp_right m,
    fun g R c f _ _ _ x ε e => (𝔽.swaps g R c f x.1 ε e).imp fun _ => .imp_left m⟩

def act (a : (z, u) ∈ R) : SitedFieldEmbedding (part R 𝔽).lin (part R 𝔽).lin :=
  ((part R 𝔽).toLin.comp ((N.act z).restrict (show part R 𝔽 ≤ _ from inf_le_left.trans 𝔽.le)) fun _ _ _ h => ⟨𝔽.act_mem z h.1, idelic_act h.2 a⟩).toSitedFieldEmbedding

theorem incl_act (a : (z, u) ∈ R) (X : (part R 𝔽).lin.Sub ι) : (part R 𝔽).incl (act 𝔽 a X) = N.act z ((part R 𝔽).incl X) :=
  have h := (part R 𝔽).incl_mem X
  (part R 𝔽).incl_retract ⟨𝔽.act_mem z h.1, idelic_act h.2 a⟩

end SteinbergRankThree.Line.Theta
