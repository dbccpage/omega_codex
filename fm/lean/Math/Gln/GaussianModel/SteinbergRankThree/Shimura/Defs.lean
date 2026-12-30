import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.Defs
import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.Defs

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Motives
open GaussianFoundations.Ideles (Idele)

variable [Datum] {Z : Flow} {p : ℕ} [Fact p.Prime]

def CMPoint.setoid : Setoid (Gt × Special) where
  r a b := ∃ δ, a.1 = b.1 * toGt δ ∧ δ • a.2 = b.2
  iseqv := ⟨fun _ => ⟨1, by simp⟩, fun ⟨δ, a, b⟩ => ⟨δ⁻¹, by simp [a, ← b]⟩,
    fun ⟨δ, a, b⟩ ⟨ε, c, d⟩ => ⟨ε * δ, by simp [a, c, mul_assoc], by rw [mul_smul, b, d]⟩⟩

def CMPoint : Type := Quotient CMPoint.setoid

def Special.point (x : Special) : CMPoint := Quotient.mk _ (1, x)

instance : MulAction Gt CMPoint where
  smul g := Quotient.map (sa := CMPoint.setoid) (sb := CMPoint.setoid) (fun a => (g * a.1, a.2)) fun _ _ ⟨δ, a, b⟩ => ⟨δ, by simp [a, mul_assoc], b⟩
  one_smul := Quotient.ind fun a => Quotient.sound ⟨1, by simp⟩
  mul_smul g h := Quotient.ind fun a => Quotient.sound ⟨1, by simp [mul_assoc]⟩

theorem CMPoint.exists_eq (y : CMPoint) : ∃ (g : Gt) (x : Special), g • x.point = y :=
  y.inductionOn fun a => ⟨a.1, a.2, Quotient.sound ⟨1, by simp⟩⟩

theorem CMPoint.eq_iff {g h : Gt} {x y : Special} : g • x.point = h • y.point ↔ ∃ δ, g = h * toGt δ ∧ δ • x = y :=
  (Quotient.eq (r := CMPoint.setoid)).trans (show (∃ δ, g * 1 = h * 1 * toGt δ ∧ δ • x = y) ↔ _ by simp)

def CMPoint.Ordinary (ι : Qbar →+* PadicAlgCl p) (s : Split ℚ_[p]) (y : CMPoint) : Prop := ∃ (g : Gt) (x : Special), g • x.point = y ∧ ∀ a,
  let m := s.mat (g.1.1 * addr (x.incl a) * g.1⁻¹.1)
  Commute m (Matrix.single 0 0 1) ∧ ι (x.emb a) = algebraMap ℚ_[p] _ (m 0 0)

def firstGL {K : Type} [CommRing K] : Kˣ →* GL (Fin 3) K :=
  Units.map ((Matrix.diagonalRingHom (Fin 3) K).toMonoidHom.comp (MonoidHom.mulSingle (fun _ => K) 0))

namespace Weil
variable (W : Weil Z)

def pairs : Subgroup (Z × Addrˣ) :=
  (((W.artin embE).rel.comap (.prodMap (.id Z) (QuotientGroup.mk' _))).map (.prodMap (.id Z) (Units.map (Away.proj lam).toMonoidHom))).comap
    (.prodMap (.id Z) unitReducedNorm₂)

theorem mem_pairs {z : Z} {h : Addrˣ} :
    (z, h) ∈ W.pairs ↔ ∃ t : Idele E, (z, (t : Ideles.Class E)) ∈ (W.artin embE).rel ∧ Away.proj lam t = reducedNorm₂ h.1 := by
  simp [pairs, Units.ext_iff]

def Moves (φ : Z × Addrˣ) (y y' : CMPoint) : Prop := ∃ (x : Special) (g g' : Gt) (t : Idele x.F),
  g • x.point = y ∧ g' • x.point = y' ∧ (φ.1, (t : Ideles.Class x.F)) ∈ (W.artin x.emb).rel ∧ φ.2 * g' = g * x.idele t

variable {W} {H : Subgroup Z}

def Local.Selects (𝒟 : W.Local p H) (s : Split ℚ_[p]) : Prop := ∀ a, 𝒟.emb (embE a) = algebraMap ℚ_[p] _ (s.val (algebraMap E Scal a))

def Local.pair (𝒟 : W.Local p H) (s : Split ℚ_[p]) : H →* Z × Addrˣ := H.subtype.prod (s.gl.comp (firstGL.comp 𝒟.val.toMonoidHom))

end Weil
end SteinbergRankThree
