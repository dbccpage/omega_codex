import Gln.Reciprocity.LocalLanglands.Consequences.BaseChange

set_option backward.isDefEq.respectTransparency false
open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace LocalLanglandsTheory.Tr
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob)

variable {D : Datum} {k : Fld} [NumberField k] {n : ℕ}

def Over (D : Datum) (r : Gal k →* LocalLanglandsTheory.Mat n) (ρ : D.Z → LocalLanglandsTheory.Mat n) : Prop := ∀ (z : D.Z) (g : Gal k), D.gal z = g → ρ z = r g

theorem matches_of (B : Base D) {r : Gal k →* LocalLanglandsTheory.Mat n} {ρ : D.Z → LocalLanglandsTheory.Mat n} (h : Over D r ρ) {A : Isob k} (cA : Compatible A D ρ) : Matches r A := by
  refine ⟨fun P c g hP hg => ?_, fun e u => ?_⟩
  · obtain ⟨p, x, rfl⟩ := B.weil.onto P hP
    rw [← cA.fin p x c g hg, h _ g (Ind.loc_gal B hg c).1]
  · obtain ⟨x, rfl⟩ := B.weil.embOnto e
    rw [along_one]
    refine ⟨?_, fun c hc => ?_⟩
    · rw [← cA.complex, h _ 1 (gal_iota x u), map_one, Matrix.trace_one, Fintype.card_fin]
    · have e : D.gal (x⁻¹ * D.j * x) = c := by
        rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_iff_eq_mul]
        exact AlgEquiv.ext fun a => D.e.injective ((D.j_gal (D.gal x a)).trans (hc a).symm)
      rw [← cA.real x u ((((B.bridge k).2 D).1 _).2 (by rw [e]; exact c.2)), h _ c ((gal_j x u).trans e)]

theorem irred (B : Base D) {r : Gal k →* LocalLanglandsTheory.Mat n} {ρ : D.Z → LocalLanglandsTheory.Mat n} (h : Over D r ρ) : Irred r ↔ LocalLanglandsTheory.Irreducible k D ρ := by
  refine and_congr_right fun _ => forall_congr' fun V => imp_congr_left ⟨fun a z hz y hy => ?_, fun a g y hy => ?_⟩
  · rw [h z ⟨_, (((B.bridge k).2 D).1 z).1 hz⟩ rfl]
    exact a _ y hy
  · obtain ⟨z, hz⟩ := D.onto (g : GQ)
    rw [← h z g hz]
    exact a z ((((B.bridge k).2 D).1 z).2 (by rw [hz]; exact g.2)) y hy

theorem strongArtin (B : Base D) (C : Correspondence D) : StrongArtin := by
  intro k _ n r hr
  obtain ⟨hu, N, fd, hN⟩ := hr
  have bk := ((B.bridge k).2 D).1
  obtain ⟨ρ, h⟩ : ∃ ρ : D.Z → LocalLanglandsTheory.Mat n, Over D r ρ :=
    ⟨fun z => if hz : D.gal z ∈ Gal k then r ⟨_, hz⟩ else 1, fun z g e => (dif_pos (by rw [e]; exact g.2)).trans (congrArg r (Subtype.ext e))⟩
  have hρ : D.IsRep (inc k) ρ := by
    refine ⟨(h 1 1 (map_one _)).trans (map_one r), fun a b ha hb => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · rw [h a ⟨_, (bk a).1 ha⟩ rfl, h b ⟨_, (bk b).1 hb⟩ rfl, h (a * b) (⟨_, (bk a).1 ha⟩ * ⟨_, (bk b).1 hb⟩) (map_mul _ _ _), map_mul]
    · rw [h a ⟨_, (bk a).1 ha⟩ rfl]
      exact hu _
    · have ho : IsOpen {z | D.gal (a⁻¹ * z) ∈ Gal N} := (CharactersWithLocalConditions.isOpen_Gal N).preimage (B.weil.galCont.comp (continuous_const.mul continuous_id))
      have h1 : ∀ᶠ z in nhds a, D.gal (a⁻¹ * z) ∈ Gal N := ho.mem_nhds (by simp)
      refine (continuousWithinAt_const (b := ρ a)).congr_of_eventuallyEq ?_ rfl
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz'
      have h2 := hN ((⟨_, (bk a).1 ha⟩ : Gal k)⁻¹ * ⟨_, (bk z).1 hz'⟩) (by rw [map_mul, map_inv] at hz; exact hz)
      rw [h a ⟨_, (bk a).1 ha⟩ rfl, h z ⟨_, (bk z).1 hz'⟩ rfl, ← mul_one (r ⟨_, (bk a).1 ha⟩), ← h2, ← map_mul, mul_inv_cancel_left]
  obtain ⟨⟨A, ⟨hA, cA⟩, -⟩, h2⟩ := (C k).2 n ρ hρ
  exact ⟨A, hA, matches_of B h cA, fun hi => (h2 A hA cA).1.2 ((irred B h).1 hi)⟩

theorem artinType (B : Base D) (cp : Compatibility D) (C : Correspondence D) : ArtinType := by
  intro k _ π hπ hinf
  have bk := ((B.bridge k).2 D).1
  have hA : AutomorphicTensorProduct.Unit ({π} : Isob k) := fun π' h => by rw [Multiset.mem_singleton.1 h]; exact hπ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : D.Z → LocalLanglandsTheory.Mat π.rk, IsAttachedParameter ({π} : Isob k) D ρ := by
    have e : AutomorphicTensorProduct.rank ({π} : Isob k) = π.rk := by simp [AutomorphicTensorProduct.rank]
    exact e ▸ (B.lawsA k).par _ hA
  obtain ⟨N, fd, hN⟩ := (B.lawsA k).artin _ ρ π hρ hinf
  have R := hρ.2.1
  have key : ∀ a b, D.H (inc k) a → D.gal b = D.gal a → ρ b = ρ a := fun a b ha e => by
    have e1 : D.gal (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
    have h1 : D.H (inc k) (a⁻¹ * b) := (bk _).2 (by rw [e1]; exact one_mem _)
    have := R.mul a _ ha h1
    rwa [mul_inv_cancel_left, hN _ h1 (by rw [e1]; exact one_mem _), mul_one] at this
  choose y hy using fun g : Gal k => D.onto (g : GQ)
  have hH : ∀ g, D.H (inc k) (y g) := fun g => (bk _).2 (by rw [hy]; exact g.2)
  let r : Gal k →* LocalLanglandsTheory.Mat π.rk :=
    { toFun := fun g => ρ (y g)
      map_one' := (key _ 1 (hH 1) (by rw [hy, map_one]; rfl)).symm.trans R.one
      map_mul' := fun a b => (key _ (y a * y b) (hH (a * b)) (by rw [map_mul, hy, hy, hy]; rfl)).symm.trans (R.mul _ _ (hH a) (hH b)) }
  have h : Over D r ρ := fun z g e => key _ z (hH g) (e.trans (hy g).symm)
  have cA := cp k _ _ ρ hρ
  exact ⟨r, ⟨fun g => R.unitary _ (hH g), N, fd, fun g hg => hN _ (hH g) (by rw [hy]; exact hg)⟩,
    (irred B h).2 ((((C k).2 _ ρ R).2 _ hA cA).1.1 (Multiset.card_singleton π)), matches_of B h cA⟩

end LocalLanglandsTheory.Tr

namespace LocalLanglandsTheory
theorem s_transfers : St_transfers := fun ir _ B cp C => ⟨Tr.baseChange B C, Tr.autInd ir B C, Tr.strongArtin B C, Tr.artinType B cp C⟩

end LocalLanglandsTheory
