import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.IntermediateStatements
import Gln.Results.Clauses.GaloisRepresentations.LGroup.ParameterExtension

set_option autoImplicit false

open NumberField

noncomputable section
namespace MainClauses.ArithmeticGeometry.Twist
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory Transfer
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (CF Isob twI cf)

theorem s_unitary (T : Transfers) (g : St_group) (i : St_invariant) (f : St_fixed) (c : St_character) : St_unitary := fun k K _ _ h G π u inv => by
  obtain ⟨-, -, -, ai, -, -, cu, -, -, -, -, -, ⟨D, hD⟩, -⟩ := id T
  have b := Pairs.base hD
  obtain ⟨r, a⟩ := (b.lawsA K).par {π} fun _ m => Multiset.mem_singleton.1 m ▸ u
  obtain ⟨r₀, cr, e⟩ := Global.exists_hom b a.2.1
  have I := i D hD k K h G {π} _ r a fun σ s => congrArg (fun x => ({cf x π.2} : Isob K)) (inv σ s)
  obtain ⟨ν, ρ₀, cν, fν, iν, cρ, eρ⟩ := g D.Z D.gal k K _ r₀ b.weil.galCont D.onto G cr ((Global.irred b e).1 ((GlobalCorrespondence₂.irr b a).1 rfl)) fun z hz x y xy => by
    rw [← e, ← e, xy]
    exact I z ((Global.mem b z).2 hz) x ((Global.mem b _).2 x.2)
  obtain ⟨ρ, rep, e'⟩ := FunctorialityConsequences.isRep b k ρ₀ cρ
  obtain ⟨χ, t, fχ, aχ, et, tw⟩ := c D hD K ν cν fν
  have aB := tw {π} _ r ρ a (isRep_res b h rep) fun x => by
    rw [e]
    exact (e' ⟨x, (Global.mem b _).1 (Tr.H_sub b h ((Global.mem b _).2 x.2))⟩).trans (eρ x _ rfl)
  obtain ⟨A, bc⟩ := (LGroupGaloisRepresentations.Extend.group (h := h) T hD aB.1 aB.2.1 ((localGlobal.2 D hD).1 K _ _ ρ aB)).2 ⟨ρ, rep, fun _ _ => rfl⟩
  have uA := LGroupGaloisRepresentations.Extend.unit T bc aB.1
  obtain ⟨X, hX, -⟩ := (ai k K h (twI χ {π})).1
  obtain ⟨τ, rfl, -⟩ := ((cu k K h).1 A X _ uA bc hX).1 (Multiset.card_map _ _)
  refine ⟨χ, τ, fχ, f D hD k K h G (cf χ.cusp one_pos) 1 t aχ fun z hz x hx => ?_, uA τ (Multiset.mem_singleton_self τ), bc⟩
  have z₀ := (Global.mem b z).1 hz
  have x₀ := (Global.mem b x).1 hx
  have y₀ : z⁻¹ * x * z ∈ (Gal K).comap D.gal := by
    have := G.2 (D.gal z)⁻¹ (inv_mem z₀) (D.gal x) x₀
    rwa [inv_inv, ← map_inv, ← map_mul, ← map_mul] at this
  exact (et ⟨_, y₀⟩).trans ((congrArg _ (iν z z₀ ⟨x, x₀⟩ ⟨_, y₀⟩ rfl)).trans (et ⟨x, x₀⟩).symm)

end MainClauses.ArithmeticGeometry.Twist
