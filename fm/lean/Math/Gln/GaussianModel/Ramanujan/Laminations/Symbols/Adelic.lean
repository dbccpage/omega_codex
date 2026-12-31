import Gln.GaussianModel.Ramanujan.Laminations.Symbols.Axioms

namespace RamanujanBound.Symbols

open Variety Covering Labels MeasureTheory GaussianFoundations.Laurent

variable {k Γ Ω : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k] [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω}
  [MeasurableConstSMul Γ Ω] [SMulInvariantMeasure Γ Ω 𝒞.μ] {F F' : Fld p} (L : StateLabel F k Γ 𝒞.μ)

instance : Formal.IsRankRing L.R := by
  obtain ⟨R, _, e⟩ := F.exists_embeds
  obtain ⟨j, h⟩ := e.exists_ringHom
  refine ⟨L.regular, fun x => ‖j (L.op x)‖, fun {x} n => ?_, by simp [OpField.rank_mul_le_left], by simp [OpField.rank_mul_le_right], fun {e f} a _ c d => ?_⟩
  · have : 0 < ‖-0 + L.op x‖ := dist_pos.2 ((map_ne_zero_iff _ L.op_injective).2 n).symm
    simpa only [h, neg_zero, zero_add] using this
  · simp only [map_add]
    refine rank_add_of_blocks (e := j (L.op e)) (f := j (L.op e)) ?_ ?_ ?_ ?_ <;> simp only [← map_mul, a, c, d, map_zero]

include L in
theorem nonempty_lamination [IsAlgClosed k] [CharP k p] [Countable k] [Countable Γ] [𝒞.Invariant Γ] {X : Variety k} (C : X.Covering Γ) [H : C.IsCarrier]
    (all : ∀ B, MeasurableSet B → B ∈ 𝒞.sets) (l : F ≤ F') : Nonempty (C.Lamination 𝒞 F') := by
  obtain ⟨_, _, smooth, ⟨⟨x, z⟩, -⟩, _, lef⟩ := H
  have := countable_point X
  have : Countable (Spot C) := Function.Injective.countable (f := fun q : Spot C => (q.pt, q.sheet)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
  have fac := lef.out (Algebra.TensorProduct.includeRight (R := ZMod p) (A := k) (B := L.R)).toRingHom L.ρ
    (by rw [ringChar.eq k p, ← map_natCast (algebraMap (ZMod p) L.R), ZMod.natCast_self, map_zero])
  obtain ⟨g, gen, ⟨U⟩⟩ := exists_column fac
  obtain ⟨a, ha, na⟩ := gen x
  obtain ⟨c, nc, ⟨Φ⟩⟩ := fac x z
  obtain ⟨d, B, ns, -⟩ := x.exists_pBasis p (smooth.regular x z)
  obtain rfl := B.eq_dim ns
  have pow {s : X.Form} (h : s.val ∉ x.ideal) (n : ℕ) : (s ^ n).val ∉ x.ideal := mt (x.isPrime.mem_of_pow_mem n) h
  have np : (pole B ⟨g, a, ha⟩ ^ 4).val ∉ x.ideal := pow (x.isPrime.mul_notMem na (pow ns _)) 4
  have le : X.torsion X.A ≤ x.ideal := X.generic_ideal ▸ generic_le x
  exact ⟨(covariant L).coordinates Φ, c ^ 2 * pole B ⟨g, a, ha⟩ ^ 4, pole B ⟨g, a, ha⟩ ^ 4, _, mt (@le _) (x.isPrime.mul_notMem (pow nc 2) np), mt (@le _) np,
    exists_symbols (a := ⟨g, a, ha⟩) smooth B L U all Φ l, exists_label (a := ⟨g, a, ha⟩) smooth B L U l⟩

end RamanujanBound.Symbols
