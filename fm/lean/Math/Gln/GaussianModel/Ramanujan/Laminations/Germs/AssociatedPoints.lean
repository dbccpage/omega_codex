import Gln.GaussianModel.Ramanujan.Variety.Points.AssociatedPoints
import Gln.GaussianModel.Ramanujan.Variety.Smooth.FlatOn
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Sections

namespace RamanujanBound.Variety

open TensorProduct

variable {k : Type} [CommRing k] {X : Variety k} {J : Ideal X.A} {g : X.G}

theorem exists_irr_pow_le (h : ∀ x : X.Point, ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val ∈ J) : ∃ n, X.irr ^ n ≤ J := by
  have e (a : X.A) : a • (Submodule.Quotient.mk 1 : X.A ⧸ J) = 0 ↔ a ∈ J := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one]
  exact (mem_torsion_iff_pow.1 (mem_torsion_iff_forms.2 fun x => (h x).imp fun _ m => ⟨m.1, (e _).2 m.2⟩)).imp fun _ h a m => (e a).1 (h a m)

theorem H_eq_of_forms {M : Type} [AddCommGroup M] [Module X.A M] {b c : X.H 0 M}
    (h : ∀ x : X.Point, ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • b = s.val • c) : b = c := by
  rw [← sub_eq_zero, ← Submodule.mem_bot X.A, ← X.torsion_H M, mem_torsion_iff_forms]
  simpa only [smul_sub, sub_eq_zero]

theorem Mod.exists_glue_forms (M : X.Mod) {ι : Type} {s : ι → X.Form} {m : ι → M} (cover : ∀ x : X.Point, ∃ i, (s i).val ∉ x.ideal)
    (mem : ∀ i, m i ∈ M.deg (g + (s i).deg)) (h : ∀ i j, (s i).val • m j - (s j).val • m i ∈ X.torsion M) :
    ∃ b ∈ (M.H 0).deg g, ∀ i, (s i).val • b = X.toH M (m i) := by
  obtain ⟨b, e⟩ := exists_glue _ ((irr_le_radical_span s).2 cover) (fun i => X.toH M (m i)) fun i j => by
    simpa [sub_eq_zero] using toH_eq_zero.2 (h i j)
  refine ⟨_, (M.H 0).proj_mem g b, fun i => ?_⟩
  rw [← (M.H 0).proj_add_smul (s i).mem, e, add_comm]
  exact (M.H 0).proj_of_mem (M.toH.map_mem (mem i))

variable [IsNoetherianRing X.A] [X.Homog J]

variable (J) in
theorem Point.exists_primary_part (y : X.Point) : ∃ J', X.Homog J' ∧ J ≤ J' ∧ (∀ x ∈ X.ass (X.A ⧸ J'), x ≤ y) ∧
    ∃ t : X.Form, t.val ∉ y.ideal ∧ ∀ a ∈ J', t.val * a ∈ J := by
  let c (t : X.Form) : Ideal X.A := J.colon (Ideal.span {t.val})
  have mem t a : a ∈ c t ↔ a * t.val ∈ J := Ideal.mem_colon_span_singleton
  obtain ⟨_, ⟨t, ht, rfl⟩, max⟩ := (wellFounded_gt (α := Ideal X.A)).has_min (c '' {t | t.val ∉ y.ideal}) ⟨_, 1, y.ideal.one_notMem, rfl⟩
  have : X.Homog (c t) := .of_mod <| X.O.homog_of_proj fun g a h => (mem ..).2 <| by
    have := X.O.proj_mem_of_mem (S := J) ((mem ..).1 h) (g + t.deg)
    rwa [← smul_eq_mul (α := X.A), X.O.proj_smul_right t.mem, add_sub_cancel_right] at this
  refine ⟨_, this, fun a h => (mem ..).2 (J.mul_mem_right _ h), fun x hx => le_of_forms fun u hu => ?_, t, ht, fun a h => mul_comm a _ ▸ (mem ..).1 h⟩
  by_contra n
  obtain ⟨-, b, -, e⟩ := (X.O.quot (c t)).mem_associatedPoints_iff_homogeneous.1 hx
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  simp only [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem, smul_eq_mul] at e
  refine max _ ⟨t * u, y.isPrime.mul_notMem ht n, rfl⟩ (SetLike.lt_iff_le_and_exists.2 ⟨fun a h => ?_, b, ?_, fun h => ?_⟩) <;> rw [mem] at *
  · rw [Form.val_mul, ← mul_assoc]; exact J.mul_mem_right _ h
  · convert (e _).2 hu using 1; rw [Form.val_mul]; ring
  · exact x.ideal.one_notMem ((e 1).1 (by rwa [one_mul]))

theorem FlatOn.exists_smul_mem_of_associatedPoints {M : Type} [AddCommGroup M] [Module X.A M] {z : X.Point} (flat : X.FlatOn {z} M) {m : M}
    (h : ∀ x ∈ X.ass (X.A ⧸ J), x ≤ z → ∃ a ∉ x.ideal, a • m ∈ (J • ⊤ : Submodule X.A M)) : ∃ a ∉ z.ideal, a • m ∈ (J • ⊤ : Submodule X.A M) := by
  let v := (quotTensorEquivQuotSMul M J).symm (Submodule.Quotient.mk m)
  have e (a : X.A) : a • m ∈ (J • ⊤ : Submodule X.A M) ↔ a • v = 0 := by
    rw [← map_smul, LinearEquiv.map_eq_zero_iff, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  simp only [e] at h ⊢
  have : ¬ (Ideal.torsionOf X.A _ v : Set X.A) ⊆ ⋃ x ∈ {x ∈ X.ass (X.A ⧸ J) | x ≤ z}, x.ideal := by
    rw [Ideal.subset_union_prime_finite ((finite_associatedPoints_of_finite _).sep _) z z fun x _ _ _ => x.isPrime]
    exact fun ⟨x, m, l⟩ => let ⟨a, n, e⟩ := h x m.1 m.2; n (l e)
  obtain ⟨a, ha, n⟩ := Set.not_subset.1 this
  have i : X.InjOn {z} (LinearMap.lsmul X.A (X.A ⧸ J) a) :=
    (X.O.quot J).injOn_smul_iff.2 (by rintro _ rfl x m l i; exact n (Set.mem_biUnion (x := x) ⟨m, l⟩ i))
  refine injOn_iff.1 (flat.injOn_rTensor i) z rfl v ?_
  rw [show LinearMap.lsmul X.A (X.A ⧸ J) a = a • .id from rfl, LinearMap.rTensor_smul, LinearMap.rTensor_id]
  exact ha

end RamanujanBound.Variety
