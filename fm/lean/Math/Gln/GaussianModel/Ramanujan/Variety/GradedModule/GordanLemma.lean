import Gln.GaussianModel.Ramanujan.Variety.Constructions

noncomputable section
namespace RamanujanBound.Variety
variable {k : Type} [CommRing k] (X : Variety k) {Y : Variety k}

theorem exists_adjoin_eq_top [h : Algebra.FiniteType k X.A] : ∃ (n : ℕ) (s : Fin n → X.Form), Algebra.adjoin k (.range fun i => (s i).val) = ⊤ := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ a : t, X.O.degrees a)
  refine ⟨n, fun i => ⟨(e.symm i).2, X.O.proj (e.symm i).2 (e.symm i).1, X.O.proj_mem ..⟩, top_le_iff.1 (ht.ge.trans (Algebra.adjoin_le fun a ha => ?_))⟩
  rw [SetLike.mem_coe, ← X.O.sum_proj a]
  exact sum_mem fun g hg => Algebra.subset_adjoin ⟨e ⟨⟨a, ha⟩, g, hg⟩, by dsimp only; rw [e.symm_apply_apply]⟩

theorem deg_le_of_monomials {ι : Type*} [Fintype ι] {s : ι → X.Form} (e : Algebra.adjoin k (.range fun i => (s i).val) = ⊤) {g : X.G}
    {V : Submodule k X.A} (h : ∀ d : ι → ℕ, ∑ i, d i • (s i).deg = g → ∏ i, (s i).val ^ d i ∈ V) : X.deg g ≤ V := fun a ha => by
  rw [← X.O.proj_of_mem ha]
  suffices (Algebra.adjoin k (.range fun i => (s i).val)).toSubmodule ≤ V.comap (X.O.proj g) from this (e.ge trivial)
  rw [Algebra.adjoin_eq_span, Submodule.span_le]
  intro b hb
  obtain ⟨d, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 hb
  rw [SetLike.mem_coe, Submodule.mem_comap, X.O.proj_eq_ite (SetLike.prod_pow_mem_graded X.deg _ _ d fun i _ => (s i).mem)]
  split_ifs with q
  exacts [h d q, zero_mem _]

variable {X} in
theorem Map.finiteType_of_bijOn (f : Map Y X) [f.Linear] [Algebra.FiniteType k Y.A] [fg : AddGroup.FG X.G]
    (h : ∀ g, Set.BijOn f.ring (X.deg g) (Y.deg (f.deg g))) : Algebra.FiniteType k X.A := by
  obtain ⟨n, s, hs⟩ := Y.exists_adjoin_eq_top
  obtain ⟨m, π, hπ⟩ := AddSubmonoid.fg_iff_exists_fin_addMonoidHom.1 (AddGroup.fg_iff_addMonoid_fg.1 fg).fg_top
  let w : (Fin n → ℕ) →+ Y.G := (Fintype.linearCombination ℕ fun i => (s i).deg).toAddMonoidHom
  obtain ⟨t, ht⟩ := AddSubmonoid.fg_eqLocusM (w.comp (.fst _ (Fin m → ℕ))) (f.deg.comp (π.comp (.snd ..)))
  have (p) (hp : p ∈ t) : ∃ a ∈ X.deg (π p.2), f.ring a = ∏ i, (s i).val ^ p.1 i := (h _).surjOn <| by
    rw [← show w p.1 = f.deg (π p.2) from ht.le (AddSubmonoid.subset_closure hp)]
    exact SetLike.prod_pow_mem_graded Y.deg _ _ (F := .univ) p.1 fun i _ => (s i).mem
  choose! a ha e using this
  let B := Algebra.adjoin k (a '' t)
  have key (p) (hp : p ∈ AddSubmonoid.closure (t : Set ((Fin n → ℕ) × (Fin m → ℕ)))) :
      ∃ a, (a ∈ X.deg (π p.2) ∧ a ∈ B) ∧ f.ring a = ∏ i, (s i).val ^ p.1 i := by
    induction hp using AddSubmonoid.closure_induction with
    | mem p hp => exact ⟨a p, ⟨ha p hp, Algebra.subset_adjoin ⟨p, hp, rfl⟩⟩, e p hp⟩
    | zero => exact ⟨1, by simpa using X.one_mem, by simp⟩
    | add p q _ _ hp hq =>
      obtain ⟨⟨a, ha, e⟩, b, hb, e'⟩ := And.intro hp hq
      exact ⟨a * b, ⟨X.mul_mem ha.1 hb.1 (by simp), B.mul_mem ha.2 hb.2⟩, by simp [e, e', pow_add, Finset.prod_mul_distrib]⟩
  refine ⟨Subalgebra.fg_def.2 ⟨a '' t, Set.toFinite _, Algebra.eq_top_iff.2 (X.O.induction (fun g b hb => ?_) fun _ _ => add_mem)⟩⟩
  obtain ⟨c, rfl⟩ := AddMonoidHom.mrange_eq_top.1 hπ g
  obtain ⟨b', h', e⟩ := Y.deg_le_of_monomials hs (g := f.deg (π c)) (V := (X.deg (π c) ⊓ B.toSubmodule).map f.alg.toLinearMap)
    (fun d hd => key (d, c) (ht.ge hd)) (f.map_mem hb)
  exact (h _).injOn h'.1 hb e ▸ h'.2

end RamanujanBound.Variety
