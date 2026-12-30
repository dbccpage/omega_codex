import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.PrimeTransport

namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois
open GaussianFoundations.Ideles (Place)

theorem exists_addEquiv {Ω : Lin} {Θ : Ω.Sub (Unit ⊕ Unit)} (k : IsPacking Θ) (top : Θ.map .fst = ⊤) :
    ∃ θ : Ω.M ≃+ Ω.M, ∀ x, x ∈ Θ ↔ x (.inr ()) = θ (x (.inl ())) := by
  have iso (i : Unit → Unit ⊕ Unit) (s : Θ.map (.pull i) = ⊤) (z : Θ ⊓ Lin.Sub.ker (.pull i) = ⊥) : ∃ a : Θ.group ≃+ Ω.M, ∀ x, a x = x.1 (i ()) :=
    ⟨.ofBijective ((Pi.evalAddMonoidHom _ (i ())).comp Θ.group.subtype)
      ⟨(injective_iff_map_eq_zero _).2 fun x h => Subtype.ext (Lin.Sub.mem_bot.1 (z.le (Lin.Sub.mem_inf.2 ⟨x.2, by simpa [funext_iff, Unique.forall_iff] using h⟩))),
        fun a => by simpa [funext_iff, Unique.forall_iff] using s.ge (Lin.Sub.mem_top (x := fun _ => a))⟩, fun _ => rfl⟩
  obtain ⟨a, ha⟩ := iso .inl top k.functional
  obtain ⟨b, hb⟩ := iso .inr k.target k.injective
  refine ⟨a.symm.trans b, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (hb ⟨x, h⟩).symm.trans (congrArg b (a.eq_symm_apply.2 (ha _)))
  · have : (a.symm (x (.inl ()))).1 = x := funext (Sum.forall.2 ⟨fun _ => (ha _).symm.trans (a.apply_symm_apply _), fun _ => (hb _).symm.trans h.symm⟩)
    exact this ▸ (a.symm _).2

theorem map_fst_eq_top {Ω : Lin} [Ranked Ω] {Θ : Ω.Sub (Unit ⊕ Unit)} (k : IsPacking Θ) : Θ.map .fst = ⊤ := by
  simp [k.packs.map_fst, show packBase Θ = ⊤ from eq_of_le_of_rk_le le_top (by simp [k.rk_base])]

theorem hasSwaps_of_swaps {Ω : Lin} [Tensor Ω] {k : SubField Ω} (swaps : k.Swaps ⊤) : k.toClass.HasSwaps := fun g R c f ι _ X ε p => by
  obtain ⟨Θ, m, o, k, d⟩ := swaps g R c f (X := X) trivial ε p
  obtain ⟨θ, e⟩ := exists_addEquiv k (map_fst_eq_top k)
  exact ⟨θ, Θ, _, m, o, e, fun x => by simp [mem_turn, e, ← funext_iff], d⟩

theorem infinite_place (F : Type) [Field F] [NumberField F] : Infinite (Place F) := by
  have (p : Nat.Primes) : ∃ v : Place F, v.asIdeal.comap (algebraMap ℤ _) = .span {(p.1 : ℤ)} := by
    have := Fact.mk p.2
    obtain ⟨Q, m, e⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := NumberField.RingOfIntegers F) (Ideal.span {(p.1 : ℤ)})
    exact ⟨⟨Q, m.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p.1 : ℤ)}) (by simpa using p.2.ne_zero) Q⟩, e.over.symm⟩
  choose v h using this
  refine .of_injective v fun p q e => Subtype.ext ?_
  exact Int.associated_iff_natAbs.1 (Ideal.span_singleton_eq_span_singleton.1 ((h p).symm.trans (e ▸ h q)))

end SteinbergRankThree.Constants
