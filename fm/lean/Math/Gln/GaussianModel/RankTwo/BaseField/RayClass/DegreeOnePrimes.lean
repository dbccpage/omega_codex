import Gln.GaussianModel.RankTwo.BaseField.RayClass.FixedPointCount
import Gln.GaussianModel.Foundations.Motives.NumberFields.Cover.Kronecker

noncomputable section
namespace RayClassTheory
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField Filter
open GaussianFoundations.Ideles (Place pnorm DegOne)
variable (F : Type) [Field F] [NumberField F]

abbrev Ones (p : ℕ) : Type := {𝔭 : DegOne F // pnorm 𝔭.1 = p}

instance (p) : Finite (Ones F p) :=
  Set.Finite.to_subtype (s := {𝔭 : DegOne F | pnorm 𝔭.1 = p}) (((Ideles.finite_pnorm_le F p).preimage Subtype.val_injective.injOn).subset fun _ h => Nat.cast_le (α := ℝ).2 h.le)

def embPerm : GalQ →* Equiv.Perm (F →+* Qbar) :=
  .mk' (fun σ => ⟨(σ : Qbar →+* Qbar).comp, (σ.symm : Qbar →+* Qbar).comp, fun _ => by ext; simp, fun _ => by ext; simp⟩) fun _ _ => rfl

theorem isOpen_ker_embPerm : IsOpen ((embPerm F).ker : Set GalQ) := by
  let b := Module.finBasis ℚ F
  convert isOpen_iInter_of_finite fun f : F →+* Qbar => isOpen_iInter_of_finite fun i => GalQ.isOpen_apply (f (b i)) (f (b i))
  refine Set.ext fun σ => ⟨fun (h : _ = _) => Set.mem_iInter₂.2 fun f i => congr($h f (b i)), fun h => Equiv.ext fun f => RingHom.ext fun x => ?_⟩
  exact congr($(b.ext (f₁ := (embPerm F σ f).toAddMonoidHom.toRatLinearMap) (f₂ := f.toAddMonoidHom.toRatLinearMap) (Set.mem_iInter₂.1 h f)) x)

theorem fixed_embPerm_le : ∀ᶠ p : Nat.Primes in cofinite, ∀ σ, IsFrobenius p σ → fixed (embPerm F σ) ≤ Nat.card (Ones F p) := by
  have apart (f g : F →+* Qbar) : ∀ᶠ p : Nat.Primes in cofinite, ∀ P : Ideal (𝓞 Qbar), P.IsPrime → (p.1 : 𝓞 Qbar) ∈ P →
      (∀ x, RingOfIntegers.mapRingHom f x - RingOfIntegers.mapRingHom g x ∈ P) → f = g := by
    by_cases! e : ∀ x, RingOfIntegers.mapRingHom f x = RingOfIntegers.mapRingHom g x
    · exact .of_forall fun _ _ _ _ _ => IsFractionRing.ringHom_ext (A := 𝓞 F) fun x => congrArg Subtype.val (e x)
    obtain ⟨x, ne⟩ := e
    obtain ⟨n, z, d⟩ := (RingOfIntegers.isIntegral _).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.2 ne))
    filter_upwards [(Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).eventually_gt_atTop n.natAbs] with p l P h m k
    have := (Arithmetic.liesOver p.2 m).1.ge (P.mem_of_dvd d (k x))
    exact (l.not_ge (Nat.le_of_dvd (by simpa) (Int.natCast_dvd.1 (Ideal.mem_span_singleton.1 this)))).elim
  filter_upwards [eventually_all.2 fun f => eventually_all.2 (apart f)] with p apart σ ⟨P, h, m, frob⟩
  have one (f : {f // embPerm F σ f = f}) : P.comap (RingOfIntegers.mapRingHom f.1) ∈ ones F p := ⟨inferInstance, by simpa, fun x => by
    simpa [show σ • RingOfIntegers.mapRingHom f.1 x = RingOfIntegers.mapRingHom f.1 x from Subtype.ext congr($(f.2) x)] using frob (RingOfIntegers.mapRingHom f.1 x)⟩
  choose 𝔭 c e using fun f => (ones_eq p.2).le (one f)
  refine Nat.card_le_card_of_injective (fun f => ⟨𝔭 f, c f⟩) fun f g k => Subtype.ext (apart _ _ P h m fun x => ?_)
  have := Fact.mk p.2
  obtain ⟨n, (d : n • _ = _)⟩ := mem_zmultiples_of_prime_card (G := 𝓞 F ⧸ (𝔭 f).1.asIdeal) (g' := Ideal.Quotient.mk _ x) (c f) one_ne_zero
  have m : x - n ∈ (𝔭 f).1.asIdeal := Ideal.Quotient.eq.1 (by simpa using d.symm)
  have (g) (k : 𝔭 f = 𝔭 g) : RingOfIntegers.mapRingHom g.1 x - n ∈ P := by
    rw [← map_intCast (RingOfIntegers.mapRingHom g.1), ← RingHom.map_sub]; exact (e g).le (k ▸ m)
  simpa using sub_mem (this f rfl) (this g (Subtype.mk.inj k))

end RayClassTheory
