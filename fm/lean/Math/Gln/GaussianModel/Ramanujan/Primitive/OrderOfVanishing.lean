import Gln.GaussianModel.Ramanujan.Cycles.FrobeniusGrading.Grading
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Basic

namespace RamanujanBound.Primitive

open Variety

variable {k S E : Type} [Field k] [CommRing S] [CommRing E] [IsDomain E] {X : Variety k} {x y x' y' : X.Point} {a b : X.A} {s t : X.Form}

theorem length_eq_ord (θ : y.Ring →+* S) (sur : Function.Surjective θ) (ker : RingHom.ker θ = x.ideal.map (algebraMap X.A y.Ring)) (a : X.A) :
    Module.length y.Ring (y.Ring ⧸ (x.ideal ⊔ .span {a}).map (algebraMap X.A y.Ring)) = Ring.ord S (θ (algebraMap X.A _ a)) := by
  have : (x.ideal ⊔ .span {a}).map (algebraMap X.A y.Ring) = (Ideal.span {θ (algebraMap X.A _ a)}).comap θ := by
    rw [← Set.image_singleton, ← Ideal.map_span, Ideal.comap_map_of_surjective' _ sur, ker, Ideal.map_sup, Ideal.map_span, sup_comm]; simp
  algebraize [θ]
  rw [Ring.ord, ← Module.length_eq_of_surjective (S := y.Ring) (R := S) sur, this]
  exact (LinearEquiv.ofBijective (Ideal.quotientMapₐ _ (Algebra.ofId y.Ring S) le_rfl).toLinearMap
    ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective (H := le_rfl) sur⟩).length_eq

theorem notMem_of_le (l : x ≤ y) (n : a ∉ y.ideal) : a ∉ x.ideal := fun m => n (l m)

theorem order_congr (h : a - b ∈ x.ideal) : x.order y a = x.order y b := by
  have : x.ideal ⊔ .span {a} = x.ideal ⊔ .span {b} := eq_of_forall_ge_iff fun J => by
    simp only [sup_le_iff, Ideal.span_singleton_le_iff_mem]
    exact and_congr_right fun l => by rw [← J.add_mem_iff_right (l h) (b := b), sub_add_cancel]
  rw [Point.order, this]; rfl

theorem exists_local (f : X.A →+* E) (ker : RingHom.ker f = x.ideal) (l : x ≤ y) : ∃ θ : y.Ring →+* FractionRing E,
    (∀ a, θ (algebraMap X.A _ a) = algebraMap E _ (f a)) ∧ RingHom.ker θ = x.ideal.map (algebraMap X.A y.Ring) := by
  refine ⟨IsLocalization.lift (M := y.ideal.primeCompl) (g := (algebraMap E _).comp f) fun b => ?_, by simp, ?_⟩
  · simpa using fun h => b.2 (l (ker.le h))
  · rw [← IsLocalization.map_under y.ideal.primeCompl y.Ring (RingHom.ker _)]
    congr 1; refine .trans ?_ ker; ext; simp

theorem order_eq_of_local {f f' : X.A →+* E} (ker : RingHom.ker f = x.ideal) (ker' : RingHom.ker f' = x'.ideal) (l : x ≤ y) (l' : x' ≤ y')
    (H : ∀ a, ∃ c, ∃ d ∉ y'.ideal, (a ∉ y.ideal → c ∉ y'.ideal) ∧ f a * f' d = f' c)
    (H' : ∀ a, ∃ c, ∃ d ∉ y.ideal, (a ∉ y'.ideal → c ∉ y.ideal) ∧ f' a * f d = f c) {a' b' : X.A} (n : b ∉ y.ideal) (n' : b' ∉ y'.ideal)
    (e : f a * f' b' = f' a' * f b) : x.order y a = x'.order y' a' := by
  obtain ⟨θ, h, ker⟩ := exists_local f ker l
  obtain ⟨θ', h', ker'⟩ := exists_local f' ker' l'
  have le {y y' : X.Point} {f f' : X.A →+* E} {θ : y.Ring →+* FractionRing E} {θ' : y'.Ring →+* FractionRing E}
      (h : ∀ a, θ (algebraMap X.A _ a) = algebraMap E _ (f a)) (h' : ∀ a, θ' (algebraMap X.A _ a) = algebraMap E _ (f' a))
      (H : ∀ a, ∃ c, ∃ d ∉ y'.ideal, (a ∉ y.ideal → c ∉ y'.ideal) ∧ f a * f' d = f' c) : θ.range ≤ θ'.range := by
    have (a : X.A) : ∃ z, (a ∉ y.ideal → IsUnit z) ∧ θ' z = θ (algebraMap X.A _ a) := by
      obtain ⟨c, d, n, u, e⟩ := H a
      obtain ⟨v, hv⟩ := IsLocalization.map_units y'.Ring (⟨d, n⟩ : y'.ideal.primeCompl)
      refine ⟨algebraMap X.A _ c * ↑v⁻¹, fun n => (IsLocalization.map_units _ (⟨c, u n⟩ : y'.ideal.primeCompl)).mul v⁻¹.isUnit, ?_⟩
      rw [← (v.isUnit.map θ').mul_left_inj, ← map_mul, v.inv_mul_cancel_right, hv, h, h', h', ← e, map_mul]
    rintro _ ⟨z, rfl⟩
    obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj y.ideal.primeCompl z
    obtain ⟨c, -, hc⟩ := this a
    obtain ⟨_, u, hd⟩ := this b
    obtain ⟨v, rfl⟩ := u b.2
    exact ⟨c * ↑v⁻¹, by rw [← (v.isUnit.map θ').mul_left_inj, ← map_mul, v.inv_mul_cancel_right, hc, hd, ← map_mul, e]⟩
  let η := θ'.codRestrict θ.range fun z => le h' h H' ⟨z, rfl⟩
  have same : RingHom.ker η = RingHom.ker θ' := Ideal.ext fun z => Subtype.ext_iff (a1 := η z)
  rw [Point.order, Point.order, length_eq_ord _ θ.rangeRestrict_surjective (θ.ker_rangeRestrict.trans ker),
    length_eq_ord η (fun z => (le h h' H z.2).imp fun _ => Subtype.ext) (same.trans ker'),
    ← Ring.ord_mul_of_isUnit_right ((IsLocalization.map_units y'.Ring (⟨b', n'⟩ : y'.ideal.primeCompl)).map η),
    ← Ring.ord_mul_of_isUnit_right ((IsLocalization.map_units y.Ring (⟨b, n⟩ : y.ideal.primeCompl)).map θ.rangeRestrict) (η _)]
  congr 2; ext
  change θ _ * θ' _ = θ' _ * θ _
  simp only [h, h', ← map_mul, e]

variable [X.Projective]

theorem length_ne_top (h : x ⋖ y) (n : s.val ∉ x.ideal) :
    Module.length y.Ring (y.Ring ⧸ (x.ideal ⊔ .span {s.val}).map (algebraMap X.A y.Ring)) ≠ ⊤ := by
  have : y.ideal ∈ (x.ideal ⊔ .span {s.val}).minimalPrimes ∨ s.val ∉ y.ideal := or_iff_not_imp_right.2 fun m =>
    ⟨⟨y.isPrime, sup_le h.le (by simpa using m)⟩, fun P ⟨_, l⟩ l' => by
      have l : x.ideal ⊔ .span {s.val} ≤ (Point.of P fun i => y.relevant (i.trans l')).ideal := le_core.2 l
      obtain e | e := h.eq_or_eq (c := .of P _) (le_sup_left.trans l) (core_le.trans l')
      exacts [(n (e.le (l (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))).elim, le_trans (α := Ideal X.A) e.ge core_le]⟩
  rcases this with m | m
  · have := IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing ((x.ideal ⊔ .span {s.val}).map (algebraMap X.A y.Ring))
      (by rwa [IsLocalization.minimalPrimes_map y.ideal.primeCompl, Set.mem_preimage, Localization.AtPrime.under_maximalIdeal])
    rw [Module.length_eq_of_surjective (R := y.Ring ⧸ (x.ideal ⊔ .span {s.val}).map (algebraMap X.A y.Ring)) Ideal.Quotient.mk_surjective]
    exact Module.length_ne_top
  · rw [IsLocalization.AtPrime.map_eq_top_of_not_le (p := y.ideal) _ (by simp [m]), Module.length_eq_zero]; simp

theorem order_eq_zero (h : x ⋖ y) (n : s.val ∉ x.ideal) : x.order y s.val = 0 ↔ s.val ∉ y.ideal := by
  rw [Point.order, ENat.toNat_eq_zero, or_iff_left (length_ne_top h n), Module.length_eq_zero_iff, Ideal.Quotient.subsingleton_iff,
    iff_not_comm, ← Ne, IsLocalization.map_algebraMap_ne_top_iff_disjoint y.ideal.primeCompl]
  refine .trans ?_ (Set.disjoint_compl_left_iff_subset (s := (y.ideal : Set X.A))).symm
  simp [Point.le_def.1 h.le]

theorem order_mul (h : x ⋖ y) (n : s.val ∉ x.ideal) (n' : t.val ∉ x.ideal) : x.order y (s * t).val = x.order y s.val + x.order y t.val := by
  have d : Disjoint (y.ideal.primeCompl : Set X.A) x.ideal := Set.disjoint_compl_left_iff_subset.2 h.le
  have := IsLocalization.isPrime_of_isPrime_disjoint _ y.Ring _ x.isPrime d
  rw [Point.order, Point.order, Point.order, ← ENat.toNat_add (length_ne_top h n) (length_ne_top h n')]
  simp only [length_eq_ord _ Ideal.Quotient.mk_surjective Ideal.mk_ker, Form.val_mul, map_mul]
  rw [Ring.ord_mul]
  rwa [mem_nonZeroDivisors_iff_ne_zero, Ne, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_under,
    IsLocalization.under_map_of_isPrime_disjoint _ y.Ring x.isPrime d]

theorem order_unit_mul (h : x ⋖ y) (n : s.val ∉ y.ideal) (n' : t.val ∉ x.ideal) : x.order y (s * t).val = x.order y t.val := by
  rw [order_mul h (notMem_of_le h.le n) n', (order_eq_zero h (notMem_of_le h.le n)).2 n, zero_add]

theorem finite_divisors (n : s.val ∉ x.ideal) : {y | x ⋖ y ∧ s.val ∈ y.ideal}.Finite := by
  refine (finite_top_dim (n := x.dim - 1) (isClosed_zeros (x.ideal ⊔ .span {s.val})) fun y m => ?_).subset fun y ⟨h, m⟩ => ?_
  · obtain ⟨l, m⟩ : x ≤ y ∧ s.val ∈ y.ideal := by simpa [Point.le_def] using m
    exact Nat.le_sub_one_of_lt (Point.dim_lt (l.lt_of_ne (by rintro rfl; exact n m)))
  · exact ⟨by simpa [m] using Point.le_def.1 h.le, by simp [Point.dim_covBy h]⟩

end RamanujanBound.Primitive
