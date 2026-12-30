import Gln.GaussianModel.Foundations.ArtinReciprocity.Main
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.KummerExtension

noncomputable section
namespace SteinbergForms.Hasse
open NumberField GaussianFoundations.Artin Polynomial

variable {E : Type} [Field E] [NumberField E] {ζ : E} {n : ℕ}

theorem exists_eq_root_mul {R : Type} [CommRing R] [IsDomain R] {ζ x y : R} (h : IsPrimitiveRoot ζ n) (p : 0 < n) (Q : Ideal R) [Q.IsPrime]
    (m : x ^ n - y ^ n ∈ Q) : ∃ i : ℕ, x - ζ ^ i * y ∈ Q := by
  have := congr(eval x $(X_pow_sub_C_eq_prod h p (α := y) rfl))
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at this
  exact (Ideal.IsPrime.prod_mem_iff.1 (this ▸ m)).imp fun _ => And.right

theorem exists_root (h : IsPrimitiveRoot ζ n) (p : 0 < n) {a : ℤ} {N : ℕ} (res : ∀ q > N, q.Prime → ∃ y : ℤ, (q : ℤ) ∣ a - y ^ n) : ∃ x : E, x ^ n = a := by
  obtain rfl | z := eq_or_ne a 0
  · exact ⟨0, by simp [p.ne']⟩
  obtain ⟨L, _, _, _, _, α, e, ext⟩ : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L) (_ : IsGalois E L) (α : L), α ^ n = a ∧
      ∀ g : Gal(L/E), (∀ x : L, x ^ n = a → g x = x) → g = 1 := by
    let f := X ^ n - C (a : E)
    have r (x : f.SplittingField) : aeval x f = 0 ↔ x ^ n = a := by simp [f, sub_eq_zero]
    obtain ⟨α, e⟩ := (SplittingField.splits f).exists_eval_eq_zero (by rw [degree_map, degree_X_pow_sub_C p]; exact_mod_cast p.ne')
    exact ⟨f.SplittingField, inferInstance, .of_module_finite E _, inferInstance, {}, α, (r α).1 (by simpa using e),
      fun g k => Gal.ext f fun x m => k x ((r x).1 (mem_rootSet.1 m).2)⟩
  have α0 : α ≠ 0 := by rintro rfl; simp [p.ne', eq_comm, z] at e
  have k := h.map_of_injective (algebraMap E L).injective
  have root {x : L} (f : x ^ n = a) : ∃ c : E, x = algebraMap E L c * α :=
    have ⟨i, m⟩ := exists_eq_root_mul (x := x) (y := α) k p ⊥ (by simp [e, f]); ⟨ζ ^ i, by simpa [sub_eq_zero] using m⟩
  replace ext (g : Gal(L/E)) (f : g α = α) := ext g fun x r => by obtain ⟨c, rfl⟩ := root r; simp [f]
  have : IsCyclic Gal(L/E) := isCyclic_of_injective_ringHom (R := L) ⟨⟨fun g => g α / α, div_self α0⟩, fun g g' => by
    obtain ⟨c, f⟩ := root (x := g' α) (by simp [← map_pow, e]); simp [f]; field_simp⟩ ((injective_iff_map_eq_one _).2 fun g f => ext g (eq_of_div_eq_one f))
  obtain ⟨α, rfl⟩ : ∃ β : 𝓞 L, β = α := ⟨⟨α, IsIntegral.of_pow p (e ▸ isIntegral_intCast a)⟩, rfl⟩
  obtain ⟨r, B, _, ψ, ray, norm, card⟩ := first_inequality E L
  have : Subsingleton Gal(L/E) := Finite.card_le_one_iff_subsingleton.1 <| card.trans <| (Set.ncard_le_ncard (t := {1}) (by
    rintro _ ⟨I, w, rfl⟩
    obtain ⟨q, prime, l, w, c⟩ := ray.exists_prime w (N + ∑ g : Gal(L/E), (Ideal.span {g • α - α}).absNorm)
    have := isMaximal_of_prime prime
    obtain ⟨Q, _, o⟩ := q.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L)
    have dvd : q.absNorm ∣ Q.absNorm := Ideal.absNorm_pow_inertiaDeg q Q ▸ dvd_pow_self _ (Ideal.inertiaDeg_pos ..).ne'
    have mem : (q.absNorm : 𝓞 L) ∈ Q := by simpa using (Ideal.mem_of_liesOver Q q _).1 q.absNorm_mem
    obtain ⟨rfl⟩ := o
    obtain ⟨g, f⟩ := exists_frob E Q
    obtain rfl : g = 1 := ext g <| congrArg ((↑) : 𝓞 L → L) (show g • α = α from by_contra fun ne => by
      have := NeZero.of_pos p
      obtain ⟨y, d⟩ := res _ (by omega) prime
      obtain ⟨i, m⟩ := exists_eq_root_mul (x := α) (y := y) k.toInteger_isPrimitiveRoot p Q <| Q.mem_of_dvd (by
        rw [show α ^ n = a from RingOfIntegers.ext e]; simpa using map_dvd (Int.castRingHom (𝓞 L)) d) mem
      have fix : g • (k.toInteger ^ i * y) = k.toInteger ^ i * y := RingOfIntegers.ext (show g (algebraMap E L ζ ^ i * y) = algebraMap E L ζ ^ i * y by simp)
      have : g • α - α ∈ Q := by simpa only [smul_sub, fix, sub_sub_sub_cancel_right] using sub_mem (show g • (α - _) ∈ Q from f.le_comap m) m
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero (by simpa [sub_eq_zero])) (dvd.trans (Ideal.absNorm_dvd_absNorm_of_le (Q.span_singleton_le_iff_mem.2 this)))
      have := Finset.single_le_sum (f := fun g : Gal(L/E) => (Ideal.span {g • α - α}).absNorm) (by simp) (Finset.mem_univ g)
      omega)
    rw [← relNorm_eq_under f] at w c
    exact c.symm.trans (norm _ (away_relNorm.1 w)))).trans (Set.ncard_singleton _).le
  obtain ⟨x, f⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := E) (α : L)).2 fun g => Subsingleton.elim 1 g ▸ rfl
  exact ⟨x, (algebraMap E L).injective (by simp [f, e])⟩

variable {C : Type} [CommGroup C] [Finite C] [IsCyclic C]

theorem mem_of_characters {G : Type} [CommGroup G] [Finite G] {W : Subgroup G} (p : ∀ x, x ^ Nat.card C ∈ W) {x}
    (h : ∀ η : G →* C, W ≤ η.ker → η x = 1) : x ∈ W := by
  obtain ⟨g, o⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
  have := isCyclic_of_surjective _ (toUnits (G := C)).surjective
  have : HasEnoughRootsOfUnity C (Nat.card C) := ⟨⟨g, o ▸ IsPrimitiveRoot.orderOf g⟩, inferInstance⟩
  have := HasEnoughRootsOfUnity.of_dvd C (Monoid.exponent_dvd_of_forall_pow_eq_one (G := G ⧸ W) (n := Nat.card C)
    (QuotientGroup.mk_surjective.forall.2 fun x => (QuotientGroup.eq_one_iff _).2 (p x)))
  by_contra n
  obtain ⟨η, e⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (G ⧸ W) C (mt (QuotientGroup.eq_one_iff x).1 n)
  exact e (Units.ext (h ((Units.coeHom C).comp (η.comp (QuotientGroup.mk' W))) fun y m => by simp [(QuotientGroup.eq_one_iff y).2 m]))

theorem exists_character (h : IsPrimitiveRoot ζ (Nat.card C)) {ι : Type} [Fintype ι] {a : ι → ℤ} (z : ∀ i, a i ≠ 0) (c : ι → C)
    (k : ∀ (e : ι → ℕ) (x : E), x ^ Nat.card C = ∏ i, (a i : E) ^ e i → ∏ i, c i ^ e i = 1) :
    ∃ q ≠ 0, ∃ η : (ZMod q)ˣ →* C, ∀ i, ∃ u : (ZMod q)ˣ, u.1 = a i ∧ η u = c i := by
  classical
  let W : Subgroup (ι → C) :=
    { carrier := {c | ∃ q ≠ 0, ∃ η : (ZMod q)ˣ →* C, ∀ i, ∃ u : (ZMod q)ˣ, u.1 = a i ∧ η u = c i}
      one_mem' := ⟨1, one_ne_zero, 1, fun _ => ⟨1, Subsingleton.elim .., rfl⟩⟩
      inv_mem' := fun ⟨q, z, η, h⟩ => ⟨q, z, η⁻¹, by simpa⟩
      mul_mem' := fun ⟨q, q0, η, h⟩ ⟨r, r0, θ, k⟩ => ⟨q * r, mul_ne_zero q0 r0,
        η.comp (ZMod.unitsMap (dvd_mul_right ..)) * θ.comp (ZMod.unitsMap (dvd_mul_left ..)), fun i => by
          obtain ⟨u, x, e⟩ := h i; obtain ⟨v, y, f⟩ := k i
          obtain ⟨w, s⟩ := (ZMod.coe_int_isUnit_iff_isCoprime (a i) (q * r)).2 <|
            ((ZMod.coe_int_isUnit_iff_isCoprime ..).1 (x ▸ u.isUnit)).mul_left ((ZMod.coe_int_isUnit_iff_isCoprime ..).1 (y ▸ v.isUnit))
          refine ⟨w, s, congr($((congrArg η (Units.ext ?_)).trans e) * $((congrArg θ (Units.ext ?_)).trans f))⟩ <;> simp [ZMod.unitsMap_def, s, x, y]⟩ }
  refine mem_of_characters (C := C) (W := W) (fun x => (funext fun _ => pow_card_eq_one' : x ^ Nat.card C = 1) ▸ one_mem W) fun φ le => ?_
  obtain ⟨e, val⟩ : ∃ e : ι → ℕ, ∀ c, φ c = ∏ i, c i ^ e i := by
    obtain ⟨g, m⟩ := IsCyclic.exists_monoid_generator (α := C)
    choose l e using m
    refine ⟨fun i => l (φ (Pi.mulSingle i g)), fun c => ?_⟩
    conv_lhs => rw [← Finset.univ_prod_mulSingle c, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    beta_reduce at e; rw [← e (c i), Pi.mulSingle_pow, map_pow, pow_right_comm, e]
  obtain ⟨x, r⟩ := exists_root h Nat.card_pos (a := ∏ i, a i ^ e i) (N := ∑ i, (a i).natAbs) fun q l p => by
    have := Fact.mk p
    let u (i) : (ZMod q)ˣ := .mk0 (a i) fun e => l.not_ge <| (Nat.le_of_dvd (Int.natAbs_pos.2 (z i))
      (Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 e))).trans (Finset.single_le_sum (f := fun i => (a i).natAbs) (by simp) (Finset.mem_univ i))
    obtain ⟨y, f⟩ := mem_of_characters (C := C) (W := (powMonoidHom (Nat.card C)).range) (x := ∏ i, u i ^ e i) (fun x => ⟨x, rfl⟩) fun η _ => by
      simpa [val] using le (x := η ∘ u) ⟨q, p.ne_zero, η, fun i => ⟨u i, rfl, rfl⟩⟩
    exact ⟨y.1.val, (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (by simpa [u] using congr($f.1))⟩
  rw [val, k e x (by simpa using r)]

end SteinbergForms.Hasse
