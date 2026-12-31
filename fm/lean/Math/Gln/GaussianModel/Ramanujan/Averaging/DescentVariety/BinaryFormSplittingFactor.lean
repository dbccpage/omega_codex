import Mathlib

namespace RamanujanBound.Average.Stage

open Polynomial Finset Function

noncomputable section

variable {ι κ A D : Type} [CommRing A] [CommRing D]

def lin (x : Fin 2 → A) : A[X] := C (x 1) * X + C (x 0)

@[simp] theorem map_lin (φ : A →+* D) (x : Fin 2 → A) : (lin x).map φ = lin fun σ => φ (x σ) := by simp [lin]

theorem natDegree_twistedLinearizations (T : Finset ι) (x : ι → Fin 2 → A) : (∏ i ∈ T, lin (x i)).natDegree ≤ T.card :=
  (natDegree_prod_le ..).trans ((sum_le_card_nsmul _ _ 1 fun _ _ => natDegree_linear_le).trans (by simp))

theorem coeff_lin_zero (x : Fin 2 → A) (p : A[X]) : (lin x * p).coeff 0 = x 0 * p.coeff 0 := by simp [lin]

theorem coeff_lin_succ (x : Fin 2 → A) (p : A[X]) (d) : (lin x * p).coeff (d + 1) = x 1 * p.coeff d + x 0 * p.coeff (d + 1) := by
  simp [lin, add_mul, mul_assoc]

theorem reflect_twistedLinearizations (T : Finset ι) (x : ι → Fin 2 → A) (c : A) (t : ι → A) (h : ∀ i, (x i 0 + x i 1 * c) * t i = -x i 1) :
    (taylor c (∏ i ∈ T, lin (x i))).reflect T.card = C (∏ i ∈ T, (x i 0 + x i 1 * c)) * ∏ i ∈ T, (X - C (t i)) := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons i T _ ih =>
    have e : taylor c (lin (x i)) = C (x i 1) * X + C (x i 0 + x i 1 * c) := by simp [lin]; ring
    rw [prod_cons, taylor_mul, card_cons, add_comm, e, reflect_mul _ _ natDegree_linear_le (by rw [natDegree_taylor]; exact natDegree_twistedLinearizations ..), ih,
      prod_cons, prod_cons, reflect_add, reflect_C_mul, reflect_C, reflect_one_X, C_mul, mul_mul_mul_comm, mul_sub, ← C_mul, h, C_neg]
    ring

variable [DecidableEq κ] (b : ι → κ)

theorem lift_roots [Nontrivial D] (t : ι → D) (T : Finset ι) (φ : A →+* D) (g : κ → A[X]) (monic : ∀ j, (g j).Monic)
    (h : ∀ j, (g j).map φ = ∏ i ∈ T with b i = j, (X - C (t i))) :
    ∃ (E : Type) (_ : CommRing E) (α : A →+* E) (β : E →+* D) (s : ι → E), α.Flat ∧ β.comp α = φ ∧ (∀ i ∈ T, β (s i) = t i) ∧
      ∀ j, (g j).map α = ∏ i ∈ T with b i = j, (X - C (s i)) := by
  let := Classical.decEq ι
  simp only [prod_filter] at h ⊢
  induction T using Finset.cons_induction generalizing A with
  | empty => exact ⟨A, _, .id A, φ, 0, .id A, rfl, by simp, fun j => by simpa using (monic j).eq_one_of_map_eq_one φ (h j)⟩
  | cons i T n ih =>
    let ψ := AdjoinRoot.lift (f := g (b i)) φ (t i) (by rw [← eval_map, h, prod_cons]; simp)
    let ρ := AdjoinRoot.root (g (b i))
    let o := AdjoinRoot.of (g (b i))
    have ψo : ψ.comp o = φ := AdjoinRoot.lift_comp_of _
    have ψρ : ψ ρ = t i := AdjoinRoot.lift_root _
    have m {S : Type} [CommRing S] (x : S) (j) : Monic (if b i = j then X - C x else 1) := by split_ifs; exacts [monic_X_sub_C _, monic_one]
    have dvd (j) : (if b i = j then X - C ρ else 1) ∣ (g j).map o := by
      split_ifs with e
      exacts [e ▸ dvd_iff_isRoot.2 (AdjoinRoot.isRoot_root _), one_dvd _]
    choose q hq using dvd
    obtain ⟨E, _, α, β, s, flat, e, hs, eq⟩ := ih ψ q (fun j => (m ρ j).of_mul_monic_left (hq j ▸ (monic j).map o)) fun j =>
      (m (t i) j).isRegular.left <| by
        simpa only [Polynomial.map_map, ψo, h, prod_cons, Polynomial.map_mul, apply_ite (Polynomial.map ψ), Polynomial.map_sub, map_X, map_C, ψρ,
          Polynomial.map_one] using congr(Polynomial.map ψ $(hq j)).symm
    have := (monic (b i)).free_adjoinRoot
    refine ⟨E, _, α.comp o, β, update s i (α ρ), .comp (RingHom.flat_algebraMap_iff.2 inferInstance) flat, by rw [← RingHom.comp_assoc, e, ψo],
      fun l hl => ?_, fun j => ?_⟩
    · obtain rfl | hl := mem_cons.1 hl
      · rw [update_self, ← ψρ, ← e]; rfl
      · rw [update_of_ne (ne_of_mem_of_not_mem hl n), hs l hl]
    · rw [← Polynomial.map_map, hq, Polynomial.map_mul, eq, prod_cons]
      exact congr($(by simp [apply_ite (Polynomial.map α)]) * $(prod_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_of_not_mem hl n)]))

theorem lift_elements [IsLocalRing D] (φ : A →+* D) :
    ∃ (E : Type) (_ : CommRing E) (α : A →+* E) (β : E →+* D), α.Flat ∧ β.comp α = φ ∧ Surjective β ∧ IsLocalHom β := by
  let ψ := MvPolynomial.eval₂Hom φ (id : D → D)
  let p := (IsLocalRing.maximalIdeal D).comap ψ
  let β : Localization.AtPrime p →+* D := IsLocalization.lift (M := p.primeCompl) (g := ψ) fun y => not_not.1 y.2
  have e (a) : β (algebraMap _ _ a) = ψ a := IsLocalization.lift_eq ..
  refine ⟨_, _, algebraMap A _, β, RingHom.flat_algebraMap_iff.2 inferInstance, RingHom.ext fun a => (e (.C a)).trans (by simp [ψ]),
    fun d => ⟨_, (e (.X d)).trans (by simp [ψ])⟩, ⟨fun x u => ?_⟩⟩
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj p.primeCompl x
  refine isUnit_of_mul_isUnit_left (h ▸ IsLocalization.map_units _ (⟨a, not_not.2 ?_⟩ : p.primeCompl))
  change IsUnit (ψ a)
  rw [← e, ← h, map_mul, e]
  exact u.mul (not_not.1 s.2)

theorem lift_factors [Fintype ι] [IsLocalRing D] (hb : Surjective b) (φ : A →+* D) (x : ι → Fin 2 → D) (c : A) (unit : ∀ i, IsUnit (x i 0 + x i 1 * φ c))
    (f : κ → A[X]) (deg : ∀ j, (f j).natDegree ≤ #{i | b i = j}) (h : ∀ j, (f j).map φ = ∏ i with b i = j, lin (x i)) :
    ∃ (E : Type) (_ : CommRing E) (α : A →+* E) (β : E →+* D) (y : ι → Fin 2 → E), α.Flat ∧ β.comp α = φ ∧ (∀ i σ, β (y i σ) = x i σ) ∧
      ∀ j, (f j).map α = ∏ i with b i = j, lin (y i) := by
  let := Classical.decEq ι
  obtain ⟨E, _, α, β, flat, rfl, surj, loc⟩ := lift_elements φ
  choose t ht using fun i => (unit i).dvd (a := -x i 1)
  let g (j) := (taylor (α c) ((f j).map α)).reflect #{i | b i = j}
  have hg (j) : (g j).map β = _ := Eq.trans (by rw [← reflect_map, map_taylor, Polynomial.map_map, h]; rfl)
    (reflect_twistedLinearizations {i | b i = j} x _ t fun i => (ht i).symm)
  have lead (j) : β ((g j).coeff #{i | b i = j}) = ∏ i with b i = j, (x i 0 + x i 1 * β.comp α c) := by
    rw [← coeff_map, hg, coeff_C_mul, ← natDegree_finsetProd_X_sub_C_eq_card _ t, (monic_prod_X_sub_C ..).coeff_natDegree, mul_one]
  obtain ⟨u, hu, prod⟩ : ∃ u : ι → E, (∀ i, β (u i) = x i 0 + x i 1 * β.comp α c) ∧ ∀ j, ∏ i with b i = j, u i = (g j).coeff #{i | b i = j} := by
    choose u hu using fun i => surj (x i 0 + x i 1 * β.comp α c)
    have e (j) : β (∏ i with b i = j, u i) = β ((g j).coeff #{i | b i = j}) := by simp only [map_prod, hu, lead]
    have un (j) : IsUnit (β (∏ i with b i = j, u i)) := by rw [e, lead]; exact IsUnit.prod_iff.2 fun i _ => unit i
    choose v hv using fun j => (loc.1 _ (un j)).dvd (a := (g j).coeff #{i | b i = j})
    have one (j) : β (v j) = 1 := (un j).mul_left_cancel (by rw [← map_mul, ← hv, e, mul_one])
    choose r hr using hb
    refine ⟨fun i => u i * if i = r (b i) then v (b i) else 1, fun i => by rw [map_mul, hu, apply_ite β, one, map_one, ite_self, mul_one], fun j => ?_⟩
    rw [prod_mul_distrib, hv, prod_congr rfl (f := fun i => ite _ _ _) (g := fun i => if i = r j then v j else 1) (by simp +contextual [hr])]
    simp [hr]
  choose w hw using fun j => (loc.1 _ (lead j ▸ IsUnit.prod_iff.2 fun i _ => unit i)).exists_left_inv
  obtain ⟨F, _, α', β', s, flat', rfl, hs, eq⟩ := lift_roots b t univ β (fun j => C (w j) * g j)
    (fun j => monic_of_natDegree_le_of_coeff_eq_one #{i | b i = j} ((natDegree_C_mul_le ..).trans <| natDegree_reflect_le.trans <|
      max_le le_rfl (by rw [natDegree_taylor]; exact natDegree_map_le.trans (deg j))) (by rw [coeff_C_mul, hw]))
    fun j => by rw [Polynomial.map_mul, hg, ← lead, map_C, ← mul_assoc, ← C_mul, ← map_mul, hw]; simp
  refine ⟨F, _, α'.comp α, β', fun i => ![α' (u i) * (1 + s i * α' (α c)), -(α' (u i) * s i)], flat.comp flat', rfl, fun i => ?_, fun j => ?_⟩
  · have hu := hu i
    have ht := ht i
    simp only [RingHom.comp_apply] at hu ht
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_add, map_one, map_neg, hu, hs i (mem_univ i)]
    exact ⟨by linear_combination -β' (α' (α c)) * ht, by linear_combination ht⟩
  · refine taylor_injective (α' (α c)) (Involutive.injective (f := reflect #{i | b i = j}) (fun _ => reflect_reflect) ?_)
    rw [reflect_twistedLinearizations _ _ _ s fun i => by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring, ← eq,
      prod_congr rfl (g := fun i => α' (u i)) fun i _ => by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring,
      ← map_prod, prod, Polynomial.map_mul, map_C, ← mul_assoc, ← C_mul, ← map_mul, mul_comm _ (w j), hw, ← reflect_map, map_taylor,
      Polynomial.map_map]
    simp

theorem flat_of_factor {Q E : Type} [CommRing Q] [CommRing E] (π : A →+* Q) (p : Ideal Q) [p.IsPrime] (ψ : Q →+* E)
    (β : E →+* Localization.AtPrime p) (flat : (ψ.comp π).Flat) (e : ∀ a, β (ψ a) = algebraMap Q _ a) :
    ((algebraMap Q (Localization.AtPrime p)).comp π).Flat := by
  algebraize [π, ψ.comp π]
  let L := Localization (p.primeCompl.map ψ)
  let i : Localization.AtPrime p →ₐ[A] L := IsLocalization.liftAlgHom (M := p.primeCompl)
    (f := (IsScalarTower.toAlgHom A E L).comp ⟨ψ, fun _ => rfl⟩) fun y => IsLocalization.map_units L (⟨_, y, y.2, rfl⟩ : p.primeCompl.map ψ)
  let r : L →ₐ[A] Localization.AtPrime p := IsLocalization.liftAlgHom (M := p.primeCompl.map ψ) (f := ⟨β, fun _ => e _⟩) <| by
    rintro ⟨_, y, h, rfl⟩
    exact (congrArg IsUnit (e y)).mpr (IsLocalization.map_units _ ⟨y, h⟩)
  have : r.comp i = .id _ _ := AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext p.primeCompl (RingHom.ext fun a =>
    (congrArg r (IsLocalization.lift_eq _ a)).trans ((IsLocalization.lift_eq _ (ψ a)).trans (e a))))
  exact RingHom.flat_algebraMap_iff.2 (.of_retract i.toLinearMap r.toLinearMap congr(($this).toLinearMap))

end

end RamanujanBound.Average.Stage
