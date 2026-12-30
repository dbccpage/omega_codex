import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
section
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace GroupAlgebraOrbitSums
variable {S G : Type} [CommRing S] [Group G]

theorem single_sub_single_mem_ideal (K : Subgroup G) {g g' : G} (h : g'⁻¹ * g ∈ K) :
    MonoidAlgebra.single g (1 : S) - MonoidAlgebra.single g' 1 ∈ (Level.triv S K).ideal := by
  have e : MonoidAlgebra.single g (1 : S) - MonoidAlgebra.single g' 1 =
      MonoidAlgebra.single g' 1 * (MonoidAlgebra.single (g'⁻¹ * g) (1 : S) - MonoidAlgebra.single 1 1) := by
    rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
    simp
  rw [e]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨_, h⟩, ?_⟩)
  simp [Level.triv]
  rfl

theorem mapSum {H : Type} [Group H] (f : G →* H) {ι : Type} (s : Finset ι) (e : ι → G) :
    MonoidAlgebra.mapDomain f (∑ c ∈ s, MonoidAlgebra.single (e c) (1 : S)) =
      ∑ c ∈ s, MonoidAlgebra.single (f (e c)) (1 : S) := by
  have : MonoidAlgebra.mapDomain f (∑ c ∈ s, MonoidAlgebra.single (e c) (1 : S)) =
    MonoidAlgebra.mapDomainAlgHom S S f (∑ c ∈ s, MonoidAlgebra.single (e c) (1 : S)) := rfl
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun c _ => MonoidAlgebra.mapDomain_single

theorem dbl_fin (I : Subgroup G) (t : G) (h : (MulAction.orbit I (t : G ⧸ I)).Finite) :
    ArithmeticGroupCohomology.dbl S (MonoidHom.id G) I t = ∑ c ∈ h.toFinset, MonoidAlgebra.single c.out (1 : S) := by
  unfold ArithmeticGroupCohomology.dbl
  exact finsum_mem_eq_finite_toFinset_sum _ _

theorem sum_mem_ideal (K : Subgroup G) {ι : Type} (s : Finset ι) (f : ι → MonoidAlgebra S G)
    (h : ∀ c ∈ s, f c ∈ (Level.triv S K).ideal) : ∑ c ∈ s, f c ∈ (Level.triv S K).ideal :=
  Ideal.sum_mem _ h

theorem mk_out_mul (K : Subgroup G) (c : G ⧸ K) : ∀ g : G, (g : G ⧸ K) = c → g⁻¹ * c.out ∈ K := by
  intro g hg
  rw [← QuotientGroup.eq, QuotientGroup.out_eq', hg]

section res
variable (I P : Subgroup G) (t : G) (ht : t ∈ P)

def phi (d : P ⧸ I.comap P.subtype) : G ⧸ I := (((d.out : P) : G) : G ⧸ I)

theorem phi_mk (x : P) : phi I P (x : P ⧸ I.comap P.subtype) = ((x : G) : G ⧸ I) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (I.comap P.subtype) x
  unfold phi
  rw [hk]
  rw [QuotientGroup.eq]
  simpa [Subgroup.mem_subgroupOf] using k.2

theorem phi_inj : Function.Injective (phi I P) := by
  intro d₁ d₂ h
  unfold phi at h
  rw [QuotientGroup.eq] at h
  rw [← QuotientGroup.out_eq' d₁, ← QuotientGroup.out_eq' d₂]
  show ((d₁.out : P) : P ⧸ I.comap P.subtype) = (d₂.out : P)
  rw [QuotientGroup.eq]
  simpa [Subgroup.mem_subgroupOf] using h

theorem orbit_eq (hfact : ∀ x ∈ I, ∃ y ∈ I, y ∈ P ∧ ∃ z ∈ I, t⁻¹ * z * t ∈ I ∧ x = y * z) :
    MulAction.orbit I (t : G ⧸ I) =
      phi I P '' MulAction.orbit (I.comap P.subtype) ((⟨t, ht⟩ : P) : P ⧸ I.comap P.subtype) := by
  ext c
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, hyI, hyP, z, hzI, hz, e⟩ := hfact x.1 x.2
    refine ⟨((⟨y, hyP⟩ * ⟨t, ht⟩ : P) : P ⧸ I.comap P.subtype), ⟨⟨⟨y, hyP⟩, hyI⟩, rfl⟩, ?_⟩
    rw [phi_mk]
    show ((y * t : G) : G ⧸ I) = ((x.1 * t : G) : G ⧸ I)
    rw [QuotientGroup.eq, e]
    have : (y * t)⁻¹ * (y * z * t) = t⁻¹ * z * t := by group
    rw [this]; exact hz
  · rintro ⟨d, ⟨u, rfl⟩, rfl⟩
    show phi I P (((u : P) * ⟨t, ht⟩ : P) : P ⧸ I.comap P.subtype) ∈ _
    rw [phi_mk]
    exact ⟨⟨((u : P) : G), u.2⟩, rfl⟩

theorem dblRes (hfin : (MulAction.orbit (I.comap P.subtype) ((⟨t, ht⟩ : P) : P ⧸ I.comap P.subtype)).Finite)
    (hfact : ∀ x ∈ I, ∃ y ∈ I, y ∈ P ∧ ∃ z ∈ I, t⁻¹ * z * t ∈ I ∧ x = y * z) :
    ArithmeticGroupCohomology.dbl S (MonoidHom.id G) I t - MonoidAlgebra.mapDomain P.subtype
      (ArithmeticGroupCohomology.dbl S (MonoidHom.id P) (I.comap P.subtype) ⟨t, ht⟩) ∈ (Level.triv S I).ideal := by
  have e1 : ArithmeticGroupCohomology.dbl S (MonoidHom.id G) I t = ∑ d ∈ hfin.toFinset, MonoidAlgebra.single (phi I P d).out (1 : S) := by
    unfold ArithmeticGroupCohomology.dbl
    rw [orbit_eq I P t ht hfact, finsum_mem_image ((phi_inj I P).injOn)]
    exact finsum_mem_eq_finite_toFinset_sum _ _
  rw [e1, dbl_fin _ _ hfin, mapSum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun d _ => single_sub_single_mem_ideal I ?_
  exact mk_out_mul I (phi I P d) _ rfl
end res

section fib
variable {P M : Type} [Group P] [Group M] (IP : Subgroup P) (IM : Subgroup M) (p : P →* M)
def psi (d : P ⧸ IP) : M ⧸ IM := ((p d.out : M) : M ⧸ IM)

theorem psi_mk (hle : IP.map p = IM) (x : P) : psi IP IM p (x : P ⧸ IP) = ((p x : M) : M ⧸ IM) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul IP x
  unfold psi
  rw [hk, map_mul, QuotientGroup.eq]
  have : p k ∈ IM := by rw [← hle]; exact Subgroup.mem_map_of_mem p k.2
  simpa using this

theorem orbit_img (hle : IP.map p = IM) (t : P) :
    psi IP IM p '' MulAction.orbit IP (t : P ⧸ IP) = MulAction.orbit IM ((p t : M) : M ⧸ IM) := by
  ext e
  constructor
  · rintro ⟨d, ⟨u, rfl⟩, rfl⟩
    show psi IP IM p (((u : P) * t : P) : P ⧸ IP) ∈ _
    rw [psi_mk IP IM p hle, map_mul]
    exact ⟨⟨p u, by rw [← hle]; exact Subgroup.mem_map_of_mem p u.2⟩, rfl⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨u, hu, hum⟩ := Subgroup.mem_map.mp (by rw [hle]; exact m.2 : (m : M) ∈ IP.map p)
    refine ⟨((u * t : P) : P ⧸ IP), ⟨⟨u, hu⟩, rfl⟩, ?_⟩
    rw [psi_mk IP IM p hle, map_mul, hum]
    rfl

theorem fibDbl (hle : IP.map p = IM) (t : P) (c : ℕ) (hfin : (MulAction.orbit IP (t : P ⧸ IP)).Finite)
    (hc : ∀ y ∈ IP, Nat.card {d : P ⧸ IP // d ∈ MulAction.orbit IP (t : P ⧸ IP) ∧
      ((p d.out : M) : M ⧸ IM) = ((p (y * t) : M) : M ⧸ IM)} = c) :
    MonoidAlgebra.mapDomain p (ArithmeticGroupCohomology.dbl S (MonoidHom.id P) IP t) - (c : S) • ArithmeticGroupCohomology.dbl S (MonoidHom.id M) IM (p t) ∈
      (Level.triv S IM).ideal := by
  classical
  have hfM : (MulAction.orbit IM ((p t : M) : M ⧸ IM)).Finite := orbit_img IP IM p hle t ▸ hfin.image _
  have hT : hfM.toFinset = hfin.toFinset.image (psi IP IM p) := by
    ext e
    simp only [Set.Finite.mem_toFinset, Finset.mem_image]
    rw [← orbit_img IP IM p hle t]
    rfl
  rw [dbl_fin _ _ hfin, dbl_fin _ _ hfM, mapSum]
  have h1 : ∑ d ∈ hfin.toFinset, MonoidAlgebra.single (p d.out) (1 : S) -
      ∑ d ∈ hfin.toFinset, MonoidAlgebra.single (psi IP IM p d).out 1 ∈ (Level.triv S IM).ideal := by
    rw [← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun d _ => single_sub_single_mem_ideal IM ?_
    have := inv_mem (mk_out_mul IM (psi IP IM p d) (p d.out) rfl)
    simpa using this
  have h2 : ∑ d ∈ hfin.toFinset, MonoidAlgebra.single (psi IP IM p d).out (1 : S) =
      (c : S) • ∑ e ∈ hfM.toFinset, MonoidAlgebra.single e.out (1 : S) := by
    rw [Finset.sum_comp (fun e => MonoidAlgebra.single e.out (1 : S)) (psi IP IM p), ← hT, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Nat.cast_smul_eq_nsmul S]
    congr 2
    obtain ⟨m, rfl⟩ := hfM.mem_toFinset.mp he
    obtain ⟨y, hy, hym⟩ := Subgroup.mem_map.mp (by rw [hle]; exact m.2 : (m : M) ∈ IP.map p)
    rw [← hc y hy, ← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    have hs : ((hfin.toFinset.filter fun d => psi IP IM p d = m • ((p t : M) : M ⧸ IM) : Finset _) : Set (P ⧸ IP)) =
        {d | d ∈ MulAction.orbit IP (t : P ⧸ IP) ∧ ((p d.out : M) : M ⧸ IM) = ((p (y * t) : M) : M ⧸ IM)} := by
      ext d
      simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      rw [map_mul, hym]
      rfl
    rw [hs]
    rfl
  rw [← h2]
  exact h1
end fib

section prod
variable {G₁ G₂ : Type} [Group G₁] [Group G₂] (I₁ : Subgroup G₁) (I₂ : Subgroup G₂)
def chi (c : (G₁ ⧸ I₁) × (G₂ ⧸ I₂)) : (G₁ × G₂) ⧸ I₁.prod I₂ := (((c.1.out, c.2.out) : G₁ × G₂) : (G₁ × G₂) ⧸ I₁.prod I₂)

theorem chi_mk (g₁ : G₁) (g₂ : G₂) :
    chi I₁ I₂ ((g₁ : G₁ ⧸ I₁), (g₂ : G₂ ⧸ I₂)) = (((g₁, g₂) : G₁ × G₂) : (G₁ × G₂) ⧸ I₁.prod I₂) := by
  obtain ⟨k₁, h₁⟩ := QuotientGroup.mk_out_eq_mul I₁ g₁
  obtain ⟨k₂, h₂⟩ := QuotientGroup.mk_out_eq_mul I₂ g₂
  unfold chi
  simp only
  rw [h₁, h₂, QuotientGroup.eq, Subgroup.mem_prod]
  simp [inv_mem_iff, k₁.2, k₂.2]

theorem chi_inj : Function.Injective (chi I₁ I₂) := by
  rintro ⟨c₁, c₂⟩ ⟨d₁, d₂⟩ h
  unfold chi at h
  rw [QuotientGroup.eq, Subgroup.mem_prod] at h
  simp only [Prod.fst_inv, Prod.snd_inv, Prod.fst_mul, Prod.snd_mul] at h
  have e₁ : c₁ = d₁ := by
    rw [← QuotientGroup.out_eq' c₁, ← QuotientGroup.out_eq' d₁]
    exact QuotientGroup.eq.2 h.1
  have e₂ : c₂ = d₂ := by
    rw [← QuotientGroup.out_eq' c₂, ← QuotientGroup.out_eq' d₂]
    exact QuotientGroup.eq.2 h.2
  rw [e₁, e₂]

theorem orbit_prod (t₁ : G₁) (t₂ : G₂) :
    MulAction.orbit (I₁.prod I₂) (((t₁, t₂) : G₁ × G₂) : (G₁ × G₂) ⧸ I₁.prod I₂) =
      chi I₁ I₂ '' (MulAction.orbit I₁ (t₁ : G₁ ⧸ I₁) ×ˢ MulAction.orbit I₂ (t₂ : G₂ ⧸ I₂)) := by
  ext e
  constructor
  · rintro ⟨u, rfl⟩
    have hu := Subgroup.mem_prod.1 u.2
    refine ⟨(((u : G₁ × G₂).1 * t₁ : G₁), ((u : G₁ × G₂).2 * t₂ : G₂)),
      ⟨⟨⟨_, hu.1⟩, rfl⟩, ⟨⟨_, hu.2⟩, rfl⟩⟩, ?_⟩
    rw [chi_mk]
    rfl
  · rintro ⟨⟨c₁, c₂⟩, ⟨⟨u₁, rfl⟩, ⟨u₂, rfl⟩⟩, rfl⟩
    show chi I₁ I₂ (((u₁ : G₁) * t₁ : G₁), ((u₂ : G₂) * t₂ : G₂)) ∈ _
    rw [chi_mk]
    exact ⟨⟨((u₁ : G₁), (u₂ : G₂)), Subgroup.mem_prod.2 ⟨u₁.2, u₂.2⟩⟩, rfl⟩
end prod

end GroupAlgebraOrbitSums
end AutomorphicCohomology
end
end
section
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DoubleCosetProduct
open GroupAlgebraOrbitSums
variable {S : Type} [CommRing S]

theorem dbl_inf {H : Type} [Group H] (K : Subgroup H) (t : H) [Nontrivial S]
    (h : ¬ (MulAction.orbit K (t : H ⧸ K)).Finite) : ArithmeticGroupCohomology.dbl S (MonoidHom.id H) K t = 0 := by
  unfold ArithmeticGroupCohomology.dbl
  apply finsum_mem_eq_zero_of_infinite
  have : Function.support (fun c : H ⧸ K => MonoidAlgebra.single (MonoidHom.id H c.out) (1 : S)) = Set.univ := by
    ext c
    simp [Function.mem_support]
  rw [this, Set.inter_univ]
  exact h

variable {G₁ G₂ : Type} [Group G₁] [Group G₂] (I₁ : Subgroup G₁) (I₂ : Subgroup G₂)

theorem dblProd (t₁ : G₁) (t₂ : G₂) :
    ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (I₁.prod I₂) (t₁, t₂) - MonoidAlgebra.mapDomain (MonoidHom.inl G₁ G₂)
      (ArithmeticGroupCohomology.dbl S (MonoidHom.id G₁) I₁ t₁) * MonoidAlgebra.mapDomain (MonoidHom.inr G₁ G₂)
      (ArithmeticGroupCohomology.dbl S (MonoidHom.id G₂) I₂ t₂) ∈ (Level.triv S (I₁.prod I₂)).ideal := by
  classical
  rcases subsingleton_or_nontrivial S with hS | hS
  · rw [Subsingleton.elim (_ - _) 0]; exact zero_mem _
  by_cases hf : (MulAction.orbit I₁ (t₁ : G₁ ⧸ I₁)).Finite ∧ (MulAction.orbit I₂ (t₂ : G₂ ⧸ I₂)).Finite
  · obtain ⟨h₁, h₂⟩ := hf
    have hO := h₁.prod h₂
    have e1 : ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (I₁.prod I₂) (t₁, t₂) =
        ∑ x ∈ h₁.toFinset ×ˢ h₂.toFinset, MonoidAlgebra.single (chi I₁ I₂ x).out (1 : S) := by
      unfold ArithmeticGroupCohomology.dbl
      rw [orbit_prod, finsum_mem_image ((chi_inj I₁ I₂).injOn), finsum_mem_eq_finite_toFinset_sum _ hO]
      congr 1
      ext x
      simp
    have e2 : (∑ c ∈ h₁.toFinset, MonoidAlgebra.single (MonoidHom.inl G₁ G₂ c.out) (1 : S)) *
        (∑ c ∈ h₂.toFinset, MonoidAlgebra.single (MonoidHom.inr G₁ G₂ c.out) (1 : S)) =
        ∑ x ∈ h₁.toFinset ×ˢ h₂.toFinset, MonoidAlgebra.single ((x.1.out, x.2.out) : G₁ × G₂) (1 : S) := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
      rw [MonoidAlgebra.single_mul_single, mul_one]
      congr 1
      ext <;> simp
    rw [e1, dbl_fin _ _ h₁, dbl_fin _ _ h₂, mapSum, mapSum, e2, ← Finset.sum_sub_distrib]
    exact Ideal.sum_mem _ fun x _ => single_sub_single_mem_ideal _ (mk_out_mul _ (chi I₁ I₂ x) _ rfl)
  · have hP : ¬ (MulAction.orbit (I₁.prod I₂) (((t₁, t₂) : G₁ × G₂) : (G₁ × G₂) ⧸ I₁.prod I₂)).Finite := by
      rw [orbit_prod]
      intro h
      have h' := Set.Finite.of_finite_image h ((chi_inj I₁ I₂).injOn)
      rw [Set.finite_prod] at h'
      refine hf ⟨h'.1.resolve_right ?_, h'.2.resolve_right ?_⟩
      · exact Set.Nonempty.ne_empty ⟨_, MulAction.mem_orbit_self _⟩
      · exact Set.Nonempty.ne_empty ⟨_, MulAction.mem_orbit_self _⟩
    rw [dbl_inf _ _ hP]
    rcases not_and_or.1 hf with h | h
    · rw [dbl_inf _ _ h]; simp
    · rw [dbl_inf (S := S) _ _ h]; simp

end DoubleCosetProduct
end AutomorphicCohomology
end
end
