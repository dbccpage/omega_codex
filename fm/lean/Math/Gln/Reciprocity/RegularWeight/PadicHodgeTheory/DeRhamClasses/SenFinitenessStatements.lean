import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Defs
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
open PadicHodge
noncomputable section

section
variable {R Q S A : Type} [CommRing R] [Group Q] [AddCommGroup S] [Module R S] [AddCommGroup A] [Module R A]
def EquivariantLinearMap (ρ : Representation R Q S) (τ : Representation R Q A) : Type :=
  {f : S →ₗ[R] A // ∀ g x, f (ρ g x) = τ g (f x)}
def NBr [Fintype Q] (ρ : Representation R Q S) : Prop :=
  (∀ x, (∀ g, ρ g x = x) → ∃ y, x = ∑ g, ρ g y) ∧
  ∀ x, ∑ g, ρ g x = 0 → x ∈ AddSubgroup.closure {z | ∃ g y, z = ρ g y - y}
end

variable (p : ℕ) [Fact p.Prime]

def CountingLemmaPadicGroupRing : Prop := ∀ (Q S A : Type) [Group Q] [Fintype Q] [AddCommGroup S] [Module ℤ_[p] S]
  [Module.Finite ℤ_[p] S] [AddCommGroup A] [Module ℤ_[p] A] [Finite A]
  (ρ : Representation ℤ_[p] Q S) (τ : Representation ℤ_[p] Q A) (N : ℕ), IsPGroup p Q → NBr ρ →
  Module.finrank ℤ_[p] S = N * Fintype.card Q →
  Nat.card (EquivariantLinearMap ρ τ) ≤ Nat.card A ^ N * Nat.card (EquivariantLinearMap τ ρ)

def CountingLemmaIntegralGroupRing : Prop := ∀ (Q S A : Type) [Group Q] [Fintype Q] [AddCommGroup S] [AddCommGroup A] [Finite A]
  (ρ : Representation ℤ Q S) (τ : Representation ℤ Q A) (N d m : ℕ) (U : AddSubgroup S), IsPGroup p Q → NBr ρ →
  Nonempty (U ≃+ (Fin d → ℤ_[p])) → Module.Finite ℤ (S ⧸ U) →
  d + Module.finrank ℤ (S ⧸ U) = N * Fintype.card Q → (∀ a : A, p ^ m • a = 0) →
  Finite (EquivariantLinearMap ρ τ) ∧ Finite (EquivariantLinearMap τ ρ) ∧ Nat.card (EquivariantLinearMap ρ τ) ≤ Nat.card A ^ N * Nat.card (EquivariantLinearMap τ ρ)

variable {p} in
def fixedFieldUnits (N : Subgroup (Γ p)) : Subgroup (Qp p)ˣ where
  carrier := {x | ∀ g ∈ N, g (x : Qp p) = x}
  one_mem' g _ := by simp
  mul_mem' ha hb g hg := by simp [ha g hg, hb g hg]
  inv_mem' ha g hg := by simp [ha g hg]

def Unt : Prop := ∀ N : Subgroup (Γ p), IsOpen (N : Set (Γ p)) → ∃ U : AddSubgroup (Additive (fixedFieldUnits N)),
  Nonempty (U ≃+ (Fin N.index → ℤ_[p])) ∧ Module.Finite ℤ (Additive (fixedFieldUnits N) ⧸ U) ∧
  Module.finrank ℤ (Additive (fixedFieldUnits N) ⧸ U) = 1

def TateModuleOfLocalWeilGroup : Prop := ∀ (H N : Subgroup (Γ p)) (Q : Type) [Group Q] [Fintype Q] (π : H →* Q),
  IsOpen (H : Set (Γ p)) → IsOpen (N : Set (Γ p)) → N ≤ H → Function.Surjective π →
  (∀ g : H, π g = 1 ↔ g.1 ∈ N) → IsPGroup p Q →
  ∃ (S : Type) (_ : AddCommGroup S) (ρ : Representation ℤ Q S) (i : Additive (fixedFieldUnits N) →+ S),
    NBr ρ ∧ Function.Injective i ∧
    (∀ (g : H) (x y : fixedFieldUnits N), ((y : (Qp p)ˣ) : Qp p) = g.1 ((x : (Qp p)ˣ) : Qp p) →
      i (Additive.ofMul y) = ρ (π g) (i (Additive.ofMul x))) ∧
    Nonempty ((S ⧸ i.range) ≃+ (Fin (Fintype.card Q - 1) → ℤ)) ∧
    ∀ (A : Type) [AddCommGroup A] [Finite A] (τ : Representation ℤ Q A),
      ∃ F : {z : H → A // (∀ g h, z (g * h) = z g + τ (π g) (z h)) ∧
        ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g : H, g.1 ∈ U → z g = 0} → EquivariantLinearMap ρ τ,
        Function.Injective F

variable {p}
def TendsToZeroAtOneOn {E : PadicCoeffField p} {ι : Type} (H : Subgroup (Γ p)) (f : Γ p → ι → E) : Prop :=
  ∀ ε > 0, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ H, g ∈ U → ∀ i, ‖(f g i : Qp p)‖ ≤ ε
def cyclotomicCharacterCoeffField (E : PadicCoeffField p) (g : Γ p) : E :=
  algebraMap ℚ_[p] E ((cyclotomicCharacter (Qp p) p g.toRingEquiv).val : ℤ_[p])

section
variable {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι]
structure IsContinuousRepOn (H : Subgroup (Γ p)) (ρ : Γ p → Matrix ι ι E) : Prop where
  op : IsOpen (H : Set (Γ p))
  one : ρ 1 = 1
  mul : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b
  ct : TendsToZeroAtOneOn H fun g (x : ι × ι) => (ρ g - 1) x.1 x.2
def IsCongruentOneModP (H : Subgroup (Γ p)) (ρ : Γ p → Matrix ι ι E) : Prop :=
  ∀ g ∈ H, ∀ i j, ‖((ρ g - 1) i j : Qp p)‖ ≤ ‖(p : Qp p)‖
def IsContinuousCocycleOn (H : Subgroup (Γ p)) (ρ : Γ p → Matrix ι ι E) (z : Γ p → ι → E) : Prop :=
  (∀ g ∉ H, z g = 0) ∧ (∀ a ∈ H, ∀ b ∈ H, z (a * b) = z a + ρ a *ᵥ z b) ∧ TendsToZeroAtOneOn H z
def dInv (H : Subgroup (Γ p)) (ρ : Γ p → Matrix ι ι E) : Submodule E (ι → E) where
  carrier := {f | ∀ g ∈ H, f ᵥ* ρ g = cyclotomicCharacterCoeffField E g • f}
  zero_mem' g _ := by simp
  add_mem' ha hb g hg := by rw [Matrix.add_vecMul, ha g hg, hb g hg, smul_add]
  smul_mem' c f ha g hg := by rw [Matrix.smul_vecMul, ha g hg, smul_comm]
end

variable (p)
def EulerCharacteristicInequality : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (ι : Type) [Fintype ι] [DecidableEq ι]
  (H : Subgroup (Γ p)) (ρ : Γ p → Matrix ι ι E), IsContinuousRepOn H ρ → IsCongruentOneModP H ρ →
  ∀ (κ : Type) [Fintype κ] (z : κ → Γ p → ι → E), (∀ k, IsContinuousCocycleOn H ρ (z k)) → LinearIndependent ℚ_[p] z →
  Fintype.card κ ≤ Module.finrank ℚ_[p] E * (Fintype.card ι * (H.index + 1) + Module.finrank E (dInv H ρ))

variable {p} in
def IsTotallyRamifiedOpenSubgroup (G' G : Subgroup (Γ p)) : Prop := IsOpen (G' : Set (Γ p)) ∧ G' ≤ G ∧
  ∀ g ∈ G, ∃ i ∈ G, Deg i 0 0 ∧ i⁻¹ * g ∈ G'
variable {p} in
def OpK {G : Subgroup (Γ p)} (ψ : G →* ℂˣ) : Prop :=
  ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U ≤ G ∧ ∀ g : G, g.1 ∈ U → ψ g = 1
variable {p} in
def IsDual (G' G : Subgroup (Γ p)) (X : Finset (G →* ℂˣ)) : Prop :=
  (∀ χ, χ ∈ X ↔ ∀ g : G, g.1 ∈ G' → χ g = 1) ∧ X.card = G'.relIndex G
variable {p} in
structure IsRam (e : Subgroup (Γ p) → ℕ) (a : ∀ G : Subgroup (Γ p), (G →* ℂˣ) → ℕ) : Prop where
  pos : ∀ G : Subgroup (Γ p), IsOpen (G : Set (Γ p)) → 0 < e G
  ine : ∀ G G' : Subgroup (Γ p), IsOpen (G : Set (Γ p)) → IsOpen (G' : Set (Γ p)) →
    (∀ g, Deg g 0 0 → (g ∈ G ↔ g ∈ G')) → e G = e G'
  tot : ∀ G' G, IsTotallyRamifiedOpenSubgroup G' G → e G' = G'.relIndex G * e G
  one : ∀ G : Subgroup (Γ p), IsOpen (G : Set (Γ p)) → a G 1 = 0
  wild : ∀ (G : Subgroup (Γ p)) (ψ : G →* ℂˣ) (k : ℕ), OpK ψ → ψ ^ p ^ k = 1 → (∃ g : G, Deg g.1 0 0 ∧ ψ g ≠ 1) → 2 ≤ a G ψ
  mul : ∀ (G : Subgroup (Γ p)) (ψ χ : G →* ℂˣ), OpK ψ → OpK χ → a G (ψ * χ) ≤ max (a G ψ) (a G χ)
  inv : ∀ (G : Subgroup (Γ p)) (ψ : G →* ℂˣ), OpK ψ → a G ψ⁻¹ = a G ψ
  pow : ∀ (G : Subgroup (Γ p)) (ψ : G →* ℂˣ) (v : ℕ), OpK ψ → 1 ≤ v → a G (ψ ^ p) = v + 1 →
    min (p * v) (v + e G) + 1 ≤ a G ψ
  res : ∀ (G' G : Subgroup (Γ p)) (h : IsTotallyRamifiedOpenSubgroup G' G) (X : Finset (G →* ℂˣ)) (ψ : G →* ℂˣ), IsDual G' G X → OpK ψ →
    a G' (ψ.comp (Subgroup.inclusion h.2.1)) + ∑ χ ∈ X, a G χ = ∑ χ ∈ X, a G (ψ * χ)
  tr : ∀ (G' G : Subgroup (Γ p)) (X : Finset (G →* ℂˣ)) (s : Finset (Γ p)) (z : Qp p) (j : ℕ), IsTotallyRamifiedOpenSubgroup G' G → IsDual G' G X →
    (∀ g ∈ s, g ∈ G) → (∀ g ∈ G, ∃! x, x ∈ s ∧ x⁻¹ * g ∈ G') → (∀ g ∈ G', g z = z) → ‖z‖ ≤ 1 →
    j * G'.relIndex G ≤ ∑ χ ∈ X, a G χ → ‖∑ g ∈ s, g z‖ ^ e G ≤ ‖(p : Qp p)‖ ^ j
def RamificationDataExist : Prop := ∃ e a, IsRam (p := p) e a

def SenFinitenessTheorem : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p))
  (ρ : Γ p → Matrix ι ι ℚ_[p]) (P : GL ι ℂ_[p]), IsOpen (H : Set (Γ p)) →
  (∀ g ∈ H, P.val.map (σC g) = P.val * (ρ g).map (algebraMap ℚ_[p] ℂ_[p])) →
  ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ ∀ g ∈ H', Deg g 0 0 → ρ g = 1

end
end PhiModuleTheory.X
end
section

open scoped Classical

namespace PhiModuleTheory.X.CharacterOrthogonality₂
section
variable {G A : Type} [Group G] [AddCommMonoid A] {I' I M : Subgroup G}

theorem out_eq (F : G → A) (inv : ∀ g ∈ I, ∀ h ∈ I ⊓ M, F (g * h) = F g) (g : I) :
    F (QuotientGroup.mk g : I ⧸ M.subgroupOf I).out = F g := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (M.subgroupOf I) g
  rw [e]; exact inv g g.2 h ⟨h.1.2, h.2⟩

theorem sum_sub (le : I' ≤ I) (hM : ∀ g ∈ I, g ∈ M → g ∈ I') (F : G → A)
    (inv : ∀ g ∈ I, ∀ h ∈ I ⊓ M, F (g * h) = F g) (van : ∀ g ∈ I, g ∉ I' → F g = 0) :
    ∑ᶠ q : I ⧸ M.subgroupOf I, F q.out = ∑ᶠ q : I' ⧸ M.subgroupOf I', F q.out := by
  let e := Subgroup.quotientSubgroupOfEmbeddingOfLE M le
  have h1 : ∀ q, F (e q).out = F q.out := fun q => by
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk, out_eq F inv,
        out_eq F fun a ha h hh => inv a (le ha) h ⟨le hh.1, hh.2⟩]
      rfl
  simp only [← h1]
  rw [← finsum_mem_range (f := fun q : I ⧸ M.subgroupOf I => F q.out) e.injective, ← finsum_mem_univ]
  refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun q => ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨trivial, h.2⟩⟩)
  have : (q.out : G) ∈ I' := by_contra fun hn => h.2 (van _ q.out.2 hn)
  exact ⟨QuotientGroup.mk ⟨_, this⟩, by
    rw [Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk]; exact q.out_eq'⟩

theorem card_sub (le : I' ≤ I) (hM : ∀ g ∈ I, g ∈ M → g ∈ I') :
    Nat.card (I ⧸ M.subgroupOf I) = Nat.card (I' ⧸ M.subgroupOf I') * I'.relIndex I := by
  have h := Subgroup.relIndex_inf_mul_relIndex M I' I
  rw [inf_eq_left.2 le, show M ⊓ I' = M ⊓ I from le_antisymm (inf_le_inf_left _ le)
    fun g hg => ⟨hg.1, hM g hg.2 hg.1⟩, Subgroup.inf_relIndex_right] at h
  exact h.symm

theorem rel_eq {H H' J : Subgroup G} (le : J ≤ H) (h : ∀ g ∈ H, ∃ i ∈ J, i⁻¹ * g ∈ H') :
    H'.relIndex J = H'.relIndex H := by
  refine Nat.card_congr (Equiv.ofBijective (Subgroup.quotientSubgroupOfEmbeddingOfLE H' le)
    ⟨(Subgroup.quotientSubgroupOfEmbeddingOfLE H' le).injective, fun q => ?_⟩)
  induction q using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨i, hi, e⟩ := h g g.2
    exact ⟨QuotientGroup.mk ⟨i, hi⟩, by
      rw [Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk]; exact QuotientGroup.eq.2 e⟩
end

theorem orth {H : Type} [Group H] (K : Subgroup H) (h0 : K.index ≠ 0) (X : Finset (H →* ℂˣ))
    (hX : ∀ χ, χ ∈ X ↔ ∀ g ∈ K, χ g = 1) (hc : X.card = K.index) (g : H) :
    ∑ χ ∈ X, (χ g : ℂ) = if g ∈ K then (K.index : ℂ) else 0 := by
  split_ifs with hg
  · rw [Finset.sum_congr rfl fun χ hχ => by rw [(hX χ).1 hχ g hg, Units.val_one]]
    simp [hc]
  obtain ⟨χ₀, h1, h2⟩ : ∃ χ ∈ X, χ g ≠ 1 := by
    by_contra hn
    push Not at hn
    let f : H →* (X → ℂˣ) := MonoidHom.pi fun χ : X => χ.1
    have le : K ≤ f.ker := fun a ha => funext fun χ => (hX _).1 χ.2 a ha
    have gk : g ∈ f.ker := funext fun χ => hn _ χ.2
    have dv := Subgroup.index_dvd_of_le le
    have n0 : f.ker.index ≠ 0 := fun e => h0 (Nat.eq_zero_of_zero_dvd (e ▸ dv))
    have ci : Nat.card f.range = f.ker.index := (Subgroup.index_ker f).symm
    have : Finite f.range := Nat.finite_of_card_ne_zero (ci ▸ n0)
    have c2 := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity f.range ℂ
    have : Finite (f.range →* ℂˣ) := Nat.finite_of_card_ne_zero (by rw [c2, ci]; exact n0)
    have l1 : Nat.card X ≤ Nat.card (f.range →* ℂˣ) := Nat.card_le_card_of_injective
      (fun χ : X => (Pi.evalMonoidHom (fun _ : X => ℂˣ) χ).comp f.range.subtype) fun a b e =>
        Subtype.ext (MonoidHom.ext fun x => DFunLike.congr_fun e ⟨f x, x, rfl⟩)
    rw [c2, ci, Nat.card_eq_fintype_card, Fintype.card_coe, hc] at l1
    have e1 := Subgroup.relIndex_mul_index le
    have : K.relIndex f.ker = 1 := by
      have a : K.relIndex f.ker ≠ 0 := fun e => h0 (by rw [← e1, e, zero_mul])
      have b := Nat.pos_of_ne_zero n0
      nlinarith [Nat.pos_of_ne_zero a]
    exact hg (Subgroup.relIndex_eq_one.1 this gk)
  have : ∑ χ ∈ X, ((χ₀ * χ) g : ℂ) = ∑ χ ∈ X, (χ g : ℂ) :=
    Finset.sum_bij' (fun χ _ => χ₀ * χ) (fun χ _ => χ₀⁻¹ * χ)
      (fun χ h => (hX _).2 fun a ha => by simp [(hX _).1 h a ha, (hX _).1 h1 a ha])
      (fun χ h => (hX _).2 fun a ha => by simp [(hX _).1 h a ha, (hX _).1 h1 a ha])
      (fun _ _ => MonoidHom.ext fun _ => inv_mul_cancel_left _ _)
      (fun _ _ => MonoidHom.ext fun _ => mul_inv_cancel_left _ _) fun _ _ => rfl
  simp only [MonoidHom.mul_apply, Units.val_mul, ← Finset.mul_sum] at this
  by_contra hn
  exact h2 (Units.ext ((mul_left_eq_self₀.1 this).resolve_right hn))

end PhiModuleTheory.X.CharacterOrthogonality₂
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace PhiModuleTheory.ArtinConductorTheory.InertiaRamificationLemmas

lemma sum_conj (I A : Subgroup G) (c : G) (h1 : ∀ g ∈ I, c⁻¹ * g * c ∈ I) (h2 : ∀ g ∈ I, c * g * c⁻¹ ∈ I)
    (h3 : ∀ g ∈ I ⊓ A, c⁻¹ * g * c ∈ A) (h4 : ∀ g ∈ I ⊓ A, c * g * c⁻¹ ∈ A)
    (F : G → ℂ) (hF : ∀ g ∈ I, ∀ h ∈ I ⊓ A, F (g * h) = F g) :
    ∑ᶠ q : I ⧸ A.subgroupOf I, F (c⁻¹ * (q.out : G) * c) = ∑ᶠ q : I ⧸ A.subgroupOf I, F (q.out : G) := by
  let e : I ⧸ A.subgroupOf I → I ⧸ A.subgroupOf I :=
    fun q => QuotientGroup.mk ⟨c⁻¹ * (q.out : G) * c, h1 _ q.out.2⟩
  refine finsum_eq_of_bijective e ⟨?_, ?_⟩ fun q => ?_
  · intro a b hab
    have h5 := QuotientGroup.eq.1 hab
    rw [Subgroup.mem_subgroupOf] at h5
    have h6 : (c⁻¹ * (a.out : G) * c)⁻¹ * (c⁻¹ * (b.out : G) * c) ∈ I :=
      I.mul_mem (I.inv_mem (h1 _ a.out.2)) (h1 _ b.out.2)
    have h7 := h4 _ ⟨h6, by simpa using h5⟩
    have h8 : c * ((c⁻¹ * (a.out : G) * c)⁻¹ * (c⁻¹ * (b.out : G) * c)) * c⁻¹ = (a.out : G)⁻¹ * b.out := by group
    rw [h8] at h7
    rw [← a.out_eq', ← b.out_eq']
    refine QuotientGroup.eq.2 ?_
    rw [Subgroup.mem_subgroupOf]
    simpa using h7
  · intro q
    refine ⟨QuotientGroup.mk ⟨c * (q.out : G) * c⁻¹, h2 _ q.out.2⟩, ?_⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf I) (⟨c * (q.out : G) * c⁻¹, h2 _ q.out.2⟩ : I)
    have hA : ((h : I) : G) ∈ A := Subgroup.mem_subgroupOf.1 h.2
    have hI : ((h : I) : G) ∈ I := (h : I).2
    have h5 := h3 _ ⟨I.inv_mem hI, A.inv_mem hA⟩
    simp only [e]
    rw [hh]
    refine Eq.trans (QuotientGroup.eq.2 ?_) (QuotientGroup.out_eq' q)
    rw [Subgroup.mem_subgroupOf]
    convert h5 using 1
    push_cast
    group
  · obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf I) (⟨c⁻¹ * (q.out : G) * c, h1 _ q.out.2⟩ : I)
    simp only [e]
    rw [hh]
    exact (hF _ (h1 _ q.out.2) _ ⟨(h : I).2, Subgroup.mem_subgroupOf.1 h.2⟩).symm

lemma sum_sub (I J A : Subgroup G) (hJ : J ≤ I) (F : G → ℂ)
    (hF : ∀ g ∈ I, ∀ h ∈ I ⊓ A, F (g * h) = F g) (hz : ∀ g ∈ I, g ∉ J → F g = 0) :
    ∑ᶠ q : I ⧸ A.subgroupOf I, F (q.out : G) = ∑ᶠ q : J ⧸ A.subgroupOf J, F (q.out : G) := by
  let e : J ⧸ A.subgroupOf J → I ⧸ A.subgroupOf I := fun q => QuotientGroup.mk ⟨q.out, hJ q.out.2⟩
  have inj : Function.Injective e := by
    intro a b hab
    have h5 := QuotientGroup.eq.1 hab
    rw [Subgroup.mem_subgroupOf] at h5
    rw [← a.out_eq', ← b.out_eq']
    refine QuotientGroup.eq.2 ?_
    rw [Subgroup.mem_subgroupOf]
    simpa using h5
  have val : ∀ q, F ((e q).out : G) = F (q.out : G) := fun q => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf I) (⟨q.out, hJ q.out.2⟩ : I)
    simp only [e]
    rw [hh]
    exact hF _ (hJ q.out.2) _ ⟨(h : I).2, Subgroup.mem_subgroupOf.1 h.2⟩
  have h1 := finsum_mem_range (f := fun q : I ⧸ A.subgroupOf I => F (q.out : G)) inj
  simp only [val] at h1
  rw [← h1, ← finsum_mem_univ]
  refine finsum_mem_inter_support_eq _ _ _ ?_
  ext q
  simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Function.mem_support, Set.mem_range]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have hq : (q.out : G) ∈ J := by
    by_contra h'
    exact h (hz _ q.out.2 h')
  refine ⟨QuotientGroup.mk ⟨q.out, hq⟩, ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf J) (⟨q.out, hq⟩ : J)
  simp only [e]
  rw [hh]
  refine Eq.trans (QuotientGroup.eq.2 ?_) (QuotientGroup.out_eq' q)
  rw [Subgroup.mem_subgroupOf]
  simpa using A.inv_mem (Subgroup.mem_subgroupOf.1 h.2)

structure WeilInductionSetting (I J A W V : Subgroup G) (θ : G → ℂ) : Prop where
  SubgroupLeInertia : J ≤ I
  InertiaInfLe : I ⊓ A ≤ J
  IW : I ≤ W
  c1 : ∀ c ∈ W, ∀ g ∈ I, c * g * c⁻¹ ∈ I
  c2 : ∀ c ∈ W, ∀ g ∈ I ⊓ A, c * g * c⁻¹ ∈ A
  MemOfMemInertia : ∀ g ∈ I, g ∈ V → g ∈ J
  off : ∀ g, g ∉ V → θ g = 0
  fac : ∀ g ∈ J, ∀ h ∈ J ⊓ A, θ (g * h) = θ g

variable {I J A W V : Subgroup G} {θ : G → ℂ}

lemma WeilInductionSetting.inv (S : WeilInductionSetting I J A W V θ) (g : G) (hg : g ∈ I) (h : G) (hh : h ∈ I ⊓ A) : θ (g * h) = θ g := by
  have hJ := S.InertiaInfLe hh
  by_cases hgJ : g ∈ J
  · exact S.fac g hgJ h ⟨hJ, hh.2⟩
  · have h1 : g ∉ V := fun h' => hgJ (S.MemOfMemInertia g hg h')
    have h2 : g * h ∉ V := fun h' => hgJ (by
      have := S.MemOfMemInertia _ (I.mul_mem hg hh.1) h'
      simpa using J.mul_mem this (J.inv_mem hJ))
    rw [S.off _ h1, S.off _ h2]

lemma WeilInductionSetting.c1' (S : WeilInductionSetting I J A W V θ) {c : G} (hc : c ∈ W) {g : G} (hg : g ∈ I) : c⁻¹ * g * c ∈ I := by
  simpa using S.c1 _ (W.inv_mem hc) g hg

lemma WeilInductionSetting.c2' (S : WeilInductionSetting I J A W V θ) {c : G} (hc : c ∈ W) {g : G} (hg : g ∈ I ⊓ A) : c⁻¹ * g * c ∈ A := by
  simpa using S.c2 _ (W.inv_mem hc) g hg

lemma ind_apply (g : G) (hg : g ∈ W) : induceCharacter W V θ g =
    ∑ᶠ x : W ⧸ V.subgroupOf W, θ ((x.out : G)⁻¹ * g * (x.out : G)) := by
  simp [induceCharacter, subgroupExtendByZero₃, hg]

lemma WeilInductionSetting.facInd (S : WeilInductionSetting I J A W V θ) (g : G) (hg : g ∈ I) (h : G) (hh : h ∈ I ⊓ A) :
    induceCharacter W V θ (g * h) = induceCharacter W V θ g := by
  rw [ind_apply _ (W.mul_mem (S.IW hg) (S.IW hh.1)), ind_apply _ (S.IW hg)]
  refine finsum_congr fun x => ?_
  have hc := (x.out).2
  have e : ((x.out : G))⁻¹ * (g * h) * (x.out : G) =
      ((x.out : G)⁻¹ * g * (x.out : G)) * ((x.out : G)⁻¹ * h * (x.out : G)) := by group
  rw [e]
  exact S.inv _ (S.c1' hc hg) _ ⟨S.c1' hc hh.1, S.c2' hc hh⟩

lemma WeilInductionSetting.sumInd (S : WeilInductionSetting I J A W V θ) [Finite (I ⧸ A.subgroupOf I)] [Finite (W ⧸ V.subgroupOf W)]
    (i : G → ℕ) (i1 : ∀ c ∈ W, ∀ g ∈ I, i (c⁻¹ * g * c) = i g)
    (i2 : ∀ g ∈ I, ∀ h ∈ I ⊓ A, i (g * h) = i g) :
    ∑ᶠ q : I ⧸ A.subgroupOf I, (i (q.out : G) : ℂ) * induceCharacter W V θ (q.out : G) =
      (V.relIndex W : ℂ) * ∑ᶠ q : J ⧸ A.subgroupOf J, (i (q.out : G) : ℂ) * θ (q.out : G) := by
  let _ := Fintype.ofFinite (I ⧸ A.subgroupOf I)
  let _ := Fintype.ofFinite (W ⧸ V.subgroupOf W)
  let F : G → ℂ := fun g => (i g : ℂ) * θ g
  have hF : ∀ g ∈ I, ∀ h ∈ I ⊓ A, F (g * h) = F g := fun g hg h hh => by
    simp only [F]; rw [i2 g hg h hh, S.inv g hg h hh]
  have hz : ∀ g ∈ I, g ∉ J → F g = 0 := fun g hg hJ => by
    simp only [F]; rw [S.off g fun h' => hJ (S.MemOfMemInertia g hg h'), mul_zero]
  have h1 : ∀ x : W ⧸ V.subgroupOf W, ∑ᶠ q : I ⧸ A.subgroupOf I, (i (q.out : G) : ℂ) *
      θ ((x.out : G)⁻¹ * (q.out : G) * (x.out : G)) = ∑ᶠ q : J ⧸ A.subgroupOf J, F (q.out : G) := fun x => by
    have hc := (x.out).2
    rw [← sum_sub I J A S.SubgroupLeInertia F hF hz, ← sum_conj I A (x.out : G) (fun g hg => S.c1' hc hg)
      (fun g hg => S.c1 _ hc g hg) (fun g hg => S.c2' hc hg) (fun g hg => S.c2 _ hc g hg) F hF]
    refine finsum_congr fun q => ?_
    simp only [F]
    rw [i1 _ hc _ q.out.2]
  have h2 : ∀ q : I ⧸ A.subgroupOf I, (i (q.out : G) : ℂ) * induceCharacter W V θ (q.out : G) =
      ∑ x : W ⧸ V.subgroupOf W, (i (q.out : G) : ℂ) * θ ((x.out : G)⁻¹ * (q.out : G) * (x.out : G)) := fun q => by
    rw [ind_apply _ (S.IW q.out.2), finsum_eq_sum_of_fintype, Finset.mul_sum]
  simp only [h2]
  rw [finsum_eq_sum_of_fintype, Finset.sum_comm]
  simp only [← finsum_eq_sum_of_fintype, h1]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  rfl

lemma ind_one [Finite (W ⧸ V.subgroupOf W)] : induceCharacter W V θ 1 = (V.relIndex W : ℂ) * θ 1 := by
  let _ := Fintype.ofFinite (W ⧸ V.subgroupOf W)
  rw [ind_apply _ W.one_mem, finsum_eq_sum_of_fintype]
  simp only [mul_one, inv_mul_cancel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card]
  rfl

lemma sum_split (I A : Subgroup G) [Finite (I ⧸ A.subgroupOf I)] (i : G → ℕ) (θ : G → ℂ) (t : ℂ) :
    ∑ᶠ q : I ⧸ A.subgroupOf I, (i (q.out : G) : ℂ) * (t - θ (q.out : G)) =
      ((∑ᶠ q : I ⧸ A.subgroupOf I, i (q.out : G) : ℕ) : ℂ) * t -
        ∑ᶠ q : I ⧸ A.subgroupOf I, (i (q.out : G) : ℂ) * θ (q.out : G) := by
  let _ := Fintype.ofFinite (I ⧸ A.subgroupOf I)
  simp only [finsum_eq_sum_of_fintype, mul_sub, Finset.sum_sub_distrib, Nat.cast_sum, Finset.sum_mul]

lemma card_quot (I J A : Subgroup G) (hJ : J ≤ I) (hA : I ⊓ A ≤ J) :
    Nat.card (I ⧸ A.subgroupOf I) = Nat.card (J ⧸ A.subgroupOf J) * J.relIndex I := by
  have h1 : Nat.card (I ⧸ A.subgroupOf I) = A.relIndex I := rfl
  have h2 : Nat.card (J ⧸ A.subgroupOf J) = A.relIndex J := rfl
  have h3 : A ⊓ J = A ⊓ I := le_antisymm (inf_le_inf_left _ hJ) fun g hg => ⟨hg.1, hA ⟨hg.2, hg.1⟩⟩
  rw [h1, h2, ← Subgroup.inf_relIndex_right A I, ← Subgroup.inf_relIndex_right A J, h3,
    ← h3, Subgroup.relIndex_mul_relIndex _ _ _ inf_le_right hJ, h3]

end PhiModuleTheory.ArtinConductorTheory.InertiaRamificationLemmas
end
end
section

open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PhiModuleTheory.X.CongruenceKernelIndex
open PadicHodge
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def MatrixDivisibleByPrimePow (k : ℕ) (x : Matrix ι ι ℤ_[p]) : Prop := ∃ A : Matrix ι ι ℤ_[p], x = ((p : ℤ_[p]) ^ k) • A

theorem MatrixDivisibleByPrimePow.zero (k : ℕ) : MatrixDivisibleByPrimePow k (0 : Matrix ι ι ℤ_[p]) := ⟨0, by simp⟩
theorem MatrixDivisibleByPrimePow.add {k : ℕ} {x y : Matrix ι ι ℤ_[p]} (a : MatrixDivisibleByPrimePow k x) (b : MatrixDivisibleByPrimePow k y) : MatrixDivisibleByPrimePow k (x + y) := by
  obtain ⟨A, rfl⟩ := a; obtain ⟨B, rfl⟩ := b; exact ⟨A + B, by simp [smul_add]⟩
theorem MatrixDivisibleByPrimePow.neg {k : ℕ} {x : Matrix ι ι ℤ_[p]} (a : MatrixDivisibleByPrimePow k x) : MatrixDivisibleByPrimePow k (-x) := by
  obtain ⟨A, rfl⟩ := a; exact ⟨-A, by simp⟩
theorem MatrixDivisibleByPrimePow.sub {k : ℕ} {x y : Matrix ι ι ℤ_[p]} (a : MatrixDivisibleByPrimePow k x) (b : MatrixDivisibleByPrimePow k y) : MatrixDivisibleByPrimePow k (x - y) := by
  rw [sub_eq_add_neg]; exact a.add b.neg
theorem MatrixDivisibleByPrimePow.mulR {k : ℕ} {x : Matrix ι ι ℤ_[p]} (a : MatrixDivisibleByPrimePow k x) (y : Matrix ι ι ℤ_[p]) : MatrixDivisibleByPrimePow k (x * y) := by
  obtain ⟨A, rfl⟩ := a; exact ⟨A * y, by simp⟩
theorem MatrixDivisibleByPrimePow.mulL {k : ℕ} {x : Matrix ι ι ℤ_[p]} (a : MatrixDivisibleByPrimePow k x) (y : Matrix ι ι ℤ_[p]) : MatrixDivisibleByPrimePow k (y * x) := by
  obtain ⟨A, rfl⟩ := a; exact ⟨y * A, by simp⟩
theorem MatrixDivisibleByPrimePow.mono {k l : ℕ} (h : k ≤ l) {x : Matrix ι ι ℤ_[p]} (a : MatrixDivisibleByPrimePow l x) : MatrixDivisibleByPrimePow k x := by
  obtain ⟨A, rfl⟩ := a
  refine ⟨((p : ℤ_[p]) ^ (l - k)) • A, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]
theorem MatrixDivisibleByPrimePow.matrixDivisibleByPrimePow_mul {k l : ℕ} {x y : Matrix ι ι ℤ_[p]} (a : MatrixDivisibleByPrimePow k x) (b : MatrixDivisibleByPrimePow l y) : MatrixDivisibleByPrimePow (k + l) (x * y) := by
  obtain ⟨A, rfl⟩ := a; obtain ⟨B, rfl⟩ := b
  exact ⟨A * B, by simp [smul_smul, pow_add, mul_comm]⟩

theorem padicInt_prime_ne_zero₃ : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem smul_inj' (k : ℕ) {A B : Matrix ι ι ℤ_[p]} (h : ((p : ℤ_[p]) ^ k) • A = ((p : ℤ_[p]) ^ k) • B) : A = B := by
  ext a b
  have := congrFun (congrFun h a) b
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ (pow_ne_zero k padicInt_prime_ne_zero₃) this

def InertiaSubgroupOfResidueAction (p : ℕ) [Fact p.Prime] : Subgroup (Γ p) where
  carrier := {g | Deg g 0 0}
  one_mem' := fun x _ => by simp
  mul_mem' := fun {a b} ha hb x hx => by
    have h1 := ha (b x) (by rw [norm_gal]; exact hx)
    have h2 := hb x hx
    simp only [pow_zero, pow_one, AlgEquiv.mul_apply] at *
    have : a (b x) - x = (a (b x) - b x) + (b x - x) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)
  inv_mem' := fun {g} h x hx => by
    have h1 := h (g⁻¹ x) (by rw [norm_gal]; exact hx)
    simp only [pow_zero, pow_one] at *
    rw [← norm_neg, neg_sub]
    have e : g (g⁻¹ x) = x := by
      rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
    rwa [e] at h1

structure IsIntegralRepCongruentOne (H : Subgroup (Γ p)) (R : Γ p → Matrix ι ι ℤ_[p]) : Prop where
  op : IsOpen (H : Set (Γ p))
  one : R 1 = 1
  mul : ∀ a ∈ H, ∀ b ∈ H, R (a * b) = R a * R b
  lv : ∀ g ∈ H, MatrixDivisibleByPrimePow (p := p) 2 (R g - 1)
  ct : ∀ k, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ H, g ∈ U → MatrixDivisibleByPrimePow (p := p) k (R g - 1)

variable {H : Subgroup (Γ p)} {R : Γ p → Matrix ι ι ℤ_[p]}

theorem IsIntegralRepCongruentOne.integralRep_inv_mul_self (h : IsIntegralRepCongruentOne H R) {g} (hg : g ∈ H) : R g⁻¹ * R g = 1 := by
  rw [← h.mul _ (H.inv_mem hg) _ hg, inv_mul_cancel, h.one]
theorem IsIntegralRepCongruentOne.invR (h : IsIntegralRepCongruentOne H R) {g} (hg : g ∈ H) : R g * R g⁻¹ = 1 := by
  rw [← h.mul _ hg _ (H.inv_mem hg), mul_inv_cancel, h.one]

def CongruenceKernelSubgroup₂ (h : IsIntegralRepCongruentOne H R) (k : ℕ) : Subgroup (Γ p) where
  carrier := {g | g ∈ H ∧ MatrixDivisibleByPrimePow k (R g - 1)}
  one_mem' := ⟨H.one_mem, by rw [h.one, sub_self]; exact MatrixDivisibleByPrimePow.zero k⟩
  mul_mem' := fun {a b} ha hb => ⟨H.mul_mem ha.1 hb.1, by
    rw [h.mul _ ha.1 _ hb.1]
    have : R a * R b - 1 = (R a - 1) * R b + (R b - 1) := by noncomm_ring
    rw [this]; exact (ha.2.mulR _).add hb.2⟩
  inv_mem' := fun {g} hg => ⟨H.inv_mem hg.1, by
    have : R g⁻¹ - 1 = -(R g⁻¹ * (R g - 1)) := by
      rw [mul_sub, h.integralRep_inv_mul_self hg.1]; noncomm_ring
    rw [this]; exact (hg.2.mulL _).neg⟩

theorem isOpen_Hk (h : IsIntegralRepCongruentOne H R) (k : ℕ) : IsOpen (CongruenceKernelSubgroup₂ h k : Set (Γ p)) := by
  obtain ⟨U, hU, hk⟩ := h.ct k
  refine Subgroup.isOpen_mono (H₁ := H ⊓ U) (fun g hg => ⟨hg.1, hk g hg.1 hg.2⟩) ?_
  exact IsOpen.inter h.op hU

def InertiaImageModPowSubgroup (h : IsIntegralRepCongruentOne H R) (k : ℕ) : Subgroup (Γ p) where
  carrier := {g | g ∈ H ∧ ∃ i ∈ H, i ∈ InertiaSubgroupOfResidueAction p ∧ MatrixDivisibleByPrimePow k (R g - R i)}
  one_mem' := ⟨H.one_mem, 1, H.one_mem, (InertiaSubgroupOfResidueAction p).one_mem, by rw [sub_self]; exact MatrixDivisibleByPrimePow.zero k⟩
  mul_mem' := fun {a b} ha hb => by
    obtain ⟨ha0, i, hi, hi', ha1⟩ := ha
    obtain ⟨hb0, j, hj, hj', hb1⟩ := hb
    refine ⟨H.mul_mem ha0 hb0, i * j, H.mul_mem hi hj, (InertiaSubgroupOfResidueAction p).mul_mem hi' hj', ?_⟩
    rw [h.mul _ ha0 _ hb0, h.mul _ hi _ hj]
    have : R a * R b - R i * R j = (R a - R i) * R b + R i * (R b - R j) := by noncomm_ring
    rw [this]; exact (ha1.mulR _).add (hb1.mulL _)
  inv_mem' := fun {g} hg => by
    obtain ⟨h0, i, hi, hi', h1⟩ := hg
    refine ⟨H.inv_mem h0, i⁻¹, H.inv_mem hi, (InertiaSubgroupOfResidueAction p).inv_mem hi', ?_⟩
    have : R g⁻¹ - R i⁻¹ = -(R g⁻¹ * (R g - R i) * R i⁻¹) := by
      rw [mul_sub, sub_mul, h.integralRep_inv_mul_self h0, mul_assoc, h.invR hi]; noncomm_ring
    rw [this]; exact ((h1.mulL _).mulR _).neg

def inertiaCongruenceFiltration (h : IsIntegralRepCongruentOne H R) (T j : ℕ) : Subgroup (Γ p) := InertiaImageModPowSubgroup h T ⊓ CongruenceKernelSubgroup₂ h j

theorem Hk_le_HT_of_Sd (h : IsIntegralRepCongruentOne H R) (T : ℕ) : CongruenceKernelSubgroup₂ h T ≤ InertiaImageModPowSubgroup h T := fun g hg =>
  ⟨hg.1, 1, H.one_mem, (InertiaSubgroupOfResidueAction p).one_mem, by rw [h.one]; exact hg.2⟩

theorem mem_of_mem_gG (h : IsIntegralRepCongruentOne H R) {T j g} (hg : g ∈ inertiaCongruenceFiltration h T j) : g ∈ H := hg.2.1
theorem Dv_sub_one_of_mem_gG (h : IsIntegralRepCongruentOne H R) {T j g} (hg : g ∈ inertiaCongruenceFiltration h T j) : MatrixDivisibleByPrimePow j (R g - 1) := hg.2.2

theorem gG_le_gG_of_le (h : IsIntegralRepCongruentOne H R) (T : ℕ) {j k : ℕ} (hk : j ≤ k) : inertiaCongruenceFiltration h T k ≤ inertiaCongruenceFiltration h T j := fun _ hg =>
  ⟨hg.1, hg.2.1, hg.2.2.mono hk⟩

theorem congruenceKernelSubgroup_le_filtration (h : IsIntegralRepCongruentOne H R) {T j : ℕ} (hj : j ≤ T) : CongruenceKernelSubgroup₂ h T ≤ inertiaCongruenceFiltration h T j := fun g hg =>
  ⟨Hk_le_HT_of_Sd h T hg, hg.1, hg.2.mono hj⟩

theorem isOpen_gG (h : IsIntegralRepCongruentOne H R) {T j : ℕ} (hj : j ≤ T) : IsOpen (inertiaCongruenceFiltration h T j : Set (Γ p)) :=
  Subgroup.isOpen_mono (congruenceKernelSubgroup_le_filtration h hj) (isOpen_Hk h T)

theorem exists_mem_Ie_inv_mul_mem_Hk (h : IsIntegralRepCongruentOne H R) {T j g} (hj : j ≤ T) (hg : g ∈ inertiaCongruenceFiltration h T j) :
    ∃ i ∈ inertiaCongruenceFiltration h T j, i ∈ InertiaSubgroupOfResidueAction p ∧ i⁻¹ * g ∈ CongruenceKernelSubgroup₂ h T := by
  obtain ⟨⟨h0, i, hi, hi', h1⟩, -, h2⟩ := hg
  have hiT : i ∈ InertiaImageModPowSubgroup h T := ⟨hi, i, hi, hi', by rw [sub_self]; exact MatrixDivisibleByPrimePow.zero T⟩
  refine ⟨i, ⟨hiT, hi, ?_⟩, hi', H.mul_mem (H.inv_mem hi) h0, ?_⟩
  · have : R i - 1 = (R g - 1) - (R g - R i) := by abel
    rw [this]; exact h2.sub (h1.mono hj)
  · rw [h.mul _ (H.inv_mem hi) _ h0]
    have : R i⁻¹ * R g - 1 = R i⁻¹ * (R g - R i) := by rw [mul_sub, h.integralRep_inv_mul_self hi]
    rw [this]; exact h1.mulL _

theorem isTotallyRamifiedOpenSubgroup_filtration (h : IsIntegralRepCongruentOne H R) {T j k : ℕ} (hj : j ≤ k) (hk : k ≤ T) : IsTotallyRamifiedOpenSubgroup (inertiaCongruenceFiltration h T k) (inertiaCongruenceFiltration h T j) := by
  refine ⟨isOpen_gG h hk, gG_le_gG_of_le h T hj, fun g hg => ?_⟩
  obtain ⟨i, h1, h2, h3⟩ := exists_mem_Ie_inv_mul_mem_Hk h (hj.trans hk) hg
  exact ⟨i, h1, h2, congruenceKernelSubgroup_le_filtration h hk h3⟩

theorem isTotallyRamifiedOpenSubgroup_of_le_of_le (h : IsIntegralRepCongruentOne H R) {T j : ℕ} (hj : j ≤ T) {G' : Subgroup (Γ p)} (h1 : CongruenceKernelSubgroup₂ h T ≤ G')
    (h2 : G' ≤ inertiaCongruenceFiltration h T j) : IsTotallyRamifiedOpenSubgroup G' (inertiaCongruenceFiltration h T j) := by
  refine ⟨Subgroup.isOpen_mono h1 (isOpen_Hk h T), h2, fun g hg => ?_⟩
  obtain ⟨i, a, b, c⟩ := exists_mem_Ie_inv_mul_mem_Hk h hj hg
  exact ⟨i, a, b, h1 c⟩

theorem pow_exp (x : Matrix ι ι ℤ_[p]) (n : ℕ) :
    ∃ B : Matrix ι ι ℤ_[p], (1 + x) ^ n = 1 + (n : ℤ_[p]) • x + x * x * B := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨(n : ℤ_[p]) • 1 + B + B * x, ?_⟩
    rw [pow_succ, hB]
    push_cast
    simp only [add_smul, one_smul, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    abel

def red (A : Matrix ι ι ℤ_[p]) : Matrix ι ι (ZMod p) := A.map PadicInt.toZMod

theorem red_add (A B : Matrix ι ι ℤ_[p]) : red (A + B) = red A + red B := by
  ext a b; simp [red]
theorem red_p (A : Matrix ι ι ℤ_[p]) {k : ℕ} (hk : 1 ≤ k) : red (((p : ℤ_[p]) ^ k) • A) = 0 := by
  ext a b
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  simp [red, pow_succ]

theorem red_zero {A : Matrix ι ι ℤ_[p]} (h : red A = 0) : MatrixDivisibleByPrimePow (p := p) 1 A := by
  have : ∀ a b, ∃ c, A a b = (p : ℤ_[p]) * c := fun a b => by
    have h1 : PadicInt.toZMod (A a b) = 0 := congrFun (congrFun h a) b
    have h2 : A a b ∈ RingHom.ker (PadicInt.toZMod (p := p)) := h1
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h2
    exact h2
  choose c hc using this
  exact ⟨Matrix.of c, by ext a b; simpa using hc a b⟩

def InertiaImageGradedPiece (R : Γ p → Matrix ι ι ℤ_[p]) (H : Subgroup (Γ p)) (j : ℕ) : Set (Matrix ι ι (ZMod p)) :=
  {v | ∃ i ∈ H, i ∈ InertiaSubgroupOfResidueAction p ∧ ∃ A, R i - 1 = ((p : ℤ_[p]) ^ j) • A ∧ v = red A}

theorem R_pow (h : IsIntegralRepCongruentOne H R) {i} (hi : i ∈ H) (n : ℕ) : R (i ^ n) = R i ^ n := by
  induction n with
  | zero => simp [h.one]
  | succ n ih => rw [pow_succ, pow_succ, h.mul _ (H.pow_mem hi n) _ hi, ih]

theorem Vs_subset_succ (h : IsIntegralRepCongruentOne H R) {j : ℕ} (hj : 2 ≤ j) : InertiaImageGradedPiece R H j ⊆ InertiaImageGradedPiece R H (j + 1) := by
  rintro v ⟨i, hi, hi', A, hA, rfl⟩
  obtain ⟨B, hB⟩ := pow_exp (((p : ℤ_[p]) ^ j) • A) p
  refine ⟨i ^ p, H.pow_mem hi p, (InertiaSubgroupOfResidueAction p).pow_mem hi' p, A + ((p : ℤ_[p]) ^ (j - 1)) • (A * A * B), ?_, ?_⟩
  · have hR : R i = 1 + ((p : ℤ_[p]) ^ j) • A := by rw [← hA]; abel
    have e2 : (p : ℤ_[p]) ^ (j + 1) * (p : ℤ_[p]) ^ (j - 1) = (p : ℤ_[p]) ^ j * (p : ℤ_[p]) ^ j := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [R_pow h hi, hR, hB, smul_add, smul_smul ((p : ℤ_[p]) ^ (j + 1)), e2, pow_succ' _ j]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    abel
  · rw [red_add, red_p _ (by omega), add_zero]

theorem Vs_eventually_constant (h : IsIntegralRepCongruentOne H R) : ∃ m, 2 ≤ m ∧ ∀ j, m ≤ j → InertiaImageGradedPiece R H j = InertiaImageGradedPiece R H m := by
  have hm : Monotone fun k => InertiaImageGradedPiece R H (k + 2) :=
    monotone_nat_of_le_succ fun k => Vs_subset_succ h (by omega)
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition ⟨_, hm⟩
  refine ⟨n + 2, by omega, fun j hj => ?_⟩
  have := hn (j - 2) (by omega)
  simp only [OrderHom.coe_mk] at this
  rw [this, Nat.sub_add_cancel (by omega)]

def Xq (j : ℕ) (x : Matrix ι ι ℤ_[p]) : Matrix ι ι ℤ_[p] :=
  open Classical in if h : MatrixDivisibleByPrimePow j x then h.choose else 0
theorem eq_pow_smul_Xq {j : ℕ} {x : Matrix ι ι ℤ_[p]} (h : MatrixDivisibleByPrimePow j x) : x = ((p : ℤ_[p]) ^ j) • Xq j x := by
  rw [Xq, dif_pos h]; exact h.choose_spec
theorem Xq_eq_of_eq_pow_smul {j : ℕ} {x A : Matrix ι ι ℤ_[p]} (h : x = ((p : ℤ_[p]) ^ j) • A) : Xq j x = A :=
  smul_inj' j ((eq_pow_smul_Xq ⟨A, h⟩).symm.trans h)

def ph (h : IsIntegralRepCongruentOne H R) (T j : ℕ) (hj : 1 ≤ j) : inertiaCongruenceFiltration h T j →* Multiplicative (Matrix ι ι (ZMod p)) where
  toFun g := Multiplicative.ofAdd (red (Xq j (R g.1 - 1)))
  map_one' := by
    have : Xq j (R ((1 : inertiaCongruenceFiltration h T j) : Γ p) - 1) = (0 : Matrix ι ι ℤ_[p]) :=
      Xq_eq_of_eq_pow_smul (by simp [h.one])
    rw [this]
    have : red (0 : Matrix ι ι ℤ_[p]) = 0 := by ext a b; simp [red]
    rw [this]; rfl
  map_mul' a b := by
    have ha := eq_pow_smul_Xq (Dv_sub_one_of_mem_gG h a.2)
    have hb := eq_pow_smul_Xq (Dv_sub_one_of_mem_gG h b.2)
    have e : R (a * b : inertiaCongruenceFiltration h T j).1 - 1 = ((p : ℤ_[p]) ^ j) • (((p : ℤ_[p]) ^ j) • (Xq j (R a.1 - 1) * Xq j (R b.1 - 1)) +
        (Xq j (R a.1 - 1) + Xq j (R b.1 - 1))) := by
      have e1 : R (a * b : inertiaCongruenceFiltration h T j).1 - 1 = (R a.1 - 1) * (R b.1 - 1) + ((R a.1 - 1) + (R b.1 - 1)) := by
        rw [Subgroup.coe_mul, h.mul _ (mem_of_mem_gG h a.2) _ (mem_of_mem_gG h b.2)]; noncomm_ring
      rw [e1]
      generalize Xq j (R a.1 - 1) = A at ha ⊢
      generalize Xq j (R b.1 - 1) = B at hb ⊢
      rw [ha, hb]
      simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [Xq_eq_of_eq_pow_smul e, red_add, red_p _ hj, zero_add, red_add]
    rfl

theorem gradedPieceHom_eq_one_iff (h : IsIntegralRepCongruentOne H R) {T j : ℕ} (hj : 1 ≤ j) (g : inertiaCongruenceFiltration h T j) :
    ph h T j hj g = 1 ↔ g.1 ∈ inertiaCongruenceFiltration h T (j + 1) := by
  have e := eq_pow_smul_Xq (Dv_sub_one_of_mem_gG h g.2)
  constructor
  · intro k
    obtain ⟨B, hB⟩ := red_zero (Multiplicative.ofAdd.injective k)
    refine ⟨g.2.1, g.2.2.1, B, ?_⟩
    rw [e, hB, smul_smul, pow_succ]; simp [pow_succ]
  · intro k
    obtain ⟨B, hB⟩ := k.2.2
    have : R g.1 - 1 = ((p : ℤ_[p]) ^ j) • (((p : ℤ_[p]) ^ 1) • B) := by
      rw [hB, smul_smul, pow_add]
    show Multiplicative.ofAdd (red (Xq j (R g.1 - 1))) = 1
    rw [Xq_eq_of_eq_pow_smul this, red_p _ le_rfl]; rfl

theorem mem_range_gradedPieceHom (h : IsIntegralRepCongruentOne H R) {T j : ℕ} (hj : 1 ≤ j) (hT : j + 1 ≤ T) (v : Multiplicative (Matrix ι ι (ZMod p))) :
    v ∈ (ph h T j hj).range ↔ Multiplicative.toAdd v ∈ InertiaImageGradedPiece R H j := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨⟨h0, i, hi, hi', h1⟩, -, h2⟩ := g.2
    obtain ⟨B, hB⟩ := h1.mono hT
    have e := eq_pow_smul_Xq h2
    refine ⟨i, hi, hi', Xq j (R g.1 - 1) + ((p : ℤ_[p]) ^ 1) • (-B), ?_, ?_⟩
    · rw [smul_add, ← e, smul_smul, ← pow_add]
      have : R i - 1 = (R g.1 - 1) - (R g.1 - R i) := by abel
      rw [this, hB]; simp [sub_eq_add_neg]
    · rw [red_add, red_p _ le_rfl, add_zero]; rfl
  · rintro ⟨i, hi, hi', A, hA, hv⟩
    have hiT : i ∈ InertiaImageModPowSubgroup h T := ⟨hi, i, hi, hi', by rw [sub_self]; exact MatrixDivisibleByPrimePow.zero T⟩
    refine ⟨⟨i, hiT, hi, A, hA⟩, ?_⟩
    show Multiplicative.ofAdd (red (Xq j (R i - 1))) = v
    rw [Xq_eq_of_eq_pow_smul hA, ← hv]; rfl

theorem ker_gradedPieceHom (h : IsIntegralRepCongruentOne H R) {T j : ℕ} (hj : 1 ≤ j) :
    (ph h T j hj).ker = (inertiaCongruenceFiltration h T (j + 1)).subgroupOf (inertiaCongruenceFiltration h T j) := by
  ext g; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, gradedPieceHom_eq_one_iff]

theorem rel_card (h : IsIntegralRepCongruentOne H R) {T j : ℕ} (hj : 1 ≤ j) (hT : j + 1 ≤ T) :
    (inertiaCongruenceFiltration h T (j + 1)).relIndex (inertiaCongruenceFiltration h T j) = Nat.card (InertiaImageGradedPiece R H j) := by
  rw [Subgroup.relIndex, ← ker_gradedPieceHom h hj, Subgroup.index_ker]
  exact Nat.card_congr (Equiv.subtypeEquiv Multiplicative.toAdd (mem_range_gradedPieceHom h hj hT))

end
end PhiModuleTheory.X.CongruenceKernelIndex
end
section

open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PhiModuleTheory.X.CongruenceQuotientCharacter
open PadicHodge PhiModuleTheory.X.CongruenceKernelIndex
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def kap (t : ℕ) (x : ℤ_[p]) : ℂˣ := Circle.toUnits (ZMod.toCircle (PadicInt.toZModPow t x))

theorem kap_add (t : ℕ) (x y : ℤ_[p]) : kap t (x + y) = kap t x * kap t y := by
  simp only [kap, map_add, AddChar.map_add_eq_mul, map_mul]
theorem kap_zero (t : ℕ) : kap t (0 : ℤ_[p]) = 1 := by
  simp only [kap, map_zero, AddChar.map_zero_eq_one, map_one]
theorem kap_one_iff (t : ℕ) (x : ℤ_[p]) : kap t x = 1 ↔ (p : ℤ_[p]) ^ t ∣ x := by
  have h1 : Function.Injective (Circle.toUnits) := fun a b h => by
    ext; exact congrArg Units.val h
  have : kap t x = 1 ↔ PadicInt.toZModPow t x = 0 := by
    rw [kap, ← map_one Circle.toUnits, h1.eq_iff, ← AddChar.map_zero_eq_one (ZMod.toCircle (N := p ^ t)),
      (ZMod.injective_toCircle (N := p ^ t)).eq_iff]
  rw [this, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
theorem kap_congr {t : ℕ} {x y : ℤ_[p]} (h : (p : ℤ_[p]) ^ t ∣ x - y) : kap t x = kap t y := by
  calc kap t x = kap t (y + (x - y)) := by congr 1; ring
    _ = kap t y := by rw [kap_add, (kap_one_iff t (x - y)).2 h, mul_one]
theorem kap_nsmul (t n : ℕ) (x : ℤ_[p]) : kap t ((n : ℤ_[p]) * x) = kap t x ^ n := by
  induction n with
  | zero => simp [kap_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, kap_add, ih, pow_succ]

theorem kap_p (t : ℕ) (x : ℤ_[p]) : kap (t + 1) ((p : ℤ_[p]) * x) = kap t x := by
  have hn : (p : ℕ) ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨n, hn1⟩ : ∃ n : ℕ, PadicInt.toZModPow (t + 1) x = (n : ZMod (p ^ (t + 1))) :=
    ⟨(PadicInt.toZModPow (t + 1) x).val, by rw [ZMod.natCast_zmod_val]⟩
  have hn0 : PadicInt.toZModPow t x = (n : ZMod (p ^ t)) := by
    have e := PadicInt.cast_toZModPow (p := p) t (t + 1) (by omega) x
    rw [← e, hn1]; exact ZMod.cast_natCast (pow_dvd_pow p (by omega)) n
  have e1 : PadicInt.toZModPow (t + 1) ((p : ℤ_[p]) * x) = ((p * n : ℕ) : ZMod (p ^ (t + 1))) := by
    rw [map_mul, hn1, map_natCast]; push_cast; rfl
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast hn
  apply Units.ext
  simp only [kap, e1, hn0, Circle.toUnits_apply, Units.val_mk0]
  rw [ZMod.toCircle_natCast, ZMod.toCircle_natCast]
  congr 1
  push_cast
  field_simp
  ring

theorem addChar_add_level_prime_pow_mul (j t : ℕ) (x : ℤ_[p]) : kap (j + t) ((p : ℤ_[p]) ^ j * x) = kap t x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show j + 1 + t = (j + t) + 1 by omega, pow_succ', mul_assoc, kap_p, ih]

theorem kap_pow (t : ℕ) (x : ℤ_[p]) : kap (t + 1) x ^ p = kap t x := by
  rw [← kap_nsmul, kap_p]

theorem kap_ppow (t : ℕ) (x : ℤ_[p]) : kap t x ^ p ^ t = 1 := by
  have := kap_nsmul t (p ^ t) x
  rw [← this, (kap_one_iff t _).2]
  push_cast
  exact Dvd.intro _ rfl

def lf (L x : Matrix ι ι ℤ_[p]) : ℤ_[p] := ∑ a, ∑ b, L a b * x a b
theorem matrixLinearForm_add (L x y : Matrix ι ι ℤ_[p]) : lf L (x + y) = lf L x + lf L y := by
  simp [lf, mul_add, Finset.sum_add_distrib]
theorem matrixLinearForm_smul (L x : Matrix ι ι ℤ_[p]) (c : ℤ_[p]) : lf L (c • x) = c * lf L x := by
  simp only [lf, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
theorem addChar_matrixLinearForm_eq_one_of_dvd {t : ℕ} {x : Matrix ι ι ℤ_[p]} (L : Matrix ι ι ℤ_[p]) (h : MatrixDivisibleByPrimePow t x) : kap t (lf L x) = 1 := by
  obtain ⟨A, rfl⟩ := h
  rw [matrixLinearForm_smul, kap_one_iff]; exact Dvd.intro _ rfl

variable {H : Subgroup (Γ p)} {R : Γ p → Matrix ι ι ℤ_[p]}

def psi (h : IsIntegralRepCongruentOne H R) (T j t : ℕ) (L : Matrix ι ι ℤ_[p]) (ht : t ≤ 2 * j) : inertiaCongruenceFiltration h T j →* ℂˣ where
  toFun g := kap t (lf L (R g.1 - 1))
  map_one' := by
    have : R ((1 : inertiaCongruenceFiltration h T j) : Γ p) - 1 = (0 : Matrix ι ι ℤ_[p]) := by simp [h.one]
    rw [this]; simp [lf, kap_zero]
  map_mul' a b := by
    have e1 : R (a * b : inertiaCongruenceFiltration h T j).1 - 1 = (R a.1 - 1) * (R b.1 - 1) + ((R a.1 - 1) + (R b.1 - 1)) := by
      rw [Subgroup.coe_mul, h.mul _ (mem_of_mem_gG h a.2) _ (mem_of_mem_gG h b.2)]; noncomm_ring
    have e2 : MatrixDivisibleByPrimePow t ((R a.1 - 1) * (R b.1 - 1)) :=
      MatrixDivisibleByPrimePow.mono (by omega) ((Dv_sub_one_of_mem_gG h a.2).matrixDivisibleByPrimePow_mul (Dv_sub_one_of_mem_gG h b.2))
    rw [e1, matrixLinearForm_add, kap_add, addChar_matrixLinearForm_eq_one_of_dvd L e2, one_mul, matrixLinearForm_add, kap_add]

theorem psi_apply (h : IsIntegralRepCongruentOne H R) {T j t : ℕ} {L : Matrix ι ι ℤ_[p]} {ht : t ≤ 2 * j} (g : inertiaCongruenceFiltration h T j) :
    psi h T j t L ht g = kap t (lf L (R g.1 - 1)) := rfl

theorem psi_pow (h : IsIntegralRepCongruentOne H R) {T j t : ℕ} {L : Matrix ι ι ℤ_[p]} (ht : t + 1 ≤ 2 * j) :
    psi h T j (t + 1) L ht ^ p = psi h T j t L (by omega) := by
  ext g
  simp only [MonoidHom.pow_apply, psi_apply, kap_pow]

theorem psi_ppow (h : IsIntegralRepCongruentOne H R) {T j t : ℕ} {L : Matrix ι ι ℤ_[p]} (ht : t ≤ 2 * j) :
    psi h T j t L ht ^ p ^ t = 1 := by
  ext g
  simp only [MonoidHom.pow_apply, psi_apply, kap_ppow, MonoidHom.one_apply]

theorem psi_res (h : IsIntegralRepCongruentOne H R) {T j k t : ℕ} {L : Matrix ι ι ℤ_[p]} (hk : j ≤ k) (ht : t ≤ 2 * j) :
    (psi h T j t L ht).comp (Subgroup.inclusion (gG_le_gG_of_le h T hk)) = psi h T k t L (by omega) := rfl

theorem psi_triv (h : IsIntegralRepCongruentOne H R) {T j t : ℕ} {L : Matrix ι ι ℤ_[p]} {ht : t ≤ 2 * j} (g : inertiaCongruenceFiltration h T j)
    (hg : MatrixDivisibleByPrimePow t (R g.1 - 1)) : psi h T j t L ht g = 1 := addChar_matrixLinearForm_eq_one_of_dvd L hg

theorem isOpen_ker_psi (h : IsIntegralRepCongruentOne H R) {T j t : ℕ} {L : Matrix ι ι ℤ_[p]} {ht : t ≤ 2 * j} (hj : j ≤ T) (hT : t ≤ T) :
    OpK (psi h T j t L ht) :=
  ⟨CongruenceKernelSubgroup₂ h T, isOpen_Hk h T, congruenceKernelSubgroup_le_filtration h hj, fun g hg => psi_triv h g (hg.2.mono hT)⟩

theorem exists_inertia_character_ne_one (h : IsIntegralRepCongruentOne H R) {T j : ℕ} (hj : j ≤ T) (ψ : inertiaCongruenceFiltration h T j →* ℂˣ)
    (hT : ∀ g : inertiaCongruenceFiltration h T j, g.1 ∈ CongruenceKernelSubgroup₂ h T → ψ g = 1) {g : inertiaCongruenceFiltration h T j} (hg : ψ g ≠ 1) :
    ∃ i : inertiaCongruenceFiltration h T j, Deg i.1 0 0 ∧ ψ i ≠ 1 := by
  obtain ⟨i, h1, h2, h3⟩ := exists_mem_Ie_inv_mul_mem_Hk h hj g.2
  refine ⟨⟨i, h1⟩, h2, fun k => hg ?_⟩
  have : g = ⟨i, h1⟩ * (⟨i, h1⟩⁻¹ * g) := by group
  rw [this, map_mul, k, one_mul]
  exact hT _ h3

end
end PhiModuleTheory.X.CongruenceQuotientCharacter
end
section

open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PhiModuleTheory.X.DualCharacterExistence
open PadicHodge PhiModuleTheory.X.CongruenceKernelIndex PhiModuleTheory.X.CongruenceQuotientCharacter
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem kap_sum {α : Type} (s : Finset α) (f : α → ℤ_[p]) (t : ℕ) :
    kap t (∑ x ∈ s, f x) = ∏ x ∈ s, kap t (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kap_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, kap_add, ih]

theorem kap_prim (N : ℕ) {u : ℤ_[p]} (hu : IsUnit u) : IsPrimitiveRoot (kap (N + 1) u) (p ^ (N + 1)) := by
  have hnot : ¬ kap (N + 1) u ^ p ^ N = 1 := fun k => by
    rw [← kap_nsmul, kap_one_iff] at k
    push_cast at k
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero N padicInt_prime_ne_zero₃)] at k
    exact PadicInt.prime_p.not_unit (isUnit_of_dvd_unit k hu)
  rw [← orderOf_eq_prime_pow hnot (kap_ppow (N + 1) u)]
  exact IsPrimitiveRoot.orderOf _

theorem matrixLinearForm_single (a b : ι) (x : Matrix ι ι ℤ_[p]) : lf (Matrix.single a b 1) x = x a b := by
  rw [lf, Finset.sum_eq_single a (fun y _ hy => Finset.sum_eq_zero fun z _ => by simp [Matrix.single_apply, Ne.symm hy]) (by simp),
    Finset.sum_eq_single b (fun y _ hy => by simp [Matrix.single_apply, Ne.symm hy]) (by simp)]
  simp

theorem char_L (f : Multiplicative (Matrix ι ι (ZMod p)) →* ℂˣ) :
    ∃ L : Matrix ι ι ℤ_[p], ∀ X : Matrix ι ι ℤ_[p],
      f (Multiplicative.ofAdd (red X)) = kap 1 (lf L X) := by
  have hc : ∀ a b, ∃ c : ℤ_[p], f (Multiplicative.ofAdd (Matrix.single a b 1)) = kap 1 c := fun a b => by
    have h1 : f (Multiplicative.ofAdd (Matrix.single a b 1)) ^ p = 1 := by
      rw [← map_pow, ← ofAdd_nsmul]
      have : p • (Matrix.single a b 1 : Matrix ι ι (ZMod p)) = 0 := by
        ext x y
        simp [Matrix.smul_apply]
      rw [this]; exact map_one f
    have h2 := (IsPrimitiveRoot.coe_units_iff.2 (by simpa using kap_prim (p := p) 0 isUnit_one) :
      IsPrimitiveRoot ((kap (p := p) 1 1 : ℂˣ) : ℂ) p)
    have h3 : ((f (Multiplicative.ofAdd (Matrix.single a b 1)) : ℂˣ) : ℂ) ^ p = 1 := by
      rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
    have hp0 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    obtain ⟨i, -, hi⟩ := h2.eq_pow_of_pow_eq_one h3
    refine ⟨(i : ℤ_[p]), ?_⟩
    apply Units.ext
    rw [← hi, ← Units.val_pow_eq_pow_val, ← kap_nsmul, mul_one]
  choose c hc using hc
  refine ⟨Matrix.of c, fun X => ?_⟩
  have e : red X = ∑ a, ∑ b, (PadicInt.toZMod (X a b)).val • (Matrix.single a b 1 : Matrix ι ι (ZMod p)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (red X)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_single, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rfl
  rw [e, ofAdd_sum, map_prod, lf, kap_sum]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [ofAdd_sum, map_prod, kap_sum]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [ofAdd_nsmul, map_pow, hc, ← kap_nsmul]
  refine kap_congr ?_
  have h2 : X a b - ((PadicInt.toZMod (X a b)).val : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h2
  obtain ⟨d, hd⟩ := h2
  refine ⟨-(c a b) * d, ?_⟩
  simp only [Matrix.of_apply, pow_one]
  have : X a b = ((PadicInt.toZMod (X a b)).val : ℤ_[p]) + p * d := by rw [← hd]; ring
  generalize ((PadicInt.toZMod (X a b)).val : ℤ_[p]) = n at *
  rw [this]; ring

variable {H : Subgroup (Γ p)} {R : Γ p → Matrix ι ι ℤ_[p]}

theorem psi_eq (h : IsIntegralRepCongruentOne H R) {T j : ℕ} (hj : 1 ≤ j) (L : Matrix ι ι ℤ_[p]) (g : inertiaCongruenceFiltration h T j) :
    psi h T j (j + 1) L (by omega) g = kap 1 (lf L (Xq j (R g.1 - 1))) := by
  rw [psi_apply]
  nth_rw 1 [eq_pow_smul_Xq (Dv_sub_one_of_mem_gG h g.2)]
  rw [matrixLinearForm_smul, addChar_add_level_prime_pow_mul]

theorem dual_ex (h : IsIntegralRepCongruentOne H R) {T j : ℕ} (hj : 1 ≤ j) (hT : j + 1 ≤ T) :
    ∃ X : Finset (inertiaCongruenceFiltration h T j →* ℂˣ), IsDual (inertiaCongruenceFiltration h T (j + 1)) (inertiaCongruenceFiltration h T j) X ∧
      ∀ χ ∈ X, ∃ L, χ = psi h T j (j + 1) L (by omega) := by
  classical
  let φ := ph h T j hj
  let V := φ.range
  have hex : ∀ (A : Type) [CommGroup A] [Finite A], HasEnoughRootsOfUnity ℂ (Monoid.exponent A) := fun A _ _ => by
    haveI : NeZero (Monoid.exponent A) := ⟨Monoid.exponent_ne_zero_of_finite⟩
    infer_instance
  haveI := hex V
  haveI := hex (Multiplicative (Matrix ι ι (ZMod p)))
  obtain ⟨E⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity V ℂ
  haveI : Finite (V →* ℂˣ) := Finite.of_equiv V E.symm.toEquiv
  haveI := Fintype.ofFinite (V →* ℂˣ)
  let f : (V →* ℂˣ) → (inertiaCongruenceFiltration h T j →* ℂˣ) := fun ξ => ξ.comp φ.rangeRestrict
  have finj : Function.Injective f := fun a b e =>
    (MonoidHom.cancel_right φ.rangeRestrict_surjective).1 e
  refine ⟨Finset.univ.image f, ⟨fun χ => ?_, ?_⟩, ?_⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨ξ, -, rfl⟩ g hg
      have : φ.rangeRestrict g = 1 := Subtype.ext ((gradedPieceHom_eq_one_iff h hj g).2 hg)
      show ξ (φ.rangeRestrict g) = 1
      rw [this, map_one]
    · intro hχ
      have hk : φ.rangeRestrict.ker ≤ χ.ker := fun g hg => by
        have : φ g = 1 := congrArg Subtype.val hg
        exact hχ g ((gradedPieceHom_eq_one_iff h hj g).1 this)
      refine ⟨φ.rangeRestrict.liftOfRightInverse _ (Function.rightInverse_surjInv φ.rangeRestrict_surjective) ⟨χ, hk⟩, Finset.mem_univ _, ?_⟩
      exact MonoidHom.liftOfRightInverse_comp _ _ _ _
  · rw [Finset.card_image_of_injective _ finj, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_congr E.toEquiv, Subgroup.relIndex, ← ker_gradedPieceHom h hj, Subgroup.index_ker]
  · intro χ hχ
    obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 hχ
    obtain ⟨f', hf⟩ := MonoidHom.domRestrict_surjective ℂ V ξ
    obtain ⟨L, hL⟩ := char_L f'
    refine ⟨L, ?_⟩
    refine MonoidHom.ext fun g => ?_
    show ξ (φ.rangeRestrict g) = _
    rw [psi_eq h hj, ← hL, ← hf]; rfl

theorem ex_L (h : IsIntegralRepCongruentOne H R) {T j : ℕ} (hj : 1 ≤ j) (g : inertiaCongruenceFiltration h T j) (hg : g.1 ∉ inertiaCongruenceFiltration h T (j + 1)) :
    ∃ L, psi h T j (j + 1) L (by omega) g ≠ 1 := by
  by_contra hc'
  have hc : ∀ L, psi h T j (j + 1) L (by omega) g = 1 := fun L => by_contra fun k => hc' ⟨L, k⟩
  refine hg ⟨g.2.1, g.2.2.1, ?_⟩
  have : ∀ a b, (p : ℤ_[p]) ^ (j + 1) ∣ (R g.1 - 1) a b := fun a b => by
    have := hc (Matrix.single a b 1)
    rw [psi_apply, kap_one_iff] at this
    rwa [matrixLinearForm_single] at this
  choose c hc using this
  exact ⟨Matrix.of c, by ext a b; simpa using hc a b⟩

end
end PhiModuleTheory.X.DualCharacterExistence
end
section

open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PhiModuleTheory.X.HomArithmeticBounds
open PadicHodge PhiModuleTheory.X.CongruenceKernelIndex PhiModuleTheory.X.CongruenceQuotientCharacter PhiModuleTheory.X.DualCharacterExistence
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem hom_zero {G : Subgroup (Γ p)} (ψ : G →* ℂˣ) : ψ ^ 0 = 1 :=
  MonoidHom.ext fun g => by simp [MonoidHom.pow_apply]
theorem hom_succ {G : Subgroup (Γ p)} (ψ : G →* ℂˣ) (n : ℕ) : ψ ^ (n + 1) = ψ ^ n * ψ :=
  MonoidHom.ext fun g => by simp [MonoidHom.pow_apply, MonoidHom.mul_apply, pow_succ]
theorem hom_can {G : Subgroup (Γ p)} (ψ χ : G →* ℂˣ) : ψ * χ * χ⁻¹ = ψ :=
  MonoidHom.ext fun g => by simp [MonoidHom.mul_apply, MonoidHom.inv_apply]

theorem isOpen_ker_one_character {G : Subgroup (Γ p)} (hG : IsOpen (G : Set (Γ p))) : OpK (1 : G →* ℂˣ) :=
  ⟨G, hG, le_rfl, fun _ _ => rfl⟩
theorem isOpen_ker_mul_character {G : Subgroup (Γ p)} {ψ χ : G →* ℂˣ} (a : OpK ψ) (b : OpK χ) : OpK (ψ * χ) := by
  obtain ⟨U, h1, h2, h3⟩ := a
  obtain ⟨V, k1, k2, k3⟩ := b
  refine ⟨U ⊓ V, IsOpen.inter h1 k1, inf_le_left.trans h2, fun g hg => ?_⟩
  rw [MonoidHom.mul_apply, h3 g hg.1, k3 g hg.2, one_mul]
theorem hasOpenKernel_pow_of_isOpen {G : Subgroup (Γ p)} (hG : IsOpen (G : Set (Γ p))) {ψ : G →* ℂˣ} (a : OpK ψ) (n : ℕ) : OpK (ψ ^ n) := by
  induction n with
  | zero => rw [hom_zero]; exact isOpen_ker_one_character hG
  | succ n ih => rw [hom_succ]; exact isOpen_ker_mul_character ih a

variable {e : Subgroup (Γ p) → ℕ} {a : ∀ G : Subgroup (Γ p), (G →* ℂˣ) → ℕ}

theorem a_pow_le (ra : IsRam e a) {G : Subgroup (Γ p)} (hG : IsOpen (G : Set (Γ p))) {ψ : G →* ℂˣ}
    (h : OpK ψ) (n : ℕ) : a G (ψ ^ n) ≤ a G ψ := by
  induction n with
  | zero => rw [hom_zero, ra.one G hG]; exact Nat.zero_le _
  | succ n ih =>
    rw [hom_succ]
    exact (ra.mul G _ _ (hasOpenKernel_pow_of_isOpen hG h n) h).trans (max_le ih le_rfl)

theorem a_mul_eq (ra : IsRam e a) {G : Subgroup (Γ p)} {ψ χ : G →* ℂˣ} (hψ : OpK ψ) (hχ : OpK χ)
    (hl : a G χ < a G ψ) : a G (ψ * χ) = a G ψ := by
  refine le_antisymm ((ra.mul G _ _ hψ hχ).trans (max_le le_rfl hl.le)) ?_
  have hi : OpK χ⁻¹ := by
    obtain ⟨U, h1, h2, h3⟩ := hχ
    exact ⟨U, h1, h2, fun g hg => by simp [h3 g hg]⟩
  have h1 := ra.mul G _ _ (isOpen_ker_mul_character hψ hχ) hi
  rw [hom_can, ra.inv G χ hχ] at h1
  rcases le_max_iff.1 h1 with h2 | h2
  · exact h2
  · omega

theorem res_le (ra : IsRam e a) {G' G : Subgroup (Γ p)} (h : IsTotallyRamifiedOpenSubgroup G' G) {X : Finset (G →* ℂˣ)}
    (hX : IsDual G' G X) {ψ : G →* ℂˣ} (hψ : OpK ψ) {W : ℕ} (hW : ∀ χ ∈ X, a G χ ≤ W) (hl : W < a G ψ) :
    G'.relIndex G * a G ψ ≤ a G' (ψ.comp (Subgroup.inclusion h.2.1)) + (G'.relIndex G - 1) * W := by
  classical
  have hG : IsOpen (G : Set (Γ p)) := Subgroup.isOpen_mono h.2.1 h.1
  have hK : ∀ χ ∈ X, OpK χ := fun χ hχ =>
    ⟨G', h.1, h.2.1, fun g hg => (hX.1 χ).1 hχ g hg⟩
  have h1 : (1 : G →* ℂˣ) ∈ X := (hX.1 1).2 fun _ _ => rfl
  have h2 := ra.res G' G h X ψ hX hψ
  have h3 : ∑ χ ∈ X, a G (ψ * χ) = X.card * a G ψ := by
    rw [Finset.sum_congr rfl fun χ hχ => a_mul_eq ra hψ (hK χ hχ) ((hW χ hχ).trans_lt hl)]
    simp
  have h4 : ∑ χ ∈ X, a G χ ≤ (X.card - 1) * W := by
    rw [← Finset.add_sum_erase X _ h1, ra.one G hG, zero_add, ← Finset.card_erase_of_mem h1]
    exact (Finset.sum_le_card_nsmul _ _ W fun χ hχ => hW χ (Finset.mem_of_mem_erase hχ))
  rw [hX.2] at h3 h4
  omega

theorem ar1 {d A a' w w' e q : ℕ} (hmin : min (q * w) (w + e) + 1 ≤ A) (hq : 2 ≤ q) (hw : 1 ≤ w) (he : 1 ≤ e)
    (hF : (d + 1) * A ≤ a' + d * (w + 1)) (ha : a' ≤ w' + 1) : (d + 1) * min w e ≤ w' := by
  have h1 : w + min w e ≤ min (q * w) (w + e) := by
    refine le_min ?_ ?_
    · have : 2 * w ≤ q * w := Nat.mul_le_mul_right w hq
      have : min w e ≤ w := min_le_left _ _
      omega
    · have : min w e ≤ e := min_le_right _ _
      omega
  have h2 : w + min w e + 1 ≤ A := by omega
  have h3 := Nat.mul_le_mul_left (d + 1) h2
  generalize min w e = μ at *
  nlinarith

theorem ar2 {u u' e E s q : ℕ} (hmin : min (q * u) (u + e) + 1 ≤ u' + 1) (hq : 2 ≤ q)
    (h0 : s * e ≤ E * u) (hs : 1 ≤ s) (hE : 1 ≤ E) : (s + 1) * e ≤ E * u' := by
  have h1 : u + min u e ≤ u' := by
    have : u + min u e ≤ min (q * u) (u + e) := by
      refine le_min ?_ ?_
      · have : 2 * u ≤ q * u := Nat.mul_le_mul_right u hq
        have : min u e ≤ u := min_le_left _ _
        omega
      · have : min u e ≤ e := min_le_right _ _
        omega
    omega
  have h2 := Nat.mul_le_mul_left E h1
  have h3 : e ≤ E * min u e := by
    rcases le_total u e with h | h
    · rw [min_eq_left h]
      have : 1 * e ≤ s * e := Nat.mul_le_mul_right e hs
      omega
    · rw [min_eq_right h]
      exact Nat.le_mul_of_pos_left e hE
  nlinarith

end
end PhiModuleTheory.X.HomArithmeticBounds
end
section

open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PhiModuleTheory.X.ConductorGrowthStep
open PadicHodge PhiModuleTheory.X.CongruenceKernelIndex PhiModuleTheory.X.CongruenceQuotientCharacter PhiModuleTheory.X.DualCharacterExistence PhiModuleTheory.X.HomArithmeticBounds
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H : Subgroup (Γ p)} {R : Γ p → Matrix ι ι ℤ_[p]}
variable {e : Subgroup (Γ p) → ℕ} {a : ∀ G : Subgroup (Γ p), (G →* ℂˣ) → ℕ}

def IsMaximalConductor (h : IsIntegralRepCongruentOne H R) (a : ∀ G : Subgroup (Γ p), (G →* ℂˣ) → ℕ) (T j : ℕ) (hj : 1 ≤ j) (W : ℕ) : Prop :=
  (∃ L, a _ (psi h T j (j + 1) L (by omega)) = W) ∧ ∀ L, a _ (psi h T j (j + 1) L (by omega)) ≤ W

theorem ex_W (h : IsIntegralRepCongruentOne H R) (ra : IsRam e a) {T j : ℕ} (hj : 1 ≤ j) (hT : j + 1 ≤ T)
    (hne : ¬ inertiaCongruenceFiltration h T j ≤ inertiaCongruenceFiltration h T (j + 1)) : ∃ w, 1 ≤ w ∧ IsMaximalConductor h a T j hj (w + 1) := by
  classical
  obtain ⟨X, hX, hL⟩ := dual_ex h hj hT
  have h1 : (1 : inertiaCongruenceFiltration h T j →* ℂˣ) ∈ X := (hX.1 1).2 fun _ _ => rfl
  obtain ⟨χ, hχ, hmax⟩ := Finset.exists_max_image X (a _) ⟨1, h1⟩
  have hmem : ∀ L, psi h T j (j + 1) L (by omega) ∈ X := fun L =>
    (hX.1 _).2 fun g hg => psi_triv h g hg.2.2
  obtain ⟨L0, rfl⟩ := hL χ hχ
  obtain ⟨g, hg, hg'⟩ := SetLike.not_le_iff_exists.1 hne
  obtain ⟨L, hLg⟩ := ex_L h hj ⟨g, hg⟩ hg'
  have h2 : 2 ≤ a _ (psi h T j (j + 1) L (by omega)) := by
    refine ra.wild _ _ (j + 1) (isOpen_ker_psi h (by omega) hT) (psi_ppow h _) ?_
    exact exists_inertia_character_ne_one h (by omega) _ (fun g hg => psi_triv h g (hg.2.mono hT)) hLg
  have h3 := hmax _ (hmem L)
  refine ⟨a _ (psi h T j (j + 1) L0 (by omega)) - 1, by omega, ⟨L0, by omega⟩, fun L' => ?_⟩
  have := hmax _ (hmem L')
  omega

theorem step (h : IsIntegralRepCongruentOne H R) (ra : IsRam e a) {T j w w' : ℕ} (hj : 2 ≤ j) (hT : j + 2 ≤ T) (hw : 1 ≤ w)
    (h1 : IsMaximalConductor h a T j (by omega) (w + 1)) (h2 : IsMaximalConductor h a T (j + 1) (by omega) (w' + 1)) :
    (inertiaCongruenceFiltration h T (j + 1)).relIndex (inertiaCongruenceFiltration h T j) * min w (e (inertiaCongruenceFiltration h T j)) ≤ w' := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨⟨L, hL⟩, hmax⟩ := h1
  have hG := isOpen_gG h (T := T) (j := j) (by omega)
  have hpw : psi h T j (j + 2) L (by omega) ^ p = psi h T j (j + 1) L (by omega) := psi_pow h (t := j + 1) (by omega)
  have hK : OpK (psi h T j (j + 2) L (by omega)) := isOpen_ker_psi h (by omega) hT
  have h3 := ra.pow _ (psi h T j (j + 2) L (by omega)) w hK hw (by rw [hpw, hL])
  obtain ⟨X, hX, hXL⟩ := dual_ex h (j := j) (T := T) (by omega) (by omega)
  have hW : ∀ χ ∈ X, a _ χ ≤ w + 1 := fun χ hχ => by
    obtain ⟨L', rfl⟩ := hXL χ hχ
    exact hmax L'
  have he := ra.pos _ hG
  have hl : w + 1 < a _ (psi h T j (j + 2) L (by omega)) := by
    have : w + 1 ≤ min (p * w) (w + e (inertiaCongruenceFiltration h T j)) := by
      refine le_min ?_ (by omega)
      have : 2 * w ≤ p * w := Nat.mul_le_mul_right w hp
      omega
    omega
  have ht := isTotallyRamifiedOpenSubgroup_filtration h (T := T) (j := j) (k := j + 1) (by omega) (by omega)
  have h4 := res_le ra ht hX hK hW hl
  have h5 : a _ ((psi h T j (j + 2) L (by omega)).comp (Subgroup.inclusion ht.2.1)) ≤ w' + 1 := h2.2 L
  have hD : (inertiaCongruenceFiltration h T (j + 1)).relIndex (inertiaCongruenceFiltration h T j) ≠ 0 := by
    rw [← hX.2]; exact Finset.card_ne_zero.2 ⟨1, (hX.1 1).2 fun _ _ => rfl⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hD
  rw [hd] at h4 ⊢
  exact ar1 h3 hp hw he h4 h5

theorem big (h : IsIntegralRepCongruentOne H R) (ra : IsRam e a) {m0 T m N : ℕ} (hm0 : 2 ≤ m0)
    (hV : ∀ j, m0 ≤ j → InertiaImageGradedPiece R H j = InertiaImageGradedPiece R H m0) (hD : 2 ≤ Nat.card (InertiaImageGradedPiece R H m0)) (hm : m0 ≤ m) (hN : 1 ≤ N)
    (hNm : N ≤ m) (hT : m + N ≤ T) :
    ∃ (L : Matrix ι ι ℤ_[p]) (s : inertiaCongruenceFiltration h T m) (u : ℤ_[p]) (b : ℕ), IsUnit u ∧
      lf L (R s.1 - 1) = (p : ℤ_[p]) ^ m * u ∧ a _ (psi h T m (m + N) L (by omega)) = b + 1 ∧
      N * e (inertiaCongruenceFiltration h T m) ≤ e (inertiaCongruenceFiltration h T m0) * b := by
  have hp := (Fact.out : p.Prime).two_le
  have hrel : ∀ j, m0 ≤ j → j + 1 ≤ T → (inertiaCongruenceFiltration h T (j + 1)).relIndex (inertiaCongruenceFiltration h T j) = Nat.card (InertiaImageGradedPiece R H m0) := fun j h1 h2 => by
    rw [rel_card h (by omega) h2, hV j h1]
  have hne : ∀ j, m0 ≤ j → j + 1 ≤ T → ¬ inertiaCongruenceFiltration h T j ≤ inertiaCongruenceFiltration h T (j + 1) := fun j h1 h2 k => by
    have := hrel j h1 h2
    rw [Subgroup.relIndex_eq_one.2 k] at this
    omega
  have hE : 1 ≤ e (inertiaCongruenceFiltration h T m0) := ra.pos _ (isOpen_gG h (by omega))
  have chain : ∀ j, m0 ≤ j → j ≤ m → ∃ w, 1 ≤ w ∧ ∃ hj : 1 ≤ j, IsMaximalConductor h a T j hj (w + 1) ∧ e (inertiaCongruenceFiltration h T j) ≤ e (inertiaCongruenceFiltration h T m0) * w := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨w, h1, h2⟩ := ex_W h ra (j := m0) (T := T) (by omega) (by omega) (hne _ le_rfl (by omega))
      exact ⟨w, h1, by omega, h2, Nat.le_mul_of_pos_right _ h1⟩
    | succ j hj ih =>
      intro hjm
      obtain ⟨w, h1, hj1, h2, h3⟩ := ih (by omega)
      obtain ⟨w', k1, k2⟩ := ex_W h ra (j := j + 1) (T := T) (by omega) (by omega) (hne _ (by omega) (by omega))
      refine ⟨w', k1, by omega, k2, ?_⟩
      have h4 := step h ra (T := T) (j := j) (by omega) (by omega) h1 h2 k2
      have h5 := ra.tot _ _ (isTotallyRamifiedOpenSubgroup_filtration h (T := T) (j := j) (k := j + 1) (by omega) (by omega))
      rw [h5]
      have hej : 1 ≤ e (inertiaCongruenceFiltration h T j) := ra.pos _ (isOpen_gG h (by omega))
      have h6 : e (inertiaCongruenceFiltration h T j) ≤ e (inertiaCongruenceFiltration h T m0) * min w (e (inertiaCongruenceFiltration h T j)) := by
        rcases le_total w (e (inertiaCongruenceFiltration h T j)) with k | k
        · rwa [min_eq_left k]
        · rw [min_eq_right k]; exact Nat.le_mul_of_pos_left _ hE
      calc _ ≤ (inertiaCongruenceFiltration h T (j + 1)).relIndex (inertiaCongruenceFiltration h T j) * (e (inertiaCongruenceFiltration h T m0) * min w (e (inertiaCongruenceFiltration h T j))) := Nat.mul_le_mul_left _ h6
        _ = e (inertiaCongruenceFiltration h T m0) * ((inertiaCongruenceFiltration h T (j + 1)).relIndex (inertiaCongruenceFiltration h T j) * min w (e (inertiaCongruenceFiltration h T j))) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h4
  obtain ⟨w, hw, hm1, ⟨⟨L, hL⟩, hmax⟩, hem⟩ := chain m hm le_rfl
  have hGm := isOpen_gG h (T := T) (j := m) (by omega)
  have tower : ∀ s, 1 ≤ s → s ≤ N → ∃ b, 1 ≤ b ∧ ∃ ht : m + s ≤ 2 * m,
      a _ (psi h T m (m + s) L ht) = b + 1 ∧ s * e (inertiaCongruenceFiltration h T m) ≤ e (inertiaCongruenceFiltration h T m0) * b := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base =>
      intro _
      exact ⟨w, hw, by omega, hL, by simpa using hem⟩
    | succ s hs ih =>
      intro hsN
      obtain ⟨b, hb, ht, h1, h2⟩ := ih (by omega)
      have ht' : m + (s + 1) ≤ 2 * m := by omega
      have hpw : psi h T m (m + (s + 1)) L ht' ^ p = psi h T m (m + s) L ht := psi_pow h (t := m + s) ht'
      have h3 := ra.pow _ (psi h T m (m + (s + 1)) L ht') b (isOpen_ker_psi h (by omega) (by omega)) hb (by rw [hpw, h1])
      have he := ra.pos _ hGm
      have h4 : 2 ≤ min (p * b) (b + e (inertiaCongruenceFiltration h T m)) + 1 := by
        have : 1 ≤ min (p * b) (b + e (inertiaCongruenceFiltration h T m)) := by
          refine le_min ?_ (by omega)
          have : 2 * b ≤ p * b := Nat.mul_le_mul_right b hp
          omega
        omega
      obtain ⟨b', hb'⟩ : ∃ b', a _ (psi h T m (m + (s + 1)) L ht') = b' + 1 := ⟨_ - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      refine ⟨b', by omega, ht', hb', ?_⟩
      rw [hb'] at h3
      exact ar2 h3 hp h2 hs hE
  obtain ⟨b, -, ht, h1, h2⟩ := tower N hN le_rfl
  have hne1 : psi h T m (m + 1) L (by omega) ≠ 1 := fun k => by
    rw [k, ra.one _ hGm] at hL
    omega
  obtain ⟨s, hs⟩ : ∃ s, psi h T m (m + 1) L (by omega) s ≠ 1 := by
    by_contra hc
    exact hne1 (MonoidHom.ext fun g => by_contra fun k => hc ⟨g, k⟩)
  refine ⟨L, s, lf L (Xq m (R s.1 - 1)), b, ?_, ?_, h1, h2⟩
  · rw [psi_eq h (by omega), Ne, kap_one_iff] at hs
    by_contra hu
    refine hs ?_
    have : lf L (Xq m (R s.1 - 1)) ∈ IsLocalRing.maximalIdeal ℤ_[p] := hu
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
    simpa using this
  · nth_rw 1 [eq_pow_smul_Xq (Dv_sub_one_of_mem_gG h s.2)]
    rw [matrixLinearForm_smul]

end
end PhiModuleTheory.X.ConductorGrowthStep
end
section

open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PhiModuleTheory.X.KernelConductorSum
open PadicHodge PhiModuleTheory.X.CongruenceKernelIndex PhiModuleTheory.X.CongruenceQuotientCharacter PhiModuleTheory.X.DualCharacterExistence PhiModuleTheory.X.HomArithmeticBounds PhiModuleTheory.X.ConductorGrowthStep
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem ex_pow {ζ x : ℂˣ} {n : ℕ} (hn : 0 < n) (hz : IsPrimitiveRoot ζ n) (hx : x ^ n = 1) :
    ∃ k < n, ζ ^ k = x := by
  have h2 : IsPrimitiveRoot (ζ : ℂ) n := IsPrimitiveRoot.coe_units_iff.2 hz
  have h3 : (x : ℂ) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hx, Units.val_one]
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, hi, e⟩ := h2.eq_pow_of_pow_eq_one h3
  exact ⟨i, hi, Units.ext (by rw [Units.val_pow_eq_pow_val, e])⟩

def characterKernelSubgroup {G : Subgroup (Γ p)} (ψ : G →* ℂˣ) : Subgroup (Γ p) := ψ.ker.map G.subtype

section
variable {G : Subgroup (Γ p)} {ψ : G →* ℂˣ}

theorem mem_characterKernelSubgroup (g : G) : g.1 ∈ characterKernelSubgroup ψ ↔ ψ g = 1 := by
  constructor
  · rintro ⟨x, hx, e⟩
    have : x = g := Subtype.ext e
    rw [← this]; exact hx
  · intro h; exact ⟨g, h, rfl⟩

theorem characterKernelSubgroup_le : characterKernelSubgroup ψ ≤ G := by
  rintro _ ⟨x, -, rfl⟩; exact x.2

theorem rel_ker : (characterKernelSubgroup ψ).relIndex G = Nat.card ψ.range := by
  have : (characterKernelSubgroup ψ).subgroupOf G = ψ.ker := by
    ext g; rw [Subgroup.mem_subgroupOf, mem_characterKernelSubgroup, MonoidHom.mem_ker]
  rw [Subgroup.relIndex, this, Subgroup.index_ker]

variable {s : G} {n : ℕ}

theorem dec (hn : 0 < n) (hz : IsPrimitiveRoot (ψ s) n) (hall : ∀ g, ψ g ^ n = 1) (g : G) :
    ∃ k < n, ψ g = ψ s ^ k ∧ (s ^ k)⁻¹ * g ∈ ψ.ker := by
  obtain ⟨k, hk, e⟩ := ex_pow hn hz (hall g)
  refine ⟨k, hk, e.symm, ?_⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, e, inv_mul_cancel]

theorem rel_cyc (hn : 0 < n) (hz : IsPrimitiveRoot (ψ s) n) (hall : ∀ g, ψ g ^ n = 1) :
    (characterKernelSubgroup ψ).relIndex G = n := by
  have : ψ.range = Subgroup.zpowers (ψ s) := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨k, -, e, -⟩ := dec hn hz hall g
      rw [e]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
    · rintro ⟨k, rfl⟩
      exact ⟨s ^ k, by simp⟩
  rw [rel_ker, this, Nat.card_zpowers, ← hz.eq_orderOf]

def CharacterPowerFinset (ψ : G →* ℂˣ) (n : ℕ) : Finset (G →* ℂˣ) :=
  open Classical in (Finset.range n).image fun k => ψ ^ k

theorem injOn_character_pow_range (hz : IsPrimitiveRoot (ψ s) n) :
    Set.InjOn (fun k => ψ ^ k) (Finset.range n : Set ℕ) := by
  intro k hk l hl e
  have := congrArg (fun f : G →* ℂˣ => f s) e
  simp only [MonoidHom.pow_apply] at this
  exact hz.pow_inj (by simpa using hk) (by simpa using hl) this

theorem sum_Xc_eq_sum_range (hz : IsPrimitiveRoot (ψ s) n) (f : (G →* ℂˣ) → ℕ) :
    ∑ χ ∈ CharacterPowerFinset ψ n, f χ = ∑ k ∈ Finset.range n, f (ψ ^ k) := by
  classical
  rw [CharacterPowerFinset, Finset.sum_image (injOn_character_pow_range hz)]

theorem dual_cyc (hn : 0 < n) (hz : IsPrimitiveRoot (ψ s) n) (hall : ∀ g, ψ g ^ n = 1) :
    IsDual (characterKernelSubgroup ψ) G (CharacterPowerFinset ψ n) := by
  classical
  refine ⟨fun χ => ?_, ?_⟩
  · rw [CharacterPowerFinset, Finset.mem_image]
    constructor
    · rintro ⟨k, -, rfl⟩ g hg
      rw [MonoidHom.pow_apply, (mem_characterKernelSubgroup g).1 hg, one_pow]
    · intro hχ
      have h1 : χ s ^ n = 1 := by
        rw [← map_pow]
        exact hχ _ ((mem_characterKernelSubgroup _).2 (by rw [map_pow, hz.pow_eq_one]))
      obtain ⟨k, hk, e⟩ := ex_pow hn hz h1
      refine ⟨k, Finset.mem_range.2 hk, MonoidHom.ext fun g => ?_⟩
      obtain ⟨j, -, e1, e2⟩ := dec hn hz hall g
      have h2 : χ ((s ^ j)⁻¹ * g) = 1 := hχ _ ((mem_characterKernelSubgroup _).2 e2)
      rw [map_mul, map_inv, map_pow, inv_mul_eq_one] at h2
      rw [MonoidHom.pow_apply, e1, ← h2, ← e, ← pow_mul, ← pow_mul, mul_comm]
  · rw [rel_cyc hn hz hall, CharacterPowerFinset, Finset.card_image_of_injOn (injOn_character_pow_range hz), Finset.card_range]

def elementPowerFinset (s : G) (n : ℕ) : Finset (Γ p) :=
  open Classical in (Finset.range n).image fun k => ((s ^ k : G) : Γ p)

theorem mem_of_mem_elementPowerFinset {g : Γ p} (h : g ∈ elementPowerFinset s n) : g ∈ G := by
  classical
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
  exact (s ^ k).2

theorem existsUnique_mem_trv_inv_mul_mem_kerG (hn : 0 < n) (hz : IsPrimitiveRoot (ψ s) n) (hall : ∀ g, ψ g ^ n = 1) :
    ∀ g ∈ G, ∃! x, x ∈ elementPowerFinset s n ∧ x⁻¹ * g ∈ characterKernelSubgroup ψ := by
  classical
  intro g hg
  obtain ⟨k, hk, e, e2⟩ := dec hn hz hall ⟨g, hg⟩
  refine ⟨(s ^ k : G), ⟨Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩, ?_⟩, ?_⟩
  · exact (mem_characterKernelSubgroup (ψ := ψ) ((s ^ k)⁻¹ * ⟨g, hg⟩)).2 (MonoidHom.mem_ker.1 e2)
  · rintro x ⟨hx, hx2⟩
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
    have h3 : ψ ((s ^ l)⁻¹ * ⟨g, hg⟩) = 1 := (mem_characterKernelSubgroup _).1 hx2
    rw [map_mul, map_inv, map_pow, inv_mul_eq_one, e] at h3
    rw [hz.pow_inj (Finset.mem_range.1 hl) hk h3]

theorem sum_elementPowerFinset {A : Type} [AddCommMonoid A] (hz : IsPrimitiveRoot (ψ s) n) (f : Γ p → A) :
    ∑ g ∈ elementPowerFinset s n, f g = ∑ k ∈ Finset.range n, f ((s ^ k : G) : Γ p) := by
  classical
  rw [elementPowerFinset, Finset.sum_image]
  intro k hk l hl e
  have : s ^ k = s ^ l := Subtype.ext e
  have h2 := congrArg ψ this
  rw [map_pow, map_pow] at h2
  exact hz.pow_inj (by simpa using hk) (by simpa using hl) h2
end

variable {e : Subgroup (Γ p) → ℕ} {a : ∀ G : Subgroup (Γ p), (G →* ℂˣ) → ℕ}

theorem a_cop (ra : IsRam e a) {G : Subgroup (Γ p)} (hG : IsOpen (G : Set (Γ p))) {ψ : G →* ℂˣ}
    (hK : OpK ψ) {n k : ℕ} (hn : 1 < n) (hall : ∀ g, ψ g ^ n = 1) (hk : n.Coprime k) :
    a G ψ ≤ a G (ψ ^ k) := by
  obtain ⟨l, hl⟩ := Nat.exists_mul_mod_eq_one_of_coprime hk.symm hn
  have : (ψ ^ k) ^ l = ψ := MonoidHom.ext fun g => by
    simp only [MonoidHom.pow_apply]
    rw [← pow_mul, pow_eq_pow_mod _ (hall g), hl.2, pow_one]
  calc a G ψ = a G ((ψ ^ k) ^ l) := by rw [this]
    _ ≤ _ := a_pow_le ra hG (hasOpenKernel_pow_of_isOpen hG hK k) l

theorem sum_low (ra : IsRam e a) {G : Subgroup (Γ p)} (hG : IsOpen (G : Set (Γ p))) {ψ : G →* ℂˣ}
    (hK : OpK ψ) {n : ℕ} (hn : 1 < n) (hall : ∀ g, ψ g ^ n = 1) :
    n.totient * a G ψ ≤ ∑ k ∈ Finset.range n, a G (ψ ^ k) := by
  classical
  rw [Nat.totient_eq_card_coprime]
  calc _ = ∑ k ∈ (Finset.range n).filter n.Coprime, a G ψ := by simp
    _ ≤ ∑ k ∈ (Finset.range n).filter n.Coprime, a G (ψ ^ k) :=
      Finset.sum_le_sum fun k hk => a_cop ra hG hK hn hall (Finset.mem_filter.1 hk).2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem tot_two {N : ℕ} (hN : 1 ≤ N) : p ^ N ≤ 2 * (p ^ N).totient := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Nat.totient_prime_pow_succ hp, pow_succ]
  have := hp.two_le
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show q + 2 - 1 = q + 1 by omega]
  nlinarith [Nat.zero_le ((q + 2) ^ M), Nat.zero_le (q * (q + 2) ^ M)]

end
end PhiModuleTheory.X.KernelConductorSum
end
