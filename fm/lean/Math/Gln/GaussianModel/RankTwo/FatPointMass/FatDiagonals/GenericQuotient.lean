import Gln.GaussianModel.RankTwo.Multipliers.Tails.NearlyGenericPoints

noncomputable section
namespace RankTwoForms.Tails.Pt
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {N A M B C Z Z' a b : Ω.Sub Unit} {S T : Set Site} {ε δ μ : ℝ} {X : Sys Ω} (p : Pt k F)

def Tight : Prop := ∀ ⦃N⦄, k N → ∀ A, p.value N A ≤ p.part ⊓ N

structure Holds (S : Set Site) (Z : Ω.Sub Unit) : Prop where
  countable : S.Countable
  on : On (p.sites ∪ S) Z
  mem : F Z
  le : Z ≤ p.part

def Preserves (ε : ℝ) (S : Set Site) (Z : Ω.Sub Unit) (X : Sys Ω) : Prop := ∀ ⦃M B b⦄, sys M B = X → Basis k b M B →
  On (p.sites ∪ S)ᶜ M → On (p.sites ∪ S)ᶜ B → On (p.sites ∪ S)ᶜ b → exc (Z ⊓ M) (p.value M B ⊔ Z ⊓ b) ≤ ε * (p.mass * exc M B)

variable {p}

theorem Holds.sup (h : p.Holds S Z) (h' : p.Holds T Z') : p.Holds (S ∪ T) (Z ⊔ Z') :=
  ⟨h.1.union h'.1, by sites [h.on, h'.on], Class.sup _ h.mem h'.mem, sup_le h.le h'.le⟩

theorem Preserves.mono (h : p.Preserves ε S Z X) (l : ε ≤ δ) : p.Preserves δ S Z X := fun _ _ _ e t m o o' =>
  (h e t m o o').trans (mul_le_mul_of_nonneg_right l (mul_nonneg p.mass_pos.le (exc_nonneg ..)))

theorem Preserves.sup (h : p.Preserves ε S Z X) (h' : p.Preserves δ T Z' X) (z : p.Holds S Z) (z' : p.Holds T Z') :
    p.Preserves (ε + δ) (S ∪ T) (Z ⊔ Z') X := fun M B b e t _ _ _ => by
  have := z.on; have := z'.on
  rw [Indep.sup_inf (by sites) (by sites), add_mul]
  refine (excess_sup_le₂ ..).trans (add_le_add (.trans ?_ (h e t (by sites) (by sites) (by sites))) (.trans ?_ (h' e t (by sites) (by sites) (by sites)))) <;>
    exact excess_mono₃ le_rfl (by order)

theorem Holds.copy (h : p.Holds S Z) {g : Perm Site} (f : ∀ s ∈ p.sites, g s = s) : p.Holds (g '' S) (perm g Z) :=
  ⟨h.1.image g, by simpa [Set.image_union, Set.EqOn.image_eq_self f] using On.image h.on g, F.perm_mem g h.mem, On.fixed p.on_part f ▸ (perm g).mono h.le⟩

theorem Preserves.copy (h : p.Preserves ε S Z X) (x : X.Over k F) {g : Perm Site} (f : ∀ s ∈ p.sites, g s = s) : p.Preserves ε (g '' S) (perm g Z) X := by
  have onto (M : Ω.Sub Unit) : ∃ X, perm g X = M := ⟨perm g⁻¹ M, by simp⟩
  have off {M : Ω.Sub Unit} (o : On (p.sites ∪ g '' S)ᶜ (perm g M)) : On (p.sites ∪ S)ᶜ M := by
    rw [← Set.EqOn.image_eq_self f] at o; simpa using on_perm.1 o
  intro M B b
  obtain ⟨⟨M, rfl⟩, ⟨B, rfl⟩, b, rfl⟩ := And.intro (onto M) (And.intro (onto B) (onto b))
  rintro rfl t m o o'
  rw [sys_perm] at x h
  simpa [p.value_perm (Sys.over_sys.1 x).1 (Sys.over_sys.1 x).2.1 f] using
    (excess_perm₂ g ..).trans_le (h rfl (by simpa using t.perm g⁻¹) (off m) (off o) (off o'))

theorem Gen.nonneg (h : p.Gen ε X) : 0 ≤ ε := by
  obtain ⟨N, A, S, -, _, _, _, rfl⟩ := X.exists_off p.countable
  exact nonneg_of_mul_nonneg_left (by linarith [h.bounds h.source le_rfl]) (mul_pos p.mass_pos h.pos)

theorem Gen.weaken (h : p.Gen ε X) (l : ε ≤ δ) : p.Gen δ X :=
  ⟨h.1, fun e n a o c le => (h.2 e n a o c le).trans (mul_le_mul_of_nonneg_right l (mul_nonneg p.mass_pos.le (exc_nonneg ..)))⟩

theorem Gen.spans (h : p.Gen ε (sys N A)) (c : k C) (m : k a) (l : C ≤ N) (l' : a ≤ N) (s : C ≤ A ⊔ a) (n : On p.sitesᶜ N := by apart)
    (oA : On p.sitesᶜ A := by apart) (o : On p.sitesᶜ C := by apart) (o' : On p.sitesᶜ a := by apart) :
    exc (p.part ⊓ C) (p.value N A ⊔ p.part ⊓ a) ≤ 2 * ε * (p.mass * exc N A) := by
  simpa [excess_eq_zero₂.2 s] using h.excess_le_of_constant_le c m l l'

theorem Gen.injective {E} (h : p.Gen ε (sys M B)) (one : p.Gen ε 1) (z : p.Holds S Z) (t : Triv k a M B) (l : E ≤ p.part) (e : On (p.sites ∪ S) E := by apart)
    (m : On (p.sites ∪ S)ᶜ M := by apart) (o : On (p.sites ∪ S)ᶜ B := by apart) (o' : On (p.sites ∪ S)ᶜ a := by apart) :
    rk a * exc E (p.value ⊤ ⊥ ⊔ Z) ≤ exc (E ⊓ a) (p.value M B ⊔ Z ⊓ a) + 2 * ε * (p.mass * exc M B) := by
  let q : Pt k F := { p with
    sites := p.sites ∪ S, countable := p.countable.union z.1, on_part := On.inl p.on_part
    on_value _ _ := by apart
    value_perm u v h := p.value_perm u v fun s i => h s (.inl i)
    value_mono u v u' v' _ _ := p.value_mono u v u' v' (by sites) (by sites)
    value_const u v q _ := p.value_const u v q (by sites) }
  have gen {X} (h : p.Gen ε X) : q.Gen ε X := ⟨h.1, fun e (_ : On (p.sites ∪ S)ᶜ _) (_ : On (p.sites ∪ S)ᶜ _) (_ : On (p.sites ∪ S)ᶜ _) =>
    h.2 e (by sites) (by sites) (by sites)⟩
  exact (gen one).inj_one (gen h) t l z.le e z.on m o o'

@[simps] def Holds.divide (z : p.Holds S Z) (pos : 0 < μ) : Pt k F :=
  haveI := z.on
  { p with
    sites := p.sites ∪ S, countable := p.countable.union z.1, mass := μ * p.mass, mass_pos := mul_pos pos p.mass_pos
    value N A := p.value N A ⊔ Z ⊓ N
    on_part := by apart
    value_mem _ _ := by have := z.mem; member p
    on_value _ _ := by apart
    value_perm u v h := by simp [p.value_perm u v fun s i => h s (.inl i), On.fixed z.on h]
    value_mono u v u' v' _ _ l l' := sup_le_sup (p.value_mono u v u' v' (by apart) (by apart) l l') (inf_le_inf_left _ l)
    value_const {M B Q} u v q _ i j := by
      rw [Indep.sup_inf (by apart) (by apart), inf_assoc]
      exact sup_le_sup_right (p.value_const u v q (by apart) i j) _ }

theorem Tight.divide (t : p.Tight) (z : p.Holds S Z) (pos : 0 < μ) : (z.divide pos).Tight := fun _ n A => sup_le (t n A) (inf_le_inf_right _ z.le)

theorem Gen.divide (h : p.Gen ε X) (one : p.Gen ε 1) (z : p.Holds S Z) (s : p.Preserves ε S Z X) (pos : 0 < μ)
    (rank : |exc p.part (p.value ⊤ ⊥ ⊔ Z) - μ * p.mass| ≤ ε * p.mass) : (z.divide pos).Gen (4 * ε / μ) X := by
  refine ⟨h.1, ?_⟩
  rintro M B C rfl _ _ _ c l
  simp only [Holds.divide_sites, Holds.divide_part, Holds.divide_value, Holds.divide_mass] at *
  have := z.on
  obtain ⟨a, t, _⟩ := p.exists_basis c h.kernel (p.countable.union z.1)
  obtain ⟨a', b, -, r, _⟩ := p.exists_basis_ge ⟨t.mem, t.le.trans l, t.eq⟩ h.source h.kernel (p.countable.union z.1)
  have up {a} (l : a ≤ M) (o : On (p.sites ∪ S)ᶜ a) : exc (p.part ⊓ a) (p.value M B ⊔ Z ⊓ M) ≤ rk a * exc p.part (p.value ⊤ ⊥ ⊔ Z) := by
    refine excess_tensor_le (by apart) (by apart) le_rfl ?_
    rw [Indep.sup_inf (by apart) (by apart)]
    exact sup_le_sup (p.value_one_le h.source h.kernel l) (inf_le_inf_left _ l)
  have u := up (t.le.trans l) ‹_›
  have u' := up (le_sup_right.trans b.le) ‹_›
  have inj := h.injective one z b.toTriv le_rfl
  have stable := s rfl b ‹_› ‹_› (by apart)
  have span := (excess_mono₃ le_rfl (sup_le_sup_right (le_sup_left (b := Z ⊓ M)) _)).trans (h.spans c t.mem l (t.le.trans l) t.span)
  have hi := excess_le_excess_sup_add₂ (p.part ⊓ C) (p.part ⊓ a) (p.value M B ⊔ Z ⊓ M)
  have lo := excess_le_excess_sup_add₂ (p.part ⊓ (a ⊔ a')) (Z ⊓ M) (p.value M B ⊔ Z ⊓ (a ⊔ a'))
  have sum := excess_sup_le₂ (p.part ⊓ a) (p.part ⊓ a') (p.value M B ⊔ Z ⊓ M)
  have le := excess_mono₃ (inf_le_inf_left p.part t.le) (le_refl (p.value M B ⊔ Z ⊓ M))
  rw [← Indep.inf_sup (by apart) (by apart)] at sum
  rw [sup_assoc, sup_of_le_right (inf_le_inf_left Z b.le)] at lo
  rw [b.rk] at inj; rw [r] at u'; rw [t.rk] at u u'
  have := mul_le_mul rank (excess_mono₃ l (le_refl B)) (exc_nonneg ..) ((abs_nonneg _).trans rank)
  rw [← abs_of_nonneg (exc_nonneg C B), ← abs_mul, abs_le] at this
  rw [show 4 * ε / μ * (μ * p.mass * exc M B) = 4 * ε * (p.mass * exc M B) by field_simp, abs_le]
  constructor <;> linarith

end RankTwoForms.Tails.Pt
