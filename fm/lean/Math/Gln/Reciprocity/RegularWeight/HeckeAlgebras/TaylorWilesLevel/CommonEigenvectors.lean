import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
section

noncomputable section
namespace FramedDeformation.RestrictPowEigenvectorSpan

theorem coe_pow_restrict {K V : Type} [Field K] [AddCommGroup V] [Module K V] (f : Module.End K V)
    (W : Submodule K V) (hW : ∀ w ∈ W, f w ∈ W) (c : K) (k : ℕ) (u : W) :
    ((((f.restrict hW) - c • 1) ^ k) u : V) = ((f - c • 1) ^ k) (u : V) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
    congr 1

theorem span_of_gen {K V σ : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : σ → Module.End K V) (hc : ∀ s t, f s * f t = f t * f s)
    (W : Submodule K V) (hW : ∀ s, ∀ w ∈ W, f s w ∈ W) (g : Module.End K V)
    (hg : ∀ χ : σ → K, ∀ v ∈ W, (∀ s, ∃ k : ℕ, ((f s - χ s • 1) ^ k) v = 0) →
      g v ∈ W ∧ ∀ s, f s (g v) = χ s • g v) :
    ∀ v ∈ W, g v ∈ Submodule.span K {w | w ∈ W ∧ ∃ χ : σ → K, ∀ s, f s w = χ s • w} := by
  let F : σ → Module.End K W := fun s => (f s).restrict (hW s)
  have hcF : Pairwise fun s t => Commute (F s) (F t) := by
    intro s t _
    ext u
    simp only [F, Module.End.mul_apply, LinearMap.restrict_apply]
    have := congrArg (fun h : Module.End K V => h (u : V)) (hc s t)
    simpa [Module.End.mul_apply] using this
  have top := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute F hcF
    (fun s => Module.End.iSup_maxGenEigenspace_eq_top _)
  intro v hv
  have hmem : (⟨v, hv⟩ : W) ∈ ⨆ χ : σ → K, ⨅ s, (F s).maxGenEigenspace (χ s) := by
    rw [top]; exact Submodule.mem_top
  suffices H : ∀ u : W, u ∈ (⨆ χ : σ → K, ⨅ s, (F s).maxGenEigenspace (χ s)) →
      g (u : V) ∈ Submodule.span K {w | w ∈ W ∧ ∃ χ : σ → K, ∀ s, f s w = χ s • w} from H _ hmem
  intro u hu
  induction hu using Submodule.iSup_induction' with
  | mem χ u hu =>
    have hk : ∀ s, ∃ k : ℕ, ((f s - χ s • 1) ^ k) (u : V) = 0 := by
      intro s
      have h1 := (Submodule.mem_iInf _).1 hu s
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 h1
      refine ⟨k, ?_⟩
      rw [← coe_pow_restrict (f s) W (hW s)]
      simp [F] at hk
      simp [hk]
    obtain ⟨h1, h2⟩ := hg χ u u.2 hk
    exact Submodule.subset_span ⟨h1, χ, h2⟩
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy

end FramedDeformation.RestrictPowEigenvectorSpan
end
end
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.CommonEigenvectorCharacter

theorem smulTop_iff (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (d : ℕ)
    (e : Module.Basis (Fin d) R M) (J : Ideal R) (x : M) :
    x ∈ J • (⊤ : Submodule R M) ↔ ∀ i, e.repr x i ∈ J := by
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx (fun r hr n _ i => ?_) (fun a b ha hb i => ?_)
    · simpa using J.mul_mem_right _ hr
    · simpa using J.add_mem (ha i) (hb i)
  · intro h
    rw [← e.sum_repr x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (h i) Submodule.mem_top

variable {K : Type} [Field K] {d : ℕ}

def eig (A : Matrix (Fin d) (Fin d) K) (μ : K) : Submodule K (Fin d → K) where
  carrier := {x | A *ᵥ x = μ • x}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.mulVec_add, ha, hb, smul_add]
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.mulVec_smul, hx, smul_comm]

theorem mem_eig {A : Matrix (Fin d) (Fin d) K} {μ : K} {x : Fin d → K} :
    x ∈ eig A μ ↔ A *ᵥ x = μ • x := Iff.rfl


variable {S : Type} [CommRing S]

def IsStableSubmodule₆ (ψ : S →+* Matrix (Fin d) (Fin d) K) (P : Submodule K (Fin d → K)) : Prop :=
  ∀ s, ∀ x ∈ P, ψ s *ᵥ x ∈ P

theorem stb_eig (ψ : S →+* Matrix (Fin d) (Fin d) K) (t : S) (μ : K) : IsStableSubmodule₆ ψ (eig (ψ t) μ) := by
  intro s x hx
  rw [mem_eig] at *
  rw [Matrix.mulVec_mulVec, ← map_mul, mul_comm, map_mul, ← Matrix.mulVec_mulVec, hx,
    Matrix.mulVec_smul]

theorem stb_inf₂ {ψ : S →+* Matrix (Fin d) (Fin d) K} {P Q : Submodule K (Fin d → K)}
    (hP : IsStableSubmodule₆ ψ P) (hQ : IsStableSubmodule₆ ψ Q) : IsStableSubmodule₆ ψ (P ⊓ Q) :=
  fun s x hx => ⟨hP s x hx.1, hQ s x hx.2⟩

theorem stb_iInf {ψ : S →+* Matrix (Fin d) (Fin d) K} {J : Type} {P : J → Submodule K (Fin d → K)}
    (hP : ∀ j, IsStableSubmodule₆ ψ (P j)) : IsStableSubmodule₆ ψ (⨅ j, P j) :=
  fun s x hx => Submodule.mem_iInf _ |>.2 fun j => hP j s x (Submodule.mem_iInf _ |>.1 hx j)

theorem exists_scalar [IsAlgClosed K] (ψ : S →+* Matrix (Fin d) (Fin d) K) (W : Submodule K (Fin d → K))
    (hW : W ≠ ⊥) (hs : IsStableSubmodule₆ ψ W) : ∃ P ≤ W, P ≠ ⊥ ∧ ∀ s, ∃ μ : K, ∀ x ∈ P, ψ s *ᵥ x = μ • x := by
  obtain ⟨P, ⟨hPW, hP0, hPs⟩, hmin⟩ := wellFounded_lt.has_min
    {P : Submodule K (Fin d → K) | P ≤ W ∧ P ≠ ⊥ ∧ IsStableSubmodule₆ ψ P} ⟨W, le_rfl, hW, hs⟩
  refine ⟨P, hPW, hP0, fun s => ?_⟩
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.2 hP0
  let f : Module.End K P := (Matrix.toLin' (ψ s)).restrict (fun x hx => hPs s x hx)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  refine ⟨μ, ?_⟩
  have hQ : P ⊓ eig (ψ s) μ = P := by
    by_contra hne
    refine hmin (P ⊓ eig (ψ s) μ) ⟨inf_le_left.trans hPW, ?_, stb_inf₂ hPs (stb_eig ψ s μ)⟩
      (lt_of_le_of_ne inf_le_left hne)
    rw [Submodule.ne_bot_iff]
    refine ⟨v, ⟨v.2, ?_⟩, fun h => hv.2 (Subtype.ext h)⟩
    have := congrArg Subtype.val hv.apply_eq_smul
    exact this
  intro x hx
  have hx' : x ∈ P ⊓ eig (ψ s) μ := by rw [hQ]; exact hx
  exact hx'.2

theorem charOf (K : Type) [Field K] [IsAlgClosed K] (S : Type) [CommRing S] (d : ℕ)
    (ψ : S →+* Matrix (Fin d) (Fin d) K) (J : Type) (t : J → S) (lam : J → K) (v : Fin d → K) (hv : v ≠ 0)
    (h : ∀ j, ψ (t j) *ᵥ v = lam j • v) :
    ∃ χ : S →+* K, (∀ j, χ (t j) = lam j) ∧ ∀ s (a : K), ψ s = Matrix.scalar (Fin d) a → χ s = a := by
  have hW : (⨅ j, eig (ψ (t j)) (lam j)) ≠ ⊥ :=
    (Submodule.ne_bot_iff _).2 ⟨v, Submodule.mem_iInf _ |>.2 fun j => h j, hv⟩
  obtain ⟨P, hPW, hP0, hμ⟩ := exists_scalar ψ _ hW (stb_iInf fun j => stb_eig ψ (t j) (lam j))
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hP0
  choose μ hμ using hμ
  have key : ∀ s, ψ s *ᵥ w = μ s • w := fun s => hμ s w hw
  have uniq : ∀ s (a : K), ψ s *ᵥ w = a • w → μ s = a := fun s a ha => by
    rw [key] at ha
    exact smul_left_injective K hw0 ha
  have h1 : μ 1 = 1 := uniq 1 1 (by simp)
  have h0 : μ 0 = 0 := uniq 0 0 (by simp)
  have hm : ∀ x y, μ (x * y) = μ x * μ y := fun x y => uniq _ _ (by
    rw [map_mul, ← Matrix.mulVec_mulVec, key, Matrix.mulVec_smul, key, smul_smul, mul_comm])
  have ha : ∀ x y, μ (x + y) = μ x + μ y := fun x y => uniq _ _ (by
    rw [map_add, Matrix.add_mulVec, key, key, add_smul])
  refine ⟨⟨⟨⟨μ, h1⟩, hm⟩, h0, ha⟩, fun j => ?_, fun s a hs => ?_⟩
  · exact uniq _ _ ((Submodule.mem_iInf _ |>.1 (hPW hw)) j)
  · exact uniq _ _ (by rw [hs]; ext i; simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply])

end FramedDeformation.CommonEigenvectorCharacter
end
end
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.EigenvalueOfCharacterExtension
variable {K : Type} [Field K] {S : Type} [CommRing S] {d : ℕ}

theorem eig_of_theta (Φ : S →+* Matrix (Fin d) (Fin d) K) (χ : S →+* K)
    (θ : Matrix (Fin d) (Fin d) K →ₗ[K] K) (hθ : ∀ s, θ (Φ s) = χ s) :
    ∃ v : Fin d → K, v ≠ 0 ∧ ∀ s, Φ s *ᵥ v = χ s • v := by
  classical
  have hcomm : ∀ a ∈ Set.range Φ, ∀ b ∈ Set.range Φ, a * b = b * a := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    rw [← map_mul, mul_comm, map_mul]
  let B : Subalgebra K (Matrix (Fin d) (Fin d) K) := Algebra.adjoin K (Set.range Φ)
  let _ : CommRing B := Algebra.adjoinCommRingOfComm K (fun a_ ha_ b_ hb_ _ => (hcomm) a_ ha_ b_ hb_)
  have hspan : ∀ x ∈ B, x ∈ Submodule.span K (Set.range Φ) := by
    intro x hx
    have hx' : x ∈ Subalgebra.toSubmodule B := hx
    rw [Algebra.adjoin_eq_span] at hx'
    have hcl : Submonoid.closure (Set.range Φ) = MonoidHom.mrange Φ := by
      rw [← MonoidHom.coe_mrange]; exact Submonoid.closure_eq _
    rw [hcl] at hx'
    simpa using hx'
  have hmul : ∀ x ∈ Submodule.span K (Set.range Φ), ∀ y ∈ Submodule.span K (Set.range Φ),
      θ (x * y) = θ x * θ y := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨s, rfl⟩ := ha
      intro y hy
      induction hy using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨t, rfl⟩ := hb
        rw [← map_mul, hθ, hθ, hθ, map_mul]
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
      | smul c a _ ha => rw [Matrix.mul_smul, map_smul, map_smul, ha, smul_eq_mul, smul_eq_mul]; ring
    | zero => intro y _; simp
    | add a b _ _ ha hb => intro y hy; rw [add_mul, map_add, map_add, ha y hy, hb y hy, add_mul]
    | smul c a _ ha => intro y hy; rw [Matrix.smul_mul, map_smul, map_smul, ha y hy, smul_eq_mul, smul_eq_mul]; ring
  have hone : θ 1 = 1 := by rw [← map_one Φ, hθ, map_one]
  let θB : B →+* K :=
    { toFun := fun b => θ b
      map_one' := hone
      map_mul' := fun a b => hmul a (hspan a a.2) b (hspan b b.2)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hsurj : Function.Surjective θB := fun c => ⟨algebraMap K B c, by
    show θ (algebraMap K (Matrix (Fin d) (Fin d) K) c) = c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hone, smul_eq_mul, mul_one]⟩
  have hmax : (RingHom.ker θB).IsMaximal := RingHom.ker_isMaximal_of_surjective θB hsurj
  have : IsArtinianRing B := IsArtinianRing.of_finite K B
  have hann : Module.annihilator B B = ⊥ := by
    ext x
    simp only [Module.mem_annihilator, Ideal.mem_bot]
    exact ⟨fun h => by simpa using h 1, fun h m => by simp [h]⟩
  have hmin : RingHom.ker θB ∈ (Module.annihilator B B).minimalPrimes := by
    rw [hann]
    refine ⟨⟨hmax.isPrime, bot_le⟩, fun q hq hqm => ?_⟩
    have := hq.1
    exact ((IsArtinianRing.isMaximal_of_isPrime q).eq_of_le hmax.ne_top hqm).ge
  have hass := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes (R := B) (M := B) hmin
  obtain ⟨_, x, hx⟩ := (isAssociatedPrime_iff).1 hass
  have hx0 : (x : Matrix (Fin d) (Fin d) K) ≠ 0 := by
    intro h0
    have h1 : (1 : B) ∈ RingHom.ker θB := by
      rw [hx, Submodule.mem_colon_singleton, one_smul, Submodule.mem_bot]
      exact Subtype.ext h0
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨w, hw⟩ : ∃ w, (x : Matrix (Fin d) (Fin d) K) *ᵥ w ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hx0
    ext i j
    have := congrFun (hc (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this
  refine ⟨(x : Matrix (Fin d) (Fin d) K) *ᵥ w, hw, fun s => ?_⟩
  have hyB : Φ s - χ s • (1 : Matrix (Fin d) (Fin d) K) ∈ B :=
    B.sub_mem (Algebra.subset_adjoin ⟨s, rfl⟩) (B.smul_mem B.one_mem _)
  have hy : (⟨_, hyB⟩ : B) ∈ RingHom.ker θB := by
    rw [RingHom.mem_ker]
    show θ (Φ s - χ s • 1) = 0
    rw [map_sub, map_smul, hone, hθ, smul_eq_mul, mul_one, sub_self]
  rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot] at hy
  have hy' : (Φ s - χ s • (1 : Matrix (Fin d) (Fin d) K)) * (x : Matrix (Fin d) (Fin d) K) = 0 :=
    congrArg Subtype.val hy
  have h3 := congrArg (fun M => M *ᵥ w) hy'
  simp only [Matrix.zero_mulVec] at h3
  rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h3
  exact sub_eq_zero.1 h3

end FramedDeformation.EigenvalueOfCharacterExtension
end
end
section

open scoped Classical

namespace FramedDeformation.DoubleCosetRepresentatives₄
noncomputable section
variable {G : Type} [Group G] (K : Subgroup G)

def DoubleCosetSet₂ (g : G) : Set G := {x | ∃ k1 ∈ K, ∃ k2 ∈ K, x = k1 * g * k2}

def interConjSubgroupOf (g : G) : Subgroup K := (K.map (MulAut.conj g).toMonoidHom).subgroupOf K

def DoubleCosetOperator₅ {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A G M) (g : G) :
    Module.End A M := ∑ᶠ c : K ⧸ interConjSubgroupOf K g, ρ ((c.out : K) * g)

variable {K}

theorem mem_interConjSubgroupOf {g : G} {x : K} : x ∈ interConjSubgroupOf K g ↔ g⁻¹ * x * g ∈ K := by
  simp only [interConjSubgroupOf, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨y, hy, e⟩ => by rw [← e]; simpa [mul_assoc] using hy, fun h => ⟨_, h, by simp [mul_assoc]⟩⟩

theorem mk_eq {x y : G} : (QuotientGroup.mk x : G ⧸ K) = QuotientGroup.mk y ↔ x⁻¹ * y ∈ K :=
  QuotientGroup.eq

theorem mul_mem_doubleCosetSet_left {g x k : G} (hk : k ∈ K) (hx : x ∈ DoubleCosetSet₂ K g) : k * x ∈ DoubleCosetSet₂ K g := by
  obtain ⟨k1, h1, k2, h2, rfl⟩ := hx
  exact ⟨k * k1, K.mul_mem hk h1, k2, h2, by group⟩

theorem mul_mem_doubleCosetSet_right {g x k : G} (hx : x ∈ DoubleCosetSet₂ K g) (hk : k ∈ K) : x * k ∈ DoubleCosetSet₂ K g := by
  obtain ⟨k1, h1, k2, h2, rfl⟩ := hx
  exact ⟨k1, h1, k2 * k, K.mul_mem h2 hk, by group⟩

theorem self_mem_doubleCosetSet (g : G) : g ∈ DoubleCosetSet₂ K g := ⟨1, K.one_mem, 1, K.one_mem, by group⟩

def ee (g h : G) (p : (K ⧸ interConjSubgroupOf K g) × (K ⧸ interConjSubgroupOf K h)) : (G ⧸ K) × (G ⧸ K) :=
  (QuotientGroup.mk (((p.1.out : K) : G) * g), QuotientGroup.mk (((p.1.out : K) : G) * g * (((p.2.out : K) : G) * h)))

def Tri (g h : G) : Set ((G ⧸ K) × (G ⧸ K)) :=
  {p | ∃ x y, p.1 = QuotientGroup.mk x ∧ p.2 = QuotientGroup.mk y ∧ x ∈ DoubleCosetSet₂ K g ∧ x⁻¹ * y ∈ DoubleCosetSet₂ K h}

theorem out_rel {g : G} (k : G) (hk : k ∈ K) :
    ∃ j ∈ K, (((QuotientGroup.mk (⟨k, hk⟩ : K) : K ⧸ interConjSubgroupOf K g).out : K) : G) * g = k * g * j := by
  set u : K := (QuotientGroup.mk (⟨k, hk⟩ : K) : K ⧸ interConjSubgroupOf K g).out with hu
  have e : (QuotientGroup.mk (⟨k, hk⟩ : K) : K ⧸ interConjSubgroupOf K g) = QuotientGroup.mk u := by
    rw [hu, QuotientGroup.out_eq']
  have m := mem_interConjSubgroupOf.1 (QuotientGroup.eq.1 e)
  refine ⟨_, m, ?_⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  group

theorem range_cosetPairMap (g h : G) : Set.range (ee (K := K) g h) = Tri (K := K) g h := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨_, _, rfl, rfl, mul_mem_doubleCosetSet_left (q.1.out).2 (self_mem_doubleCosetSet g), ?_⟩
    have : ((((q.1.out : K) : G) * g)⁻¹ * (((q.1.out : K) : G) * g * (((q.2.out : K) : G) * h))) =
        ((q.2.out : K) : G) * h := by group
    rw [this]; exact mul_mem_doubleCosetSet_left (q.2.out).2 (self_mem_doubleCosetSet h)
  · rintro ⟨x, y, e1, e2, ⟨k1, h1, k2, h2, ex⟩, ⟨k3, h3, k4, h4, ey⟩⟩
    obtain ⟨j, hj, ej⟩ := out_rel (g := g) k1 h1
    set c1 := (QuotientGroup.mk (⟨k1, h1⟩ : K) : K ⧸ interConjSubgroupOf K g)
    have hk' : j⁻¹ * k2 * k3 ∈ K := K.mul_mem (K.mul_mem (K.inv_mem hj) h2) h3
    obtain ⟨j', hj', ej'⟩ := out_rel (g := h) _ hk'
    refine ⟨(c1, QuotientGroup.mk (⟨_, hk'⟩ : K)), Prod.ext ?_ ?_⟩
    · simp only [ee]; rw [e1, ex, ej, mk_eq]
      have : (k1 * g * j)⁻¹ * (k1 * g * k2) = j⁻¹ * k2 := by group
      rw [this]; exact K.mul_mem (K.inv_mem hj) h2
    · simp only [ee]; rw [e2, ej', ej, mk_eq]
      have hy : y = x * (k3 * h * k4) := by rw [← ey]; group
      have : (k1 * g * j * (j⁻¹ * k2 * k3 * h * j'))⁻¹ * y = j'⁻¹ * k4 := by
        rw [hy, ex]; group
      rw [this]; exact K.mul_mem (K.inv_mem hj') h4

end
end FramedDeformation.DoubleCosetRepresentatives₄
end
section

open scoped Classical

namespace FramedDeformation.HeckeProductCosetExpansion
open FramedDeformation.DoubleCosetRepresentatives₄
noncomputable section
variable {G : Type} [Group G] {K : Subgroup G}

theorem cosetPairMap_injective₂ (g h : G) : Function.Injective (ee (K := K) g h) := by
  rintro ⟨c1, c2⟩ ⟨d1, d2⟩ e
  simp only [ee, Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  have hc : c1 = d1 := by
    rw [← QuotientGroup.out_eq' c1, ← QuotientGroup.out_eq' d1]
    refine QuotientGroup.eq.2 (mem_interConjSubgroupOf.2 ?_)
    have := mk_eq.1 e1
    have key : (((c1.out : K) : G) * g)⁻¹ * (((d1.out : K) : G) * g) =
        g⁻¹ * (((c1.out⁻¹ * d1.out : K)) : G) * g := by push_cast; group
    rwa [key] at this
  subst hc
  refine Prod.ext rfl ?_
  show c2 = d2
  rw [← QuotientGroup.out_eq' c2, ← QuotientGroup.out_eq' d2]
  refine QuotientGroup.eq.2 (mem_interConjSubgroupOf.2 ?_)
  have := mk_eq.1 e2
  have key : (((c1.out : K) : G) * g * (((c2.out : K) : G) * h))⁻¹ *
      (((c1.out : K) : G) * g * (((d2.out : K) : G) * h)) =
      h⁻¹ * (((c2.out⁻¹ * d2.out : K)) : G) * h := by push_cast; group
  rwa [key] at this

def DoubleCosetPairs (g h : G) [Finite (K ⧸ interConjSubgroupOf K g)] [Finite (K ⧸ interConjSubgroupOf K h)] : Finset ((G ⧸ K) × (G ⧸ K)) :=
  (Set.finite_range (ee (K := K) g h)).toFinset

theorem mem_doubleCosetPairs {g h : G} [Finite (K ⧸ interConjSubgroupOf K g)] [Finite (K ⧸ interConjSubgroupOf K h)] {p : (G ⧸ K) × (G ⧸ K)} :
    p ∈ DoubleCosetPairs (K := K) g h ↔ p ∈ Tri (K := K) g h := by
  rw [DoubleCosetPairs, Set.Finite.mem_toFinset, range_cosetPairMap]

section rep
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A G M)

theorem rho_out {f : M} (hf : ∀ k ∈ K, ρ k f = f) (x : G) :
    ρ (QuotientGroup.mk x : G ⧸ K).out f = ρ x f := by
  obtain ⟨k, hk, e⟩ : ∃ k ∈ K, (QuotientGroup.mk x : G ⧸ K).out = x * k :=
    ⟨x⁻¹ * (QuotientGroup.mk x : G ⧸ K).out, mk_eq.1 (QuotientGroup.out_eq' _).symm, by group⟩
  rw [e, map_mul, Module.End.mul_apply, hf k hk]

theorem expand {g h : G} [Finite (K ⧸ interConjSubgroupOf K g)] [Finite (K ⧸ interConjSubgroupOf K h)] {f : M}
    (hf : ∀ k ∈ K, ρ k f = f) :
    DoubleCosetOperator₅ K ρ g (DoubleCosetOperator₅ K ρ h f) = ∑ p ∈ DoubleCosetPairs (K := K) g h, ρ p.2.out f := by
  have := Fintype.ofFinite (K ⧸ interConjSubgroupOf K g)
  have := Fintype.ofFinite (K ⧸ interConjSubgroupOf K h)
  have e1 : DoubleCosetPairs (K := K) g h = Finset.univ.image (ee g h) := by
    ext p; rw [DoubleCosetPairs, Set.Finite.mem_toFinset, Finset.mem_image]; simp [Set.mem_range]
  rw [e1, Finset.sum_image (fun x _ y _ e => cosetPairMap_injective₂ g h e), Fintype.sum_prod_type]
  simp only [DoubleCosetOperator₅, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c1 _ => ?_
  refine Finset.sum_congr rfl fun c2 _ => ?_
  simp only [ee]
  rw [rho_out ρ hf, map_mul ρ _ (_ * h), Module.End.mul_apply]
end rep

end
end FramedDeformation.HeckeProductCosetExpansion
end
section

open scoped Classical

namespace FramedDeformation.AntiAutomorphismHeckeCommutation
open FramedDeformation.DoubleCosetRepresentatives₄ FramedDeformation.HeckeProductCosetExpansion
noncomputable section
variable {G : Type} [Group G] {K : Subgroup G} (tr : G → G)

theorem tr_one (hm : ∀ x y, tr (x * y) = tr y * tr x) : tr 1 = 1 := by
  have := hm 1 1
  rw [one_mul] at this
  exact mul_left_cancel (a := tr 1) (by rw [mul_one]; exact this.symm)

theorem tr_inv (hm : ∀ x y, tr (x * y) = tr y * tr x) (x : G) : tr x⁻¹ = (tr x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← hm, mul_inv_cancel, tr_one tr hm])

theorem antiHom_mem_doubleCoset (hm : ∀ x y, tr (x * y) = tr y * tr x) (hK : ∀ k ∈ K, tr k ∈ K)
    (hD : ∀ x, tr x ∈ DoubleCosetSet₂ K x) {g x : G} (hx : x ∈ DoubleCosetSet₂ K g) : tr x ∈ DoubleCosetSet₂ K g := by
  obtain ⟨k1, h1, k2, h2, rfl⟩ := hx
  obtain ⟨k3, h3, k4, h4, e⟩ := hD g
  refine ⟨tr k2 * k3, K.mul_mem (hK _ h2) h3, k4 * tr k1, K.mul_mem h4 (hK _ h1), ?_⟩
  rw [hm, hm, e]; group

theorem t_ex (hD : ∀ x, tr x ∈ DoubleCosetSet₂ K x) (q : G ⧸ K) :
    ∃ t : G, t * (tr q.out)⁻¹ ∈ K ∧ t⁻¹ * q.out ∈ K := by
  obtain ⟨k1, h1, k2, h2, e⟩ := hD q.out
  refine ⟨q.out * k2, ?_, ?_⟩
  · rw [e]
    have : q.out * k2 * (k1 * q.out * k2)⁻¹ = k1⁻¹ := by group
    rw [this]; exact K.inv_mem h1
  · have : (q.out * k2)⁻¹ * q.out = k2⁻¹ := by group
    rw [this]; exact K.inv_mem h2

def tq (hD : ∀ x, tr x ∈ DoubleCosetSet₂ K x) (q : G ⧸ K) : G := Classical.choose (t_ex tr hD q)

theorem antiInvolution_cosetRep_spec (hD : ∀ x, tr x ∈ DoubleCosetSet₂ K x) (q : G ⧸ K) :
    tq tr hD q * (tr q.out)⁻¹ ∈ K ∧ (tq tr hD q)⁻¹ * q.out ∈ K :=
  Classical.choose_spec (t_ex tr hD q)

def mm (hD : ∀ x, tr x ∈ DoubleCosetSet₂ K x) (p : (G ⧸ K) × (G ⧸ K)) : (G ⧸ K) × (G ⧸ K) :=
  (QuotientGroup.mk (tq tr hD p.2 * (tr p.1.out)⁻¹), p.2)

theorem out_rel' {q : G ⧸ K} {x : G} (e : q = QuotientGroup.mk x) : x⁻¹ * q.out ∈ K :=
  mk_eq.1 (e ▸ (QuotientGroup.out_eq' q).symm)

theorem mm_maps_tri (hm : ∀ x y, tr (x * y) = tr y * tr x) (hK : ∀ k ∈ K, tr k ∈ K)
    (hD : ∀ x, tr x ∈ DoubleCosetSet₂ K x) {g h : G} {p : (G ⧸ K) × (G ⧸ K)} (hp : p ∈ Tri (K := K) g h) :
    mm tr hD p ∈ Tri (K := K) h g := by
  obtain ⟨x, y, e1, e2, hx, hxy⟩ := hp
  have hb := out_rel' e1
  have hc := out_rel' e2
  obtain ⟨ht1, ht2⟩ := antiInvolution_cosetRep_spec tr hD p.2
  set b := p.1.out
  set c := p.2.out
  set t := tq tr hD p.2
  refine ⟨t * (tr b)⁻¹, y, rfl, e2, ?_, ?_⟩
  · have e3 : t * (tr b)⁻¹ = (t * (tr c)⁻¹) * tr (b⁻¹ * c) := by rw [hm, tr_inv tr hm]; group
    have e4 : b⁻¹ * c = (x⁻¹ * b)⁻¹ * (x⁻¹ * y) * (y⁻¹ * c) := by group
    rw [e3]
    refine mul_mem_doubleCosetSet_left ht1 (antiHom_mem_doubleCoset tr hm hK hD ?_)
    rw [e4]; exact mul_mem_doubleCosetSet_right (mul_mem_doubleCosetSet_left (K.inv_mem hb) hxy) hc
  · have e3 : (t * (tr b)⁻¹)⁻¹ * y = tr b * (t⁻¹ * c) * (y⁻¹ * c)⁻¹ := by group
    have e4 : b = x * (x⁻¹ * b) := by group
    rw [e3]
    refine mul_mem_doubleCosetSet_right (mul_mem_doubleCosetSet_right (antiHom_mem_doubleCoset tr hm hK hD ?_) ht2) (K.inv_mem hc)
    rw [e4]; exact mul_mem_doubleCosetSet_right hx hb

theorem antiInvolution_auxMap_injective (hm : ∀ x y, tr (x * y) = tr y * tr x) (htt : ∀ x, tr (tr x) = x)
    (hK : ∀ k ∈ K, tr k ∈ K) (hD : ∀ x, tr x ∈ DoubleCosetSet₂ K x) : Function.Injective (mm (K := K) tr hD) := by
  rintro ⟨p1, p2⟩ ⟨q1, q2⟩ e
  simp only [mm, Prod.mk.injEq] at e
  obtain ⟨e1, rfl⟩ := e
  refine Prod.ext ?_ rfl
  show p1 = q1
  have := mk_eq.1 e1
  have key : (tq tr hD p2 * (tr p1.out)⁻¹)⁻¹ * (tq tr hD p2 * (tr q1.out)⁻¹) = tr (q1.out⁻¹ * p1.out) := by
    rw [hm, tr_inv tr hm]; group
  rw [key] at this
  have h2 := hK _ this
  rw [htt] at h2
  rw [← QuotientGroup.out_eq' p1, ← QuotientGroup.out_eq' q1, mk_eq]
  simpa using K.inv_mem h2

theorem card_doubleCosetPairs_le (hm : ∀ x y, tr (x * y) = tr y * tr x) (htt : ∀ x, tr (tr x) = x)
    (hK : ∀ k ∈ K, tr k ∈ K) (hD : ∀ x, tr x ∈ DoubleCosetSet₂ K x) {g h : G} [Finite (K ⧸ interConjSubgroupOf K g)]
    [Finite (K ⧸ interConjSubgroupOf K h)] : (DoubleCosetPairs (K := K) g h).card ≤ (DoubleCosetPairs (K := K) h g).card := by
  rw [← Finset.card_image_of_injective _ (antiInvolution_auxMap_injective tr hm htt hK hD)]
  refine Finset.card_le_card fun p hp => ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
  exact mem_doubleCosetPairs.2 (mm_maps_tri tr hm hK hD (mem_doubleCosetPairs.1 hq))

theorem cosetFinset_swap (hm : ∀ x y, tr (x * y) = tr y * tr x) (htt : ∀ x, tr (tr x) = x)
    (hK : ∀ k ∈ K, tr k ∈ K) (hD : ∀ x, tr x ∈ DoubleCosetSet₂ K x) {g h : G} [Finite (K ⧸ interConjSubgroupOf K g)]
    [Finite (K ⧸ interConjSubgroupOf K h)] {M : Type} [AddCommMonoid M] (F : G ⧸ K → M) :
    ∑ p ∈ DoubleCosetPairs (K := K) g h, F p.2 = ∑ p ∈ DoubleCosetPairs (K := K) h g, F p.2 := by
  have himg : (DoubleCosetPairs (K := K) g h).image (mm tr hD) = DoubleCosetPairs h g := by
    refine Finset.eq_of_subset_of_card_le (fun p hp => ?_) ?_
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact mem_doubleCosetPairs.2 (mm_maps_tri tr hm hK hD (mem_doubleCosetPairs.1 hq))
    · rw [Finset.card_image_of_injective _ (antiInvolution_auxMap_injective tr hm htt hK hD)]
      exact card_doubleCosetPairs_le tr hm htt hK hD
  rw [← himg, Finset.sum_image fun x _ y _ e => antiInvolution_auxMap_injective tr hm htt hK hD e]
  rfl

theorem heckeOperator_comm_of_fixed {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A G M)
    (hm : ∀ x y, tr (x * y) = tr y * tr x) (htt : ∀ x, tr (tr x) = x)
    (hK : ∀ k ∈ K, tr k ∈ K) (hD : ∀ x, tr x ∈ DoubleCosetSet₂ K x) {g h : G} [Finite (K ⧸ interConjSubgroupOf K g)]
    [Finite (K ⧸ interConjSubgroupOf K h)] {f : M} (hf : ∀ k ∈ K, ρ k f = f) :
    DoubleCosetOperator₅ K ρ g (DoubleCosetOperator₅ K ρ h f) = DoubleCosetOperator₅ K ρ h (DoubleCosetOperator₅ K ρ g f) := by
  rw [expand ρ hf, expand ρ hf]
  exact cosetFinset_swap tr hm htt hK hD fun q => ρ q.out f

end
end FramedDeformation.AntiAutomorphismHeckeCommutation
end
section

open scoped Matrix Classical
open Matrix TameTaylorWilesSystems.ParahoricHeckeTheory

namespace FramedDeformation.DoubleCosetTranspose
noncomputable section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ} {a : ℕ}

def trG (x : GL (Fin a) F) : GL (Fin a) F :=
  ⟨x.valᵀ, (x⁻¹).valᵀ, by rw [← transpose_mul, x.inv_mul, transpose_one],
    by rw [← transpose_mul, x.mul_inv, transpose_one]⟩

theorem glTranspose_val (x : GL (Fin a) F) : (trG x).val = x.valᵀ := rfl
theorem glTranspose_inv_val (x : GL (Fin a) F) : (trG x)⁻¹.val = (x⁻¹).valᵀ := rfl

theorem glTranspose_mul (x y : GL (Fin a) F) : trG (x * y) = trG y * trG x :=
  Units.ext (by simp [glTranspose_val, transpose_mul])

theorem glTranspose_glTranspose (x : GL (Fin a) F) : trG (trG x) = x := Units.ext (by simp [glTranspose_val])

theorem glTranspose_mem {k : GL (Fin a) F} (hk : k ∈ ParahoricUnitGroup w fun _ => 0) : trG k ∈ ParahoricUnitGroup w fun _ => 0 := by
  rw [mem_Pb'] at hk ⊢
  refine ⟨fun i j => ⟨?_, ?_⟩, fun i j h => absurd h (lt_irrefl 0)⟩
  · rw [glTranspose_val, transpose_apply]; exact (hk.1 j i).1
  · rw [glTranspose_inv_val, transpose_apply]; exact (hk.1 j i).2

theorem mem_of_mem_iwahori {x : GL (Fin a) F} (hx : x ∈ Iw' (w := w) a) : x ∈ ParahoricUnitGroup w fun _ => 0 := by
  rw [mem_Pb'] at hx ⊢
  exact ⟨hx.1, fun i j h => absurd h (lt_irrefl 0)⟩

theorem pw_mem_Pb_zero (σ : Equiv.Perm (Fin a)) : (pw σ : GL (Fin a) F) ∈ ParahoricUnitGroup w fun _ => 0 :=
  power_mem_aux.2 fun _ => le_rfl

theorem permMatrix_mul_mul_permMatrix_apply₂ (π : Equiv.Perm (Fin a)) (n : GL (Fin a) F) (i j : Fin a) :
    ((pw π : GL (Fin a) F) * n * pw π).val i j = n.val (π i) (π.symm j) := by
  simp [pw, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]

theorem exists_glTranspose_eq_of_monomial {n : GL (Fin a) F} (hn : IsMonomialMatrix₃ n) : ∃ P ∈ ParahoricUnitGroup w (fun _ => 0), trG n = P * n * P := by
  obtain ⟨π, h⟩ := hn
  refine ⟨pw π, pw_mem_Pb_zero π, Units.ext ?_⟩
  ext i j
  rw [permMatrix_mul_mul_permMatrix_apply₂, glTranspose_val, transpose_apply]
  by_cases e : j = π i
  · subst e; simp
  · rw [h j i e, h (π i) (π.symm j) fun e' => e (by rw [e']; simp)]

theorem glTranspose_mem_doubleCoset (x : GL (Fin a) F) : trG x ∈ FramedDeformation.DoubleCosetRepresentatives₄.DoubleCosetSet₂ (ParahoricUnitGroup w fun _ => 0) x := by
  obtain ⟨u, hu, n, hn, v, hv, rfl⟩ := bruhat (w := w) x
  obtain ⟨P, hP, e⟩ := exists_glTranspose_eq_of_monomial (w := w) hn
  have hu' := mem_of_mem_iwahori hu
  have hv' := mem_of_mem_iwahori hv
  refine ⟨trG v * P * u⁻¹, ?_, v⁻¹ * P * trG u, ?_, ?_⟩
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (glTranspose_mem hv') hP) (Subgroup.inv_mem _ hu')
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hv') hP) (glTranspose_mem hu')
  · rw [glTranspose_mul, glTranspose_mul, e]; group

end
end FramedDeformation.DoubleCosetTranspose
end
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.DoubleCosetDecomposition

section
variable {Γ G : Type} [Group Γ] [Group G] {Δ U U' : Subgroup Γ} {K : Subgroup G} {pr : Γ →* G} {π : K →* Γ}

def dcS (Δ U : Subgroup Γ) : Setoid Γ where
  r x y := ∃ δ ∈ Δ, ∃ u ∈ U, y = δ * x * u
  iseqv := by
    refine ⟨fun x => ⟨1, Δ.one_mem, 1, U.one_mem, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨δ, hδ, u, hu, rfl⟩
      exact ⟨δ⁻¹, Δ.inv_mem hδ, u⁻¹, U.inv_mem hu, by group⟩
    · rintro x y z ⟨δ, hδ, u, hu, rfl⟩ ⟨δ', hδ', u', hu', rfl⟩
      exact ⟨δ' * δ, Δ.mul_mem hδ' hδ, u * u', U.mul_mem hu hu', by group⟩

def rep (Δ U : Subgroup Γ) (x : Γ) : Γ := (Quotient.mk (dcS Δ U) x).out

theorem rep_rel (x : Γ) : ∃ δ ∈ Δ, ∃ u ∈ U, x = δ * rep Δ U x * u :=
  Quotient.exact (s := dcS Δ U) (Quotient.out_eq (Quotient.mk (dcS Δ U) x))

theorem rep_eq {x y : Γ} (h : (dcS Δ U) x y) : rep Δ U y = rep Δ U x := by
  unfold rep
  rw [Quotient.sound (s := dcS Δ U) h]

theorem conj_eq_one_of_neat (neat : ∀ x, U ⊓ Δ.map (MulAut.conj x).toMonoidHom = ⊥) {x δ : Γ} (hδ : δ ∈ Δ)
    (hU : x * δ * x⁻¹ ∈ U) : x * δ * x⁻¹ = 1 := by
  have h := neat x
  have hm : x * δ * x⁻¹ ∈ U ⊓ Δ.map (MulAut.conj x).toMonoidHom :=
    ⟨hU, δ, hδ, by simp [MulAut.conj_apply]⟩
  rw [h] at hm
  exact hm

variable (hU' : ∀ x, x ∈ U' ↔ x ∈ U ∧ pr x = 1) (hpπ : ∀ k, pr (π k) = k) (hπU : ∀ k, π k ∈ U)
  (neat : ∀ x, U ⊓ Δ.map (MulAut.conj x).toMonoidHom = ⊥)
include hU' hpπ hπU

theorem dec_ex (hprU : ∀ u ∈ U, pr u ∈ K) (x : Γ) : ∃ k : K, ∃ u' ∈ U', ∃ δ ∈ Δ, x = δ * rep Δ U x * π k * u' := by
  obtain ⟨δ, hδ, u, hu, e⟩ := rep_rel (Δ := Δ) (U := U) x
  refine ⟨⟨pr u, hprU u hu⟩, (π ⟨pr u, hprU u hu⟩)⁻¹ * u, (hU' _).2 ⟨U.mul_mem (U.inv_mem (hπU _)) hu, ?_⟩,
    δ, hδ, by nth_rewrite 1 [e]; group⟩
  rw [map_mul, map_inv, hpπ]
  simp

include neat
theorem dec_uniq {c δ₁ δ₂ : Γ} {k₁ k₂ : K} {u₁ u₂ : Γ} (h₁ : δ₁ ∈ Δ) (h₂ : δ₂ ∈ Δ) (hu₁ : u₁ ∈ U')
    (hu₂ : u₂ ∈ U') (e : δ₁ * c * π k₁ * u₁ = δ₂ * c * π k₂ * u₂) : k₁ = k₂ ∧ u₁ = u₂ := by
  have a₁ := (hU' u₁).1 hu₁
  have a₂ := (hU' u₂).1 hu₂
  have hz : c⁻¹ * (δ₂⁻¹ * δ₁) * c⁻¹⁻¹ = π k₂ * u₂ * u₁⁻¹ * (π k₁)⁻¹ := by
    have : δ₂⁻¹ * δ₁ = c * π k₂ * u₂ * u₁⁻¹ * (π k₁)⁻¹ * c⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul]
      calc δ₁ = δ₁ * c * π k₁ * u₁ * u₁⁻¹ * (π k₁)⁻¹ * c⁻¹ := by group
        _ = _ := by rw [e]; group
    rw [this]; group
  have hU1 : c⁻¹ * (δ₂⁻¹ * δ₁) * c⁻¹⁻¹ ∈ U := by
    rw [hz]
    exact U.mul_mem (U.mul_mem (U.mul_mem (hπU _) a₂.1) (U.inv_mem a₁.1)) (U.inv_mem (hπU _))
  have h1 := conj_eq_one_of_neat neat (Δ.mul_mem (Δ.inv_mem h₂) h₁) hU1
  rw [hz] at h1
  have h3 : π k₁ * u₁ = π k₂ * u₂ := by
    calc π k₁ * u₁ = (π k₂ * u₂ * u₁⁻¹ * (π k₁)⁻¹)⁻¹ * π k₂ * u₂ := by group
      _ = π k₂ * u₂ := by rw [h1]; group
  have hk : k₁ = k₂ := by
    have := congrArg pr h3
    rw [map_mul, map_mul, hpπ, hpπ, a₁.2, a₂.2, mul_one, mul_one] at this
    exact Subtype.ext this
  refine ⟨hk, ?_⟩
  rw [hk] at h3
  exact mul_left_cancel h3
end
end FramedDeformation.DoubleCosetDecomposition
end
end
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.CoinductionInverseMap
open FramedDeformation.DoubleCosetDecomposition

section
variable {Γ G : Type} [Group Γ] [Group G] {Δ U U' : Subgroup Γ} {K : Subgroup G} {π : K →* Γ}
  (hd : ∀ x, ∃ k : K, ∃ u' ∈ U', ∃ δ ∈ Δ, x = δ * rep Δ U x * π k * u')

def kx (x : Γ) : K := Classical.choose (hd x)
def ux (x : Γ) : Γ := Classical.choose (Classical.choose_spec (hd x))

theorem ux_apply_mem (x : Γ) : ux hd x ∈ U' := (Classical.choose_spec (Classical.choose_spec (hd x))).1

theorem dec_spec (x : Γ) : ∃ δ ∈ Δ, x = δ * rep Δ U x * π (kx hd x) * ux hd x :=
  (Classical.choose_spec (Classical.choose_spec (hd x))).2

theorem rep_mul {x u : Γ} (hu : u ∈ U) : rep Δ U (x * u) = rep Δ U x :=
  rep_eq ⟨1, Δ.one_mem, u, hu, by simp⟩

theorem rep_lmul {x δ : Γ} (hδ : δ ∈ Δ) : rep Δ U (δ * x) = rep Δ U x :=
  rep_eq ⟨δ, hδ, 1, U.one_mem, by simp⟩

theorem mk_mul {x u : Γ} (hu : u ∈ U) : Quotient.mk (dcS Δ U) (x * u) = Quotient.mk (dcS Δ U) x :=
  (Quotient.sound (s := dcS Δ U) ⟨1, Δ.one_mem, u, hu, by simp⟩).symm

theorem mk_lmul {x δ : Γ} (hδ : δ ∈ Δ) : Quotient.mk (dcS Δ U) (δ * x) = Quotient.mk (dcS Δ U) x :=
  (Quotient.sound (s := dcS Δ U) ⟨δ, hδ, 1, U.one_mem, by simp⟩).symm

def coinductionInverse {A ι : Type} [CommRing A] [Fintype ι] (τ : Γ → Matrix ι ι A) (F : K → Quotient (dcS Δ U) × ι → A) :
    Γ → ι → A :=
  fun x => τ (ux hd x)⁻¹ *ᵥ fun i => F (kx hd x) (Quotient.mk _ x, i)

theorem coinductionInverse_def {A ι : Type} [CommRing A] [Fintype ι] (τ : Γ → Matrix ι ι A)
    (F : K → Quotient (dcS Δ U) × ι → A) (x : Γ) :
    coinductionInverse hd τ F x = τ (ux hd x)⁻¹ *ᵥ fun i => F (kx hd x) (Quotient.mk _ x, i) := rfl

variable {pr : Γ →* G} (hU' : ∀ x, x ∈ U' ↔ x ∈ U ∧ pr x = 1) (hpπ : ∀ k, pr (π k) = k) (hπU : ∀ k, π k ∈ U)
  (neat : ∀ x, U ⊓ Δ.map (MulAut.conj x).toMonoidHom = ⊥)
include hU' hpπ hπU neat

theorem dec_of {x δ u' : Γ} {k : K} (hδ : δ ∈ Δ) (hu : u' ∈ U') (e : x = δ * rep Δ U x * π k * u') :
    kx hd x = k ∧ ux hd x = u' := by
  obtain ⟨δ₀, hδ₀, e₀⟩ := dec_spec hd x
  exact dec_uniq hU' hpπ hπU neat hδ₀ hδ (ux_apply_mem hd x) hu (e₀.symm.trans e)

variable {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] {τ : Γ → Matrix ι ι A} (hτ : TameTaylorWilesSystems.RepOn U' τ)
include hτ


theorem coinductionInverse_mem_forms (F : K → Quotient (dcS Δ U) × ι → A) : coinductionInverse hd τ F ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U' τ := by
  refine ⟨fun δ hδ x => ?_, fun u hu x => ?_⟩
  · obtain ⟨δ₀, hδ₀, e₀⟩ := dec_spec hd x
    have e : δ * x = (δ * δ₀) * rep Δ U (δ * x) * π (kx hd x) * ux hd x := by
      rw [rep_lmul hδ]; nth_rewrite 1 [e₀]; group
    obtain ⟨h1, h2⟩ := dec_of hd hU' hpπ hπU neat (Δ.mul_mem hδ hδ₀) (ux_apply_mem hd x) e
    rw [coinductionInverse_def, coinductionInverse_def, h1, h2, mk_lmul hδ]
  · have huU := ((hU' u).1 hu).1
    obtain ⟨δ₀, hδ₀, e₀⟩ := dec_spec hd x
    have e : x * u = δ₀ * rep Δ U (x * u) * π (kx hd x) * (ux hd x * u) := by
      rw [rep_mul huU]; nth_rewrite 1 [e₀]; group
    obtain ⟨h1, h2⟩ := dec_of hd hU' hpπ hπU neat hδ₀ (U'.mul_mem (ux_apply_mem hd x) hu) e
    rw [coinductionInverse_def, coinductionInverse_def, h1, h2, mk_mul huU, Matrix.mulVec_mulVec, ← hτ.2 _ hu _
      (U'.inv_mem (U'.mul_mem (ux_apply_mem hd x) hu))]
    congr 2
    group
end
end FramedDeformation.CoinductionInverseMap
end
end
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.CoinductionEquivalence
open FramedDeformation.DoubleCosetDecomposition FramedDeformation.CoinductionInverseMap

section
variable {Γ G : Type} [Group Γ] [Group G] {Δ U U' : Subgroup Γ} {K : Subgroup G} {π : K →* Γ} {pr : Γ →* G}
  (hU' : ∀ x, x ∈ U' ↔ x ∈ U ∧ pr x = 1) (hpπ : ∀ k, pr (π k) = k) (hπU : ∀ k, π k ∈ U)
  (hprU : ∀ u ∈ U, pr u ∈ K) (neat : ∀ x, U ⊓ Δ.map (MulAut.conj x).toMonoidHom = ⊥)
  {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] {τ : Γ → Matrix ι ι A} (hτ : TameTaylorWilesSystems.RepOn U' τ)

def fwd (π : K →* Γ) (f : TameTaylorWilesSystems.AlgebraicForms₃ Δ U' τ) : K → Quotient (dcS Δ U) × ι → A :=
  fun k p => (f : Γ → ι → A) (p.1.out * π k) p.2

include hU' hpπ hπU hprU neat hτ

omit neat hτ [DecidableEq ι] in
theorem left_inv' (f : TameTaylorWilesSystems.AlgebraicForms₃ Δ U' τ) (x : Γ) :
    coinductionInverse (dec_ex hU' hpπ hπU hprU) τ (fwd π f) x = (f : Γ → ι → A) x := by
  set hd := dec_ex hU' hpπ hπU hprU
  obtain ⟨δ₀, hδ₀, e₀⟩ := dec_spec hd x
  have hf := f.2.2 (ux hd x)⁻¹ (U'.inv_mem (ux_apply_mem hd x)) (rep Δ U x * π (kx hd x) * ux hd x)
  rw [mul_inv_cancel_right] at hf
  have hx : (f : Γ → ι → A) x = (f : Γ → ι → A) (rep Δ U x * π (kx hd x) * ux hd x) := by
    rw [← f.2.1 δ₀ hδ₀ (rep Δ U x * π (kx hd x) * ux hd x)]
    conv_lhs => rw [e₀]
    group
  rw [hx, ← hf, coinductionInverse_def]
  rfl

theorem right_inv' (F : K → Quotient (dcS Δ U) × ι → A) (k : K) (p : Quotient (dcS Δ U) × ι) :
    coinductionInverse (dec_ex hU' hpπ hπU hprU) τ F (p.1.out * π k) p.2 = F k p := by
  set hd := dec_ex hU' hpπ hπU hprU
  have hmk : Quotient.mk (dcS Δ U) (p.1.out * π k) = p.1 := by
    rw [mk_mul (hπU k), Quotient.out_eq]
  have hr : rep Δ U (p.1.out * π k) = p.1.out := by
    unfold rep
    rw [hmk]
  have e : p.1.out * π k = 1 * rep Δ U (p.1.out * π k) * π k * 1 := by
    rw [hr]
    group
  obtain ⟨h1, h2⟩ := dec_of hd hU' hpπ hπU neat Δ.one_mem U'.one_mem e
  rw [coinductionInverse_def, h1, h2, inv_one, hτ.1, Matrix.one_mulVec, hmk]

theorem coind_abs : ∃ (κ : Type) (u : TameTaylorWilesSystems.AlgebraicForms₃ Δ U' τ ≃ₗ[A] (K → κ → A)),
    ∀ (f g : TameTaylorWilesSystems.AlgebraicForms₃ Δ U' τ) (k : K), (∀ x, (g : Γ → ι → A) x = (f : Γ → ι → A) (x * π k)) →
      ∀ y, u g y = u f (y * k) := by
  refine ⟨Quotient (dcS Δ U) × ι,
    { toFun := fwd π
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl
      invFun := fun F => ⟨coinductionInverse (dec_ex hU' hpπ hπU hprU) τ F, coinductionInverse_mem_forms _ hU' hpπ hπU neat hτ F⟩
      left_inv := fun f => Subtype.ext (funext fun x => left_inv' hU' hpπ hπU hprU f x)
      right_inv := fun F => funext fun k => funext fun p => right_inv' hU' hpπ hπU hprU neat hτ F k p },
    fun f g k hg y => ?_⟩
  funext p
  show (g : Γ → ι → A) (p.1.out * π y) p.2 = (f : Γ → ι → A) (p.1.out * π (y * k)) p.2
  rw [hg, map_mul, mul_assoc]
end
end FramedDeformation.CoinductionEquivalence
end
end
section

noncomputable section
namespace FramedDeformation.IdealSmulMembership
open Submodule

section coord
variable {R N ι : Type} [CommRing R] [AddCommGroup N] [Module R N] [Fintype ι] {v : ι → N}

theorem sum_mem_smul_iff (hv : LinearIndependent R v) (I : Ideal R) (c : ι → R) :
    ∑ i, c i • v i ∈ I • span R (Set.range v) ↔ ∀ i, c i ∈ I := by
  constructor
  · intro h
    obtain ⟨a, ha, hs⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum I v _).1 h
    rw [Finsupp.sum_fintype _ _ (fun i => zero_smul R (v i))] at hs
    have h0 : ∑ i, (a i - c i) • v i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hs, sub_self]
    intro i
    have := Fintype.linearIndependent_iff.1 hv _ h0 i
    rw [sub_eq_zero] at this
    exact this ▸ ha i
  · intro h
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (h i) (subset_span ⟨i, rfl⟩)

theorem exists_sum {x : N} (hx : x ∈ span R (Set.range v)) : ∃ c : ι → R, ∑ i, c i • v i = x :=
  (Submodule.mem_span_range_iff_exists_fun R).1 hx

end coord

theorem quot_equiv {R M X : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup X] (N : Submodule R M)
    (ψ : M →+ X) (hs : Function.Surjective ψ) (hk : ∀ y, ψ y = 0 ↔ y ∈ N) : Nonempty (M ⧸ N ≃ X) := by
  refine ⟨Equiv.ofBijective (Quotient.lift ψ fun a b hab => ?_) ⟨fun p p' hp => ?_, fun x => ?_⟩⟩
  · have : a - b ∈ N := (Submodule.quotientRel_def N).1 hab
    rw [← sub_eq_zero, ← map_sub]; exact (hk _).2 this
  · induction p using Quotient.inductionOn
    induction p' using Quotient.inductionOn
    rename_i a b
    apply Quotient.sound
    exact (Submodule.quotientRel_def N).2 (by rw [← hk, map_sub]; exact sub_eq_zero.2 hp)
  · obtain ⟨y, rfl⟩ := hs x
    exact ⟨Quotient.mk _ y, rfl⟩

section core
variable {O A T M V W : Type} [CommRing O] [CommRing A] [CommRing T] [AddCommGroup M] [Module T M]
  [AddCommGroup V] [Module O V] [AddCommGroup W] [Module A W]
  {σ : O →+* A} {pf : V →+ W} {d : ℕ} {b : Fin d → V} {CC : A →+* T} {Φ : M →+ W}

theorem map_mem_span_range_of_semilinear (hpf : ∀ (o : O) v, pf (o • v) = σ o • pf v) {v : V} (hv : v ∈ span O (Set.range b)) :
    pf v ∈ span A (Set.range fun i => pf (b i)) := by
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact subset_span ⟨i, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul o x _ hx => rw [hpf]; exact Submodule.smul_mem _ _ hx

theorem semilinear_map_mem_smul_span (hpf : ∀ (o : O) v, pf (o • v) = σ o • pf v) {I : Ideal O} {𝔞 : Ideal A}
    (hI : ∀ o ∈ I, σ o ∈ 𝔞) {v : V} (hv : v ∈ I • span O (Set.range b)) :
    pf v ∈ 𝔞 • span A (Set.range fun i => pf (b i)) := by
  refine Submodule.smul_induction_on (p := fun v => pf v ∈ 𝔞 • span A (Set.range fun i => pf (b i))) hv ?_ ?_
  · intro o ho x hx; rw [hpf]; exact Submodule.smul_mem_smul (hI o ho) (map_mem_span_range_of_semilinear hpf hx)
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy

theorem mem_iff (hΦi : Function.Injective Φ) (hΦs : ∀ x ∈ span A (Set.range fun i => pf (b i)), ∃ y, Φ y = x)
    (hΦr : ∀ y, Φ y ∈ span A (Set.range fun i => pf (b i))) (hΦC : ∀ a y, Φ (CC a • y) = a • Φ y)
    (𝔞 : Ideal A) (y : M) :
    y ∈ (𝔞.map CC • ⊤ : Submodule T M) ↔ Φ y ∈ 𝔞 • span A (Set.range fun i => pf (b i)) := by
  constructor
  · intro hy
    refine Submodule.smul_induction_on (p := fun y => Φ y ∈ 𝔞 • span A (Set.range fun i => pf (b i))) hy ?_ ?_
    · intro t ht x _
      induction ht using Submodule.span_induction generalizing x with
      | mem s hs =>
        obtain ⟨a, ha, rfl⟩ := hs
        rw [hΦC]; exact Submodule.smul_mem_smul ha (hΦr x)
      | zero => simp
      | add s s' _ _ h1 h2 => rw [add_smul, map_add]; exact add_mem (h1 x trivial) (h2 x trivial)
      | smul g s _ h1 =>
        rw [smul_eq_mul, mul_comm, mul_smul]; exact h1 _ trivial
    · intro x x' hx hx'; rw [map_add]; exact add_mem hx hx'
  · intro hy
    suffices h : ∀ x ∈ 𝔞 • span A (Set.range fun i => pf (b i)), ∀ y, Φ y = x →
        y ∈ (𝔞.map CC • ⊤ : Submodule T M) from h _ hy y rfl
    intro x hx
    induction hx using Submodule.smul_induction_on' with
    | smul a ha x hx =>
      intro y hy
      obtain ⟨y', rfl⟩ := hΦs x hx
      rw [← hΦC] at hy
      rw [hΦi hy]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem CC ha) trivial
    | add x hx x' hx' h1 h2 =>
      intro y hy
      obtain ⟨y1, rfl⟩ := hΦs x (Submodule.smul_le_right hx)
      obtain ⟨y2, rfl⟩ := hΦs x' (Submodule.smul_le_right hx')
      rw [← map_add] at hy
      rw [hΦi hy]
      exact add_mem (h1 y1 rfl) (h2 y2 rfl)
end core
end FramedDeformation.IdealSmulMembership
end
end
section

noncomputable section
namespace FramedDeformation.AnnihilatorQuotientEquiv
open Submodule FramedDeformation.IdealSmulMembership

variable {O A T M V W : Type} [CommRing O] [CommRing A] [CommRing T] [AddCommGroup M] [Module T M]
  [AddCommGroup V] [Module O V] [AddCommGroup W] [Module A W]
  {σ : O →+* A} {pf : V →+ W} {d : ℕ} {b : Fin d → V} {CC : A →+* T} {Φ : M →+ W}

theorem ann_iff (hpf : ∀ (o : O) v, pf (o • v) = σ o • pf v) (hb : LinearIndependent O b)
    (hbA : LinearIndependent A fun i => pf (b i)) (hΦi : Function.Injective Φ)
    (hΦs : ∀ x ∈ span A (Set.range fun i => pf (b i)), ∃ y, Φ y = x)
    (hΦr : ∀ y, Φ y ∈ span A (Set.range fun i => pf (b i))) (hΦC : ∀ a y, Φ (CC a • y) = a • Φ y)
    {I : Ideal O} {𝔞 : Ideal A} (hI : ∀ o, σ o ∈ 𝔞 ↔ o ∈ I) (tf : T) (Tf : V → V)
    (hTf : ∀ v ∈ span O (Set.range b), Tf v ∈ span O (Set.range b))
    (hcg : ∀ v ∈ span O (Set.range b), ∀ y, Φ y = pf v →
      Φ (tf • y) - pf (Tf v) ∈ 𝔞 • span A (Set.range fun i => pf (b i))) :
    (∀ y : M, tf • y ∈ (𝔞.map CC • ⊤ : Submodule T M)) ↔
      ∀ v ∈ span O (Set.range b), Tf v ∈ I • span O (Set.range b) := by
  constructor
  · intro h v hv
    obtain ⟨y, hy⟩ := hΦs _ (map_mem_span_range_of_semilinear hpf hv)
    have h1 := (mem_iff hΦi hΦs hΦr hΦC 𝔞 _).1 (h y)
    have h2 := sub_mem h1 (hcg v hv y hy)
    rw [sub_sub_cancel] at h2
    obtain ⟨c, hc⟩ := exists_sum (hTf v hv)
    rw [← hc] at h2 ⊢
    rw [map_sum] at h2
    simp only [hpf] at h2
    exact (sum_mem_smul_iff hb I c).2 fun i => (hI _).1 ((sum_mem_smul_iff hbA 𝔞 _).1 h2 i)
  · intro h y
    rw [mem_iff hΦi hΦs hΦr hΦC]
    suffices hs : ∀ x ∈ span A (Set.range fun i => pf (b i)), ∀ y, Φ y = x →
        Φ (tf • y) ∈ 𝔞 • span A (Set.range fun i => pf (b i)) from hs _ (hΦr y) y rfl
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro y hy
      have hbi : b i ∈ span O (Set.range b) := subset_span ⟨i, rfl⟩
      have h3 := add_mem (hcg (b i) hbi y hy) (semilinear_map_mem_smul_span hpf (fun o ho => (hI o).2 ho) (h (b i) hbi))
      rwa [sub_add_cancel] at h3
    | zero =>
      intro y hy
      rw [hΦi (hy.trans (map_zero Φ).symm), smul_zero, map_zero]; exact zero_mem _
    | add x x' hx hx' h1 h2 =>
      intro y hy
      obtain ⟨y1, rfl⟩ := hΦs x hx
      obtain ⟨y2, rfl⟩ := hΦs x' hx'
      rw [← map_add] at hy
      rw [hΦi hy, smul_add, map_add]; exact add_mem (h1 y1 rfl) (h2 y2 rfl)
    | smul a x hx h1 =>
      intro y hy
      obtain ⟨y1, rfl⟩ := hΦs x hx
      rw [← hΦC] at hy
      rw [hΦi hy, smul_comm, hΦC]; exact Submodule.smul_mem _ a (h1 y1 rfl)

theorem h0_equiv (hb : LinearIndependent O b)
    (hbA : LinearIndependent A fun i => pf (b i)) (hΦi : Function.Injective Φ)
    (hΦs : ∀ x ∈ span A (Set.range fun i => pf (b i)), ∃ y, Φ y = x)
    (hΦr : ∀ y, Φ y ∈ span A (Set.range fun i => pf (b i))) (hΦC : ∀ a y, Φ (CC a • y) = a • Φ y)
    {I : Ideal O} {𝔞 : Ideal A} (hI : ∀ o, σ o ∈ 𝔞 ↔ o ∈ I) (hsu : ∀ a, ∃ o, a - σ o ∈ 𝔞) :
    Nonempty (M ⧸ (𝔞.map CC • ⊤ : Submodule T M) ≃
      ↥(span O (Set.range b)) ⧸ (I • ⊤ : Submodule O ↥(span O (Set.range b)))) := by
  set bA := Module.Basis.span hbA
  set bO := Module.Basis.span hb
  have hsumA : ∀ x : ↥(span A (Set.range fun i => pf (b i))),
      ∑ i, bA.repr x i • pf (b i) = (x : W) := fun x => by
    have := congrArg Subtype.val (bA.sum_repr x)
    rw [Submodule.coe_sum] at this
    simpa [bA, Module.Basis.span_apply] using this
  have hsumO : ∀ x : ↥(span O (Set.range b)), ∑ i, bO.repr x i • b i = (x : V) := fun x => by
    have := congrArg Subtype.val (bO.sum_repr x)
    rw [Submodule.coe_sum] at this
    simpa [bO, Module.Basis.span_apply] using this
  let ψ1 : M →+ (Fin d → A ⧸ 𝔞) :=
    { toFun := fun y i => Ideal.Quotient.mk 𝔞 (bA.repr ⟨Φ y, hΦr y⟩ i)
      map_zero' := by
        have : (⟨Φ 0, hΦr 0⟩ : ↥(span A (Set.range fun i => pf (b i)))) = 0 := Subtype.ext (map_zero Φ)
        funext i
        change Ideal.Quotient.mk 𝔞 (bA.repr ⟨Φ 0, hΦr 0⟩ i) = 0
        rw [this, map_zero, Finsupp.zero_apply, map_zero]
      map_add' := fun y y' => by
        have : (⟨Φ (y + y'), hΦr _⟩ : ↥(span A (Set.range fun i => pf (b i)))) =
          ⟨Φ y, hΦr y⟩ + ⟨Φ y', hΦr y'⟩ := Subtype.ext (map_add Φ y y')
        funext i
        change Ideal.Quotient.mk 𝔞 (bA.repr ⟨Φ (y + y'), hΦr _⟩ i) =
          Ideal.Quotient.mk 𝔞 (bA.repr ⟨Φ y, hΦr y⟩ i) + Ideal.Quotient.mk 𝔞 (bA.repr ⟨Φ y', hΦr y'⟩ i)
        rw [this, map_add, Finsupp.add_apply, map_add] }
  let ψ0 : ↥(span O (Set.range b)) →+ (Fin d → O ⧸ I) :=
    { toFun := fun w i => Ideal.Quotient.mk I (bO.repr w i)
      map_zero' := by ext i; simp
      map_add' := fun w w' => by ext i; simp }
  have k1 : ∀ y, ψ1 y = 0 ↔ y ∈ (𝔞.map CC • ⊤ : Submodule T M) := fun y => by
    rw [mem_iff hΦi hΦs hΦr hΦC]
    have e : Φ y ∈ 𝔞 • span A (Set.range fun i => pf (b i)) ↔ ∀ i, bA.repr ⟨Φ y, hΦr y⟩ i ∈ 𝔞 := by
      rw [← sum_mem_smul_iff hbA 𝔞, hsumA]
    rw [e, funext_iff]
    simp [ψ1, Ideal.Quotient.eq_zero_iff_mem]
  have k0 : ∀ w, ψ0 w = 0 ↔ w ∈ (I • ⊤ : Submodule O ↥(span O (Set.range b))) := fun w => by
    rw [Submodule.mem_smul_top_iff]
    have e : (w : V) ∈ I • span O (Set.range b) ↔ ∀ i, bO.repr w i ∈ I := by
      rw [← sum_mem_smul_iff hb I, hsumO]
    rw [e, funext_iff]
    simp [ψ0, Ideal.Quotient.eq_zero_iff_mem]
  have s1 : Function.Surjective ψ1 := fun t => by
    choose a ha using fun i => Ideal.Quotient.mk_surjective (t i)
    have hx : ∑ i, a i • pf (b i) ∈ span A (Set.range fun i => pf (b i)) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
    obtain ⟨y, hy⟩ := hΦs _ hx
    refine ⟨y, funext fun i => ?_⟩
    have : (⟨Φ y, hΦr y⟩ : ↥(span A (Set.range fun i => pf (b i)))) = ∑ i, a i • bA i := by
      apply Subtype.ext; rw [Submodule.coe_sum]; simp [bA, Module.Basis.span_apply, hy]
    change Ideal.Quotient.mk 𝔞 (bA.repr ⟨Φ y, hΦr y⟩ i) = t i
    rw [this, bA.repr_sum_self, ha]
  have s0 : Function.Surjective ψ0 := fun t => by
    choose a ha using fun i => Ideal.Quotient.mk_surjective (t i)
    refine ⟨∑ i, a i • bO i, funext fun i => ?_⟩
    change Ideal.Quotient.mk I (bO.repr (∑ i, a i • bO i) i) = t i
    rw [bO.repr_sum_self, ha]
  let g0 : O →+* A ⧸ 𝔞 := (Ideal.Quotient.mk 𝔞).comp σ
  have gs : Function.Surjective g0 := fun z => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨o, ho⟩ := hsu a
    exact ⟨o, (Ideal.Quotient.eq.2 ho).symm⟩
  have gk : RingHom.ker g0 = I := by
    ext o; rw [RingHom.mem_ker]; simp [g0, Ideal.Quotient.eq_zero_iff_mem, hI]
  let g : O ⧸ I ≃+* A ⧸ 𝔞 := (Ideal.quotEquivOfEq gk.symm).trans (RingHom.quotientKerEquivOfSurjective gs)
  obtain ⟨e1⟩ := quot_equiv _ ψ1 s1 k1
  obtain ⟨e0⟩ := quot_equiv _ ψ0 s0 k0
  exact ⟨e1.trans ((Equiv.piCongrRight fun _ => g.toEquiv.symm).trans e0.symm)⟩

end FramedDeformation.AnnihilatorQuotientEquiv
end
end
section

open scoped Matrix Classical

noncomputable section
namespace FramedDeformation.DoubleCosetTestForm

variable {Γ : Type} [Group Γ] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem repOn_map {R A : Type} [CommRing R] [CommRing A] {V : Subgroup Γ} {τ : Γ → Matrix ι ι R}
    (hr : TameTaylorWilesSystems.RepOn V τ) (φ : R →+* A) : TameTaylorWilesSystems.RepOn V fun g => (τ g).map φ :=
  ⟨by simp [hr.1], fun a ha b hb => by simp only [hr.2 a ha b hb, Matrix.map_mul]⟩

theorem repOn_mono {A : Type} [CommRing A] {V W : Subgroup Γ} {τ : Γ → Matrix ι ι A}
    (hr : TameTaylorWilesSystems.RepOn W τ) (h : V ≤ W) : TameTaylorWilesSystems.RepOn V τ :=
  ⟨hr.1, fun a ha b hb => hr.2 a (h ha) b (h hb)⟩

theorem form_apply_mul_mul {A : Type} [CommRing A] {Δ V : Subgroup Γ} {τ : Γ → Matrix ι ι A} (hr : TameTaylorWilesSystems.RepOn V τ)
    {f : Γ → ι → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ V τ) {δ v : Γ} (hδ : δ ∈ Δ) (hv : v ∈ V) (y : Γ) :
    f (δ * y * v) = τ v⁻¹ *ᵥ f y := by
  rw [mul_assoc, hf.1 δ hδ, ← hf.2 v hv y, Matrix.mulVec_mulVec, ← hr.2 _ (inv_mem hv) _ hv, inv_mul_cancel,
    hr.1, Matrix.one_mulVec]

section neat
variable {Δ W : Subgroup Γ} (hN : ∀ x : Γ, W ⊓ Δ.map (MulAut.conj x).toMonoidHom = ⊥)
include hN

theorem uniq {y δ δ' w w' : Γ} (hδ : δ ∈ Δ) (hδ' : δ' ∈ Δ) (hw : w ∈ W) (hw' : w' ∈ W)
    (h : δ * y * w = δ' * y * w') : w = w' := by
  have e : w' * w⁻¹ = y⁻¹ * (δ'⁻¹ * δ) * y := by
    rw [show δ = δ' * y * w' * w⁻¹ * y⁻¹ by rw [← h]; group]; group
  have hm : w' * w⁻¹ ∈ W ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom := by
    refine Subgroup.mem_inf.2 ⟨mul_mem hw' (inv_mem hw), Subgroup.mem_map.2 ⟨δ'⁻¹ * δ, mul_mem (inv_mem hδ') hδ, ?_⟩⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    rw [e]
  rw [hN y⁻¹, Subgroup.mem_bot] at hm
  exact (mul_inv_eq_one.1 hm).symm

def testElement {A : Type} [CommRing A] (Δ W : Subgroup Γ) (τ : Γ → Matrix ι ι A) (y : Γ) (e : ι → A) : Γ → ι → A :=
  fun z => if h : ∃ δ ∈ Δ, ∃ w ∈ W, z = δ * y * w then τ (h.choose_spec.2.choose)⁻¹ *ᵥ e else 0

omit hN in
theorem tst_eq_zero_of_not_mem_doubleCoset {A : Type} [CommRing A] {τ : Γ → Matrix ι ι A} {y : Γ} {e : ι → A} {z : Γ}
    (h : ¬ ∃ δ ∈ Δ, ∃ w ∈ W, z = δ * y * w) : testElement Δ W τ y e z = 0 := by
  rw [testElement, dif_neg h]

theorem tst_eq_mulVec_of_eq_mul {A : Type} [CommRing A] {τ : Γ → Matrix ι ι A} {y : Γ} {e : ι → A} {δ w z : Γ}
    (hδ : δ ∈ Δ) (hw : w ∈ W) (hz : z = δ * y * w) : testElement Δ W τ y e z = τ w⁻¹ *ᵥ e := by
  have h : ∃ δ ∈ Δ, ∃ w ∈ W, z = δ * y * w := ⟨δ, hδ, w, hw, hz⟩
  rw [testElement, dif_pos h]
  rw [uniq hN h.choose_spec.1 hδ h.choose_spec.2.choose_spec.1 hw (h.choose_spec.2.choose_spec.2.symm.trans hz)]

theorem tst_mem_Fm {A : Type} [CommRing A] {τ : Γ → Matrix ι ι A} (hr : TameTaylorWilesSystems.RepOn W τ) (y : Γ) (e : ι → A) :
    testElement Δ W τ y e ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ W τ := by
  refine ⟨fun d hd z => ?_, fun u hu z => ?_⟩
  · by_cases h : ∃ δ ∈ Δ, ∃ w ∈ W, z = δ * y * w
    · obtain ⟨δ, hδ, w, hw, rfl⟩ := h
      rw [tst_eq_mulVec_of_eq_mul hN (mul_mem hd hδ) hw (by group), tst_eq_mulVec_of_eq_mul hN hδ hw rfl]
    · have h' : ¬ ∃ δ ∈ Δ, ∃ w ∈ W, d * z = δ * y * w := by
        rintro ⟨δ, hδ, w, hw, hz⟩
        exact h ⟨d⁻¹ * δ, mul_mem (inv_mem hd) hδ, w, hw, by
          calc z = d⁻¹ * (d * z) := by group
            _ = _ := by rw [hz]; group⟩
      rw [tst_eq_zero_of_not_mem_doubleCoset h, tst_eq_zero_of_not_mem_doubleCoset h']
  · by_cases h : ∃ δ ∈ Δ, ∃ w ∈ W, z = δ * y * w
    · obtain ⟨δ, hδ, w, hw, rfl⟩ := h
      rw [tst_eq_mulVec_of_eq_mul hN hδ (mul_mem hw hu) (by group), tst_eq_mulVec_of_eq_mul hN hδ hw rfl, Matrix.mulVec_mulVec,
        ← hr.2 u hu _ (inv_mem (mul_mem hw hu))]
      congr 2; group
    · have h' : ¬ ∃ δ ∈ Δ, ∃ w ∈ W, z * u = δ * y * w := by
        rintro ⟨δ, hδ, w, hw, hz⟩
        exact h ⟨δ, hδ, w * u⁻¹, mul_mem hw (inv_mem hu), by rw [← mul_assoc, ← hz]; group⟩
      rw [tst_eq_zero_of_not_mem_doubleCoset h, tst_eq_zero_of_not_mem_doubleCoset h', Matrix.mulVec_zero]
end neat
end DoubleCosetTestForm
end FramedDeformation
end
end
section

open scoped Matrix Classical

noncomputable section
namespace FramedDeformation.LevelRelationTransport
open FramedDeformation.DoubleCosetTestForm

variable {Γ : Type} [Group Γ] {ι : Type} [Fintype ι] [DecidableEq ι]

def rel (Δ V : Subgroup Γ) {n : ℕ} (y : Fin n → Γ) (k l : Fin n) : Prop := ∃ δ ∈ Δ, ∃ v ∈ V, y l = δ * y k * v

section rl
variable {Δ V : Subgroup Γ} {n : ℕ} {y : Fin n → Γ}
theorem rel_refl (k : Fin n) : rel Δ V y k k := ⟨1, one_mem _, 1, one_mem _, by group⟩
theorem rel_symm {k l : Fin n} (h : rel Δ V y k l) : rel Δ V y l k := by
  obtain ⟨δ, hδ, v, hv, e⟩ := h
  exact ⟨δ⁻¹, inv_mem hδ, v⁻¹, inv_mem hv, by rw [e]; group⟩
theorem rel_trans {k l t : Fin n} (h : rel Δ V y k l) (h' : rel Δ V y l t) : rel Δ V y k t := by
  obtain ⟨δ, hδ, v, hv, e⟩ := h
  obtain ⟨δ', hδ', v', hv', e'⟩ := h'
  exact ⟨δ' * δ, mul_mem hδ' hδ, v * v', mul_mem hv hv', by rw [e', e]; group⟩
end rl

def rep (Δ V : Subgroup Γ) {n : ℕ} (y : Fin n → Γ) (k : Fin n) : Fin n :=
  (Finset.univ.filter fun l => rel Δ V y l k).min' ⟨k, by simp [rel_refl]⟩

section rp
variable {Δ V : Subgroup Γ} {n : ℕ} {y : Fin n → Γ}
theorem rep_rel (k : Fin n) : rel Δ V y (rep Δ V y k) k := by
  have := Finset.min'_mem (Finset.univ.filter fun l => rel Δ V y l k) ⟨k, by simp [rel_refl]⟩
  exact (Finset.mem_filter.1 this).2
theorem rep_eq {k k' : Fin n} (h : rel Δ V y k k') : rep Δ V y k = rep Δ V y k' := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (by simp [rel_trans (rep_rel (Δ := Δ) (V := V) (y := y) k') (rel_symm h)])
  · exact Finset.min'_le _ _ (by simp [rel_trans (rep_rel (Δ := Δ) (V := V) (y := y) k) h])
theorem rep_rep (k : Fin n) : rep Δ V y (rep Δ V y k) = rep Δ V y k := rep_eq (rep_rel k)
end rp

theorem sum_mulVec' {R K : Type} [CommRing R] (s : Finset K) (c : K → ℤ) (N : K → Matrix ι ι R) (e : ι → R) :
    (∑ k ∈ s, c k • N k) *ᵥ e = ∑ k ∈ s, c k • (N k *ᵥ e) := by
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]
  congr 1; ext i; simp [Matrix.mulVec, dotProduct, Finset.smul_sum, mul_assoc]

theorem map_sum' {R S K : Type} [CommRing R] [CommRing S] (φ : R →+* S) (s : Finset K) (c : K → ℤ)
    (N : K → Matrix ι ι R) : (∑ k ∈ s, c k • N k).map φ = ∑ k ∈ s, c k • (N k).map φ := by
  change φ.mapMatrix _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => map_zsmul _ _ _

theorem mat_eq_zero {R : Type} [CommRing R] {M : Matrix ι ι R} (h : ∀ e : ι → R, M *ᵥ e = 0) : M = 0 := by
  ext a b
  have := congrFun (h (Pi.single b 1)) a
  simpa [Matrix.mulVec_single] using this

section main
variable {R0 Kf A : Type} [CommRing R0] [CommRing Kf] [CommRing A] {Δ V W : Subgroup Γ} {τ : Γ → Matrix ι ι R0}

theorem transport (j : R0 →+* Kf) (hj : Function.Injective j) (σ : R0 →+* A) (hVW : V ≤ W)
    (hN : ∀ x : Γ, W ⊓ Δ.map (MulAut.conj x).toMonoidHom = ⊥) (hr : TameTaylorWilesSystems.RepOn W τ) {n : ℕ} (y : Fin n → Γ)
    (c : Fin n → ℤ)
    (hsep : ∀ k l δ w, δ ∈ Δ → w ∈ W → y l = δ * y k * w → rel Δ V y k l)
    (hK : ∀ g ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ W (fun x => (τ x).map j), ∑ k, c k • g (y k) = 0) :
    ∀ f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ V (fun x => (τ x).map σ), ∑ k, c k • f (y k) = 0 := by
  intro f hf
  choose δs hδs us hus hy using fun k => rep_rel (Δ := Δ) (V := V) (y := y) k
  set r := rep Δ V y with hr_def
  let M : Fin n → Matrix ι ι R0 := fun l => ∑ k ∈ Finset.univ.filter (fun k => r k = l), c k • τ (us k)⁻¹
  have hM : ∀ l, M l = 0 := by
    intro l
    by_cases hl : ∃ k, r k = l
    · obtain ⟨k0, hk0⟩ := hl
      have hll : r l = l := by rw [← hk0]; exact rep_rep k0
      have hmap : (M l).map j = 0 := by
        refine mat_eq_zero fun e => ?_
        have h0 := hK _ (tst_mem_Fm hN (repOn_map hr j) (y l) e)
        rw [← h0, map_sum', sum_mulVec', Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with hk
        · rw [tst_eq_mulVec_of_eq_mul hN (hδs k) (hVW (hus k)) (by rw [hy k, hk])]
        · rw [tst_eq_zero_of_not_mem_doubleCoset, smul_zero]
          rintro ⟨δ, hδ, w, hw, hz⟩
          exact hk ((rep_eq (hsep l k δ w hδ hw hz)).symm.trans hll)
      ext a b
      apply hj
      simpa using congrFun (congrFun hmap a) b
    · simp only [not_exists] at hl
      exact Finset.sum_eq_zero fun k hk => absurd (Finset.mem_filter.1 hk).2 (hl k)
  have hrV := repOn_mono (repOn_map hr σ) hVW
  calc ∑ k, c k • f (y k) = ∑ k, c k • ((τ (us k)⁻¹).map σ *ᵥ f (y (r k))) :=
        Finset.sum_congr rfl fun k _ => by rw [hy k, form_apply_mul_mul hrV hf (hδs k) (hus k)]
    _ = ∑ l, ∑ k ∈ Finset.univ.filter (fun k => r k = l), c k • ((τ (us k)⁻¹).map σ *ᵥ f (y (r k))) :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ l, (M l).map σ *ᵥ f (y l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_sum', sum_mulVec']
        exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]
    _ = 0 := by simp [hM]
end main
end FramedDeformation.LevelRelationTransport
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.LevelSubgroupSeparation
open FramedDeformation.DoubleCosetTestForm FramedDeformation.LevelRelationTransport

theorem eventually_not_mem_congruenceSubgroup {K : Fld} [NumberField K] {w : TameTaylorWilesSystems.Pl K}
    {a : ℕ} {g : TameTaylorWilesSystems.Gv w a} (hg : g ≠ 1) : ∃ N, ∀ N' ≥ N, g ∉ TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ w a N' := by
  have h2 : T2Space (GL (Fin a) (TameTaylorWilesSystems.Fv w)) := inferInstance
  have : T1Space (TameTaylorWilesSystems.Gv w a) := @T2Space.t1Space (TameTaylorWilesSystems.Gv w a) _ h2
  have hO : ({g}ᶜ : Set (TameTaylorWilesSystems.Gv w a)) ∈ nhds (1 : TameTaylorWilesSystems.Gv w a) :=
    isOpen_compl_singleton.mem_nhds (fun h => hg (Set.mem_singleton_iff.1 h).symm)
  obtain ⟨N, hN⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL hO
  exact ⟨N, fun N' hN' hk => hN g (SymplecticTransfer.principalCongruenceSubgroupGL_anti hN' (TameTaylorWilesSystems.UnitaryFormTowers.principalCongruence_le_principalCongruenceGL N' hk)) rfl⟩

theorem congruenceSubgroup_le_maximalCompact {K : Fld} [NumberField K] (w : TameTaylorWilesSystems.Pl K)
    (a N : ℕ) : TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ w a N ≤ TameTaylorWilesSystems.Kx w a :=
  (Subgroup.closure_le _).2 fun _ hg => hg.1

variable {Γ : Type} [Group Γ]

theorem sep_ex {Δ U V : Subgroup Γ} (hN : ∀ x : Γ, U ⊓ Δ.map (MulAut.conj x).toMonoidHom = ⊥)
    (Wf : ℕ → Subgroup Γ) (hWU : ∀ N, Wf N ≤ U) (hcut : ∀ u ∈ U, u ∉ V → ∃ N0, ∀ N ≥ N0, u ∉ Wf N)
    {n : ℕ} (y : Fin n → Γ) :
    ∃ N, ∀ k l δ w, δ ∈ Δ → w ∈ Wf N → y l = δ * y k * w → rel Δ V y k l := by
  have hp : ∀ k l : Fin n, ∃ N0, ∀ N ≥ N0, ∀ δ w, δ ∈ Δ → w ∈ Wf N → y l = δ * y k * w → rel Δ V y k l := by
    intro k l
    by_cases h : ∃ δ ∈ Δ, ∃ w ∈ U, w ∉ V ∧ y l = δ * y k * w
    · obtain ⟨δ0, hδ0, w0, hw0, hv0, e0⟩ := h
      obtain ⟨N0, hN0⟩ := hcut w0 hw0 hv0
      refine ⟨N0, fun N hN1 δ w hδ hw e => absurd hw ?_⟩
      rw [← uniq hN hδ0 hδ hw0 (hWU N hw) (e0.symm.trans e)]
      exact hN0 N hN1
    · refine ⟨0, fun N _ δ w hδ hw e => ?_⟩
      by_cases hv : w ∈ V
      · exact ⟨δ, hδ, w, hv, e⟩
      · exact absurd ⟨δ, hδ, w, hWU N hw, hv, e⟩ h
  choose N0 hN0 using hp
  refine ⟨Finset.univ.sup fun p : Fin n × Fin n => N0 p.1 p.2, fun k l δ w hδ hw e => hN0 k l _ ?_ δ w hδ hw e⟩
  exact Finset.le_sup (f := fun p : Fin n × Fin n => N0 p.1 p.2) (Finset.mem_univ (k, l))
end FramedDeformation.LevelSubgroupSeparation
end
end
