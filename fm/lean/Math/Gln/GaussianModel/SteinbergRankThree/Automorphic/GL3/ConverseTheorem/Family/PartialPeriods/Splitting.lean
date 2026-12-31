import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.PartialPeriods.TwoVariableAction
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.PartialPeriods.Gluing

noncomputable section
namespace AutomorphicGLn.Family.Orthogonal
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse MvPolynomial Finset

variable {k : Type} [Field k] [NumberField k] {n r m p₀ : ℕ} {v : Place k} {ψ : AddChar (Adele k) Circle}

def factor (m : ℕ) (v : Place k) : ℂ := (√(ResidueFieldSize v) ^ m / √(ResidueFieldSize v) : ℝ)

def parts (m : ℕ) (b : Poly k) : MvPolynomial (Power k) (Poly k) := coprod (fun x => factor m x.1 ^ (x.2 : ℕ)) b

def onShort (e : r + (m + 1) = n) (f : G k n → ℂ) (z : Fin r → Adele k) (h : G k r) (b : Poly k) (g : G k (m + 1)) : ℂ :=
  act b (reduced e f z · g) h

theorem not_dvd_sq (hp : p₀.Prime) (hv : below v ≠ p₀) : ¬below v ∣ p₀ ^ 2 :=
  fun h => hv (Nat.prime_eq_prime_of_dvd_pow (prime_below v) hp h)

theorem fixed_of_level {f : G k n → ℂ} (hf : Fixed (PrincipalCongruenceAdelic k n (p₀ ^ 2)) f) (hp : p₀.Prime) (hv : below v ≠ p₀) :
    Fixed (congruence n {v} 0) f :=
  fun a ha => hf a (Cong_le_principalCongruenceAdelic (S := {v}) (by simpa using not_dvd_sq hp hv) ha)

structure IsLarge (p₀ : ℕ) (ψ : AddChar (Adele k) Circle) (e : r + (m + 1) = n) (w : ℝ) (S : Set (Place k)) : Prop where
  prime : p₀.Prime
  ne : ∀ v ∈ S, below v ≠ p₀
  primitive : ∀ v ∈ S, ∀ y f, IsTest p₀ ψ y f → ∀ h z g, w ≤ absDet g → sharp e f (frame e h z g) ≠ 0 → IsPrimitive v g

theorem degLE_sum (B : Poly k) : HasDegreeLE (∑ a ∈ B.support, monomialDegree a) B :=
  fun _ => single_le_sum fun a _ => monomialDegree_nonneg a

variable [IsImaginaryQuadratic k] {e : r + (m + 1) = n} {w y : ℝ} {S : Set (Place k)} {z : Fin r → Adele k} {f : G k n → ℂ}

theorem reduced_mem (hS : IsLarge p₀ ψ e w S) (hz : ∀ v ∈ S, ∀ j, (z j).2 v = 0) (hf : IsTest p₀ ψ y f) :
    reduced e f z ∈ Two r (m + 1) S := by
  refine fun v hv => ⟨fun g a ha h => ?_, fun h => fixed_of_level (fixed_level_reduced e hf.level z h) hS.prime (hS.ne v hv)⟩
  have := fixed_sharp e hf.level (block e a 0 1) (block_mem_principalCongruenceAdelic e a 0 1
    (Cong_le_principalCongruenceAdelic (S := {v}) (by simpa using not_dvd_sq hS.prime (hS.ne v hv)) ha)
    (fun _ _ => ⟨rfl, fun _ => by simp⟩) (one_mem _)) (frame e h z g)
  rw [frame_mul_block, vecMul_eq_self (mem_Cong_single.1 ha).1 (hz v hv), mul_one] at this
  simp only [reduced, this]

theorem reduced_act (hr : 1 ≤ r) (hS : IsLarge p₀ ψ e w S) (hz : ∀ v ∈ S, ∀ j, (z j).2 v = 0) {B : Poly k}
    (hB : B ∈ inPrimes S) (hf : IsTest p₀ ψ y f) (h g) (hg : w ≤ absDet g) : reduced e (act B f) z h g =
      (twoHom (twoSets (factor m) B) (⟨reduced e f z, reduced_mem hS hz hf⟩ : Two r (m + 1) S)).1 h g := by
  let Rel (f : G k n → ℂ) (Φ : Two r (m + 1) S) := ∀ h g, w ≤ absDet g → reduced e f z h g = Φ.1 h g
  have test {B : Poly k} (hB : B ∈ inPrimes S) {y} {f : G k n → ℂ} (hf : IsTest p₀ ψ y f) :=
    hf.act hS.prime (fun x hx => hS.ne _ (mem_inPrimes.1 hB x hx)) (degLE_sum B)
  have fix {y} {f : G k n → ℂ} (hf : IsTest p₀ ψ y f) (v) (hv : v ∈ S) := fixed_of_level hf.level hS.prime (hS.ne v hv)
  let A : Subalgebra ℂ (Poly k) :=
    { carrier := {B | B ∈ inPrimes S ∧ ∀ y f Φ, IsTest p₀ ψ y f → Rel f Φ → Rel (act B f) (twoHom (twoSets (factor m) B) Φ)}
      mul_mem' := fun {B B'} h h' => ⟨mul_mem h.1 h'.1, fun y f Φ hf rel => by
        rw [act_mul (unram_of_mem h.1 (fix hf)) (unram_of_mem h'.1 (fix hf)), map_mul, map_mul]
        exact h.2 _ _ _ (test h'.1 hf) (h'.2 _ _ _ hf rel)⟩
      add_mem' := fun {B B'} h h' => ⟨add_mem h.1 h'.1, fun y f Φ hf rel x g hg => by
        rw [act_add, map_add, map_add, reduced, sharp_add e (test h.1 hf).compactWhittaker (test h'.1 hf).compactWhittaker,
          Pi.add_apply, add_mul]
        exact congrArg₂ (· + ·) (h.2 _ _ _ hf rel x g hg) (h'.2 _ _ _ hf rel x g hg)⟩
      algebraMap_mem' := fun c => ⟨algebraMap_mem _ _, fun y f Φ hf rel x g hg => by
        rw [AlgHom.commutes, AlgHom.commutes, algebraMap_eq, act_C, reduced, sharp_smul, Pi.smul_apply, smul_mul_assoc]
        exact congrArg (c • ·) (rel x g hg)⟩ }
  have step (v) (hv : v ∈ S) (j) : complete v j ∈ A := by
    have mem := complete_mem (powerSum_mem_inPrimes hv)
    refine ⟨mem j, fun y f Φ hf rel h g hg => ?_⟩
    rw [reduced, sharp_act e hf.compactWhittaker, act_complete (fixed_sharp e (fix hf v hv)),
      heckeT_sharp e hr hf (not_dvd_sq hS.prime (hS.ne v hv)) (hz v hv)
        fun h z g' hg' => hS.primitive v hv y f hf h z g' (hg.trans hg'),
      twoSets_complete, map_sum, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, map_mul, twoHom_inl (mem _), twoHom_inr (mem _)]
    refine congrArg (factor m v ^ i * ·) ?_
    change _ = act (complete v i) ((rightEnd (complete v (j - i)) Φ).1 · g) h
    rw [act_complete (((rightEnd _ Φ).2 v hv).1 g)]
    refine congrArg (heckeT v i · h) (funext fun h => ?_)
    change _ = act _ (Φ.1 h) g
    obtain ⟨R, hR, eq⟩ := exists_isReps (m + 1) v (j - i)
    rw [act_complete ((Φ.2 v hv).2 h), eq, eq]
    refine congrArg _ (sum_congr rfl fun a ha => rel _ _ (hg.trans ?_))
    rw [absDet_mul, absDet_inv, absDet_of_mem_orderSet (hR.mem a ha), inv_inv]
    exact le_mul_of_one_le_right (absDet_pos g).le (one_le_pow₀ (by exact_mod_cast one_le_two.trans (two_le_placeNorm₃ v)))
  have le : inPrimes S ≤ A := Algebra.adjoin_le <| by
    rintro _ ⟨⟨v, j, hj⟩, hx, rfl⟩
    simpa [powerSum, hj] using powerSum_mem (step v hx) j
  exact (le hB).2 y f _ hf (fun _ _ _ => rfl) h g hg

theorem reduced_normal (hr : 1 ≤ r) (hS : IsLarge p₀ ψ e w S) (hz : ∀ v ∈ S, ∀ j, (z j).2 v = 0) {b : Poly k}
    (hb : normal b ∈ inPrimes S) (h₁ : ∀ a, (parts m b).coeff a ∈ inPrimes S)
    (h₂ : ∀ a ∈ (parts m b).support, normal (monomial a 1) ∈ inPrimes S) (hf : IsTest p₀ ψ y f) (h g) (hg : w ≤ absDet g) :
    reduced e (act (normal b) f) z h g =
      ∑ a ∈ (parts m b).support, act (normal (monomial a 1)) (onShort e f z h ((parts m b).coeff a)) g := by
  rw [reduced_act hr hS hz hb hf h g hg, twoSets_normal, ← parts, map_sum, LinearMap.sum_apply, Submodule.coe_sum,
    Finset.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun a ha => ?_
  rw [map_mul, twoHom_inl (h₁ a), twoHom_inr (h₂ a ha)]
  rfl

theorem exists_zero_at (hS : IsLarge p₀ ψ e w S) (int : ∀ j, IsInt (z j)) : ∃ z' : Fin r → Adele k,
    (∀ v ∈ S, ∀ j, (z' j).2 v = 0) ∧ ∀ y f, IsTest p₀ ψ y f → ∀ h g, w ≤ absDet g → reduced e f z h g = reduced e f z' h g := by
  classical
  refine ⟨fun j => z j - idem (some '' S) * z j, fun v hv j => by simp [hv], fun y f hf h g hg => ?_⟩
  by_cases! h0 : ∀ z, sharp e f (frame e h z g) = 0
  · simp only [reduced, h0]
  obtain ⟨z₀, h0⟩ := h0
  refine congrArg (· * _) (sharp_frame_eq e hf.level ?_ ?_ ?_) <;> simp only [sub_sub_cancel]
  · simp
  · intro j v
    by_cases hv : v ∈ S <;> simp [hv, int j v]
  · intro j v ne
    have hv : v ∈ S := by by_contra hv; simp [hv] at ne
    exact ⟨not_dvd_sq hS.prime (hS.ne v hv), hS.primitive v hv y f hf h z₀ g hg h0⟩

end AutomorphicGLn.Family.Orthogonal
