import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum
import Gln.Reciprocity.RegularWeight.Families.Patching.KonigLemma
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.FullComponents
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.DepthIdeals
section

noncomputable section
namespace ChangeOfWeight
namespace T
def initialIndicator (m k : ℕ) : Fin m → ℕ := fun j => if (j : ℕ) < k then 1 else 0

def unnormalizedHeckeOp {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ)
    {m : ℕ} (nv : Tp → A) (expT : (Fin m → ℕ) → Tp) (e : Fin m → ℕ) : 𝔇.Tr p :=
  𝔇.alg p (nv (expT e)) * 𝔇.utT p (expT e)

def IntertwinerRelations : Prop := ∀ (A Δ Tp : Type) [CommRing A] [Monoid Δ] [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  (p m : ℕ) [Fact p.Prime] (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (expT : (Fin m → ℕ) → Tp) (V : ProfiniteCoefficientModule A Δ)
  (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X) (nv : Tp → A) (i : Fin m) (hi : (i : ℕ) + 1 < m)
  (K Gp' : Type) [Field K] [Group Gp'] (L : EichlerShimuraIwahori.IwahoriHeckeStatements.DiscretelyValuedFieldData K) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')),
  𝔇.IwG.map ι.toMonoidHom = (EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m).prod IwG' → (∃ f, 0 < f ∧ L.q = p ^ f) →
  (∀ e, Antitone e → ∀ g : 𝔇.Gp, (∃ δ', 𝔇.cls δ' = expT e ∧ 𝔇.emb δ' = g) ↔
    ∃ a ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m, ∃ b ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m,
      (ι g).1 = a * EichlerShimuraIwahori.IwahoriHeckeStatements.diagonalUnitGL m (fun j => L.ϖ ^ e j) * b ∧ (ι g).2 ∈ IwG') →
  (∀ g : 𝔇.Gp, EichlerShimuraIwahori.IwahoriHeckeStatements.hasIntegralEntries₂ L m ((ι g).1 : Matrix (Fin m) (Fin m) K) → (ι g).2 ∈ IwG' → g ∈ Mo) →
  (∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') → nv 1 = 1 →
  (∀ t, ∃ N : ℕ, nv t ∣ (p : A) ^ N) →
  (∃ (c : A) (N : ℕ), c ∣ (p : A) ^ N ∧ ∀ g : Mo, ι g = (EichlerShimuraIwahori.IwahoriHeckeStatements.diagonalUnitGL m (fun _ => L.ϖ), 1) → ∀ v, ρ g v = c • v) →
  (∀ (g : Mo) k, ∀ v ∈ V.F k, ρ g v ∈ V.F k) →
  Function.Injective 𝔇.emb → (∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ') →
  (∀ t, {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite) →
  (∀ f : 𝔇.Tr p, ∃ g ∈ Subring.closure (PrimeToPHeckeImage 𝔇 p ∪ Set.range (𝔇.utT p)), ∃ N : ℕ,
    ∀ j (v : 𝒦.K j V), (((p : ℕ) : 𝔇.Tr p) ^ N * f) • v = g • v) →
  (∀ j (v : 𝒦.K j V), 𝔇.utT p 1 • v = v) →
  (∀ j, IsFiniteAfterInvertingP (𝔇.alg p) p (𝒦.K j V)) →
  (∀ t, ∃ e, Antitone e ∧ ∃ t', (∀ j (v : 𝒦.K j V), (𝔇.utT p t - 𝔇.utT p (expT e) * 𝔇.utT p t') • v = 0) ∧
    ∀ δ', 𝔇.cls δ' = t' → (ι (𝔇.emb δ')).1 ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m) →
  (∀ (M : ProfiniteCoefficientModule A Δ) j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr p]
      LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 M j))) →
  ∃ (S : Subring (𝔇.Tr p)) (τ : ∀ j, 𝒦.K j V →+ 𝒦.K j V),
    (∀ f ∈ PrimeToPHeckeImage 𝔇 p, f ∈ S) ∧
    (∀ t', (∀ δ', 𝔇.cls δ' = t' → (ι (𝔇.emb δ')).1 ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m) → 𝔇.utT p t' ∈ S) ∧
    (L.q : 𝔇.Tr p) * unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m i) * unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m (i + 2)) ∈ S ∧
    (∀ s ∈ S, ∀ j (v : 𝒦.K j V), τ j (s • v) = s • τ j v) ∧
    (∀ f : 𝔇.Tr p, ∃ g : Polynomial S, ∀ j (v : 𝒦.K j V),
      f • v = Polynomial.aeval (unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m (i + 1))) g • v) ∧
    (∀ e, Antitone e → ∃ s ∈ S, ∀ j (v : 𝒦.K j V), unnormalizedHeckeOp 𝔇 p nv expT e • v =
      (s * unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m (i + 1)) ^ (e i - e ⟨i + 1, hi⟩)) • v) ∧
    (∀ j (v : 𝒦.K j V), unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m (i + 1)) • τ j (unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m (i + 1)) • v) =
      ((L.q : 𝔇.Tr p) * unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m i) * unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m (i + 2))) • τ j v) ∧
    (∀ j (v : 𝒦.K j V),
      ((L.q : 𝔇.Tr p) * unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m i) * unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m (i + 2)) *
        unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m (i + 1)) ^ 2) • τ j (τ j v) =
      (((L.q : 𝔇.Tr p) * ((L.q : 𝔇.Tr p) * unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m i) *
            unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m (i + 2))) - unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m (i + 1)) ^ 2) *
        ((L.q : 𝔇.Tr p) * unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m (i + 1)) ^ 2 -
          (L.q : 𝔇.Tr p) * unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m i) * unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m (i + 2)))) • v) ∧
    (∃ y : 𝔇.Tr p, ∀ j (v : 𝒦.K j V), (unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m (i + 1)) * y) • v = v) ∧
    (∃ y : 𝔇.Tr p, ∀ j (v : 𝒦.K j V),
      ((L.q : 𝔇.Tr p) * unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m i) * unnormalizedHeckeOp 𝔇 p nv expT (initialIndicator m (i + 2)) * y) • v = v) ∧
    (∀ f : 𝔇.Tr p, ∃ P : Polynomial S, P.Monic ∧ ∀ j (v : 𝒦.K j V), Polynomial.aeval f P • v = 0)
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace AdjacentRelabelling

theorem lgZero {T : Type} [CommRing T] (P : Ideal T) [P.IsPrime] (M : Type) [AddCommGroup M]
    [Module T M] (f : T) (hf : f ∉ P) (hk : ∀ v : M, f • v = 0) : lgP P M = 0 := by
  unfold lgP
  rw [Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]
  intro v
  exact ⟨f, hf, hk v⟩

theorem annMem {T : Type} [CommRing T] (P : Ideal T) [P.IsPrime] (M : ℕ → Type) [∀ j, AddCommGroup (M j)]
    [∀ j, Module T (M j)] (f : T) (hk : ∀ j (v : M j), f • v = 0) (j₀ : ℕ) (h : lgP P (M j₀) ≠ 0) :
    f ∈ P := by
  by_contra hf
  exact h (lgZero P (M j₀) f hf (hk j₀))

theorem zRev {T F : Type} [CommRing T] [Field F] (S : Subring T) (z : T →+* F) (x π : T) (d : ℕ)
    (g : Polynomial S) (hd : g.natDegree ≤ d) (hx : z x ≠ 0) :
    z (ChangeOfWeight.T.reversedHomogenization S x π d g) = z x ^ d * g.eval₂ (z.comp S.subtype) (z π / z x) := by
  unfold ChangeOfWeight.T.reversedHomogenization
  rw [map_sum, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hp : z x ^ d = z x ^ (d - k) * z x ^ k := by rw [← pow_add, Nat.sub_add_cancel hk']
  rw [map_mul, map_mul, map_pow, map_pow, div_pow, hp, RingHom.comp_apply, Subring.coe_subtype]
  field_simp

theorem prodInd {F : Type} [CommMonoid F] {m : ℕ} (Θ : Fin m → F) (k : ℕ) (hk : k < m) :
    ∏ j, Θ j ^ ChangeOfWeight.T.initialIndicator m (k + 1) j = (∏ j, Θ j ^ ChangeOfWeight.T.initialIndicator m k j) * Θ ⟨k, hk⟩ := by
  have h1 : Θ ⟨k, hk⟩ = ∏ j, (if j = ⟨k, hk⟩ then Θ j else 1) := by
    rw [Finset.prod_ite_eq']; simp
  rw [h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold ChangeOfWeight.T.initialIndicator
  by_cases hj : j = ⟨k, hk⟩
  · subst hj; simp
  · have hj' : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
    rw [if_neg hj, mul_one]
    by_cases h2 : (j : ℕ) < k
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

theorem indAnti (m k : ℕ) : Antitone (T.initialIndicator m k) := by
  intro a b hab
  unfold ChangeOfWeight.T.initialIndicator
  have : (a : ℕ) ≤ b := hab
  split_ifs <;> omega

end AdjacentRelabelling
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace AdjacentRelabelling

section
variable {T F : Type} [CommRing T] [Field F] (M : ℕ → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module T (M j)]
  (S : Subring T) (x π : T) (ξ ξ' : Ideal T) [ξ'.IsPrime] (z : T →+* F)

theorem evKill (hξz : ξ ≤ RingHom.ker z) (hx : z x ≠ 0)
    (hchar : ∀ (g : Polynomial S) (d : ℕ), g.natDegree ≤ d → (Polynomial.aeval x g ∈ ξ' ↔ ChangeOfWeight.T.reversedHomogenization S x π d g ∈ ξ))
    (j₀ : ℕ) (hj₀ : lgP ξ' (M j₀) ≠ 0) (g : Polynomial S) (hg : ∀ j (v : M j), Polynomial.aeval x g • v = 0) :
    g.eval₂ (z.comp S.subtype) (z π / z x) = 0 := by
  have h1 : Polynomial.aeval x g ∈ ξ' := annMem ξ' M _ hg j₀ hj₀
  have h2 := hξz ((hchar g g.natDegree le_rfl).mp h1)
  rw [RingHom.mem_ker, zRev S z x π _ g le_rfl hx] at h2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hx)

theorem evEq (hξz : ξ ≤ RingHom.ker z) (hx : z x ≠ 0)
    (hchar : ∀ (g : Polynomial S) (d : ℕ), g.natDegree ≤ d → (Polynomial.aeval x g ∈ ξ' ↔ ChangeOfWeight.T.reversedHomogenization S x π d g ∈ ξ))
    (j₀ : ℕ) (hj₀ : lgP ξ' (M j₀) ≠ 0) (g h : Polynomial S)
    (hgh : ∀ j (v : M j), Polynomial.aeval x g • v = Polynomial.aeval x h • v) :
    g.eval₂ (z.comp S.subtype) (z π / z x) = h.eval₂ (z.comp S.subtype) (z π / z x) := by
  have := evKill M S x π ξ ξ' z hξz hx hchar j₀ hj₀ (g - h) fun j v => by
    rw [map_sub, sub_smul, hgh, sub_self]
  rw [Polynomial.eval₂_sub, sub_eq_zero] at this
  exact this

theorem zPrime (hgen : ∀ f : T, ∃ g : Polynomial S, ∀ j (v : M j), f • v = Polynomial.aeval x g • v)
    (hξz : ξ ≤ RingHom.ker z) (hx : z x ≠ 0)
    (hchar : ∀ (g : Polynomial S) (d : ℕ), g.natDegree ≤ d → (Polynomial.aeval x g ∈ ξ' ↔ ChangeOfWeight.T.reversedHomogenization S x π d g ∈ ξ))
    (j₀ : ℕ) (hj₀ : lgP ξ' (M j₀) ≠ 0) :
    ∃ z' : T →+* F, ξ' ≤ RingHom.ker z' ∧ ∀ (f : T) (g : Polynomial S),
      (∀ j (v : M j), f • v = Polynomial.aeval x g • v) → z' f = g.eval₂ (z.comp S.subtype) (z π / z x) := by
  classical
  let G : T → Polynomial S := fun f => Classical.choose (hgen f)
  have hG : ∀ f j (v : M j), f • v = Polynomial.aeval x (G f) • v := fun f => Classical.choose_spec (hgen f)
  let ev : T → F := fun f => (G f).eval₂ (z.comp S.subtype) (z π / z x)
  have hev : ∀ (f : T) (g : Polynomial S), (∀ j (v : M j), f • v = Polynomial.aeval x g • v) →
      ev f = g.eval₂ (z.comp S.subtype) (z π / z x) := fun f g hg =>
    evEq M S x π ξ ξ' z hξz hx hchar j₀ hj₀ _ _ fun j v => by rw [← hG, hg]
  let z' : T →+* F :=
    { toFun := ev
      map_one' := by
        rw [hev 1 1 fun j v => by rw [map_one]]
        exact Polynomial.eval₂_one _ _
      map_mul' := fun a b => by
        rw [hev (a * b) (G a * G b) fun j v => by rw [map_mul, mul_smul, mul_smul, ← hG, ← hG],
          Polynomial.eval₂_mul]
      map_zero' := by
        rw [hev 0 0 fun j v => by rw [map_zero]]
        exact Polynomial.eval₂_zero _ _
      map_add' := fun a b => by
        rw [hev (a + b) (G a + G b) fun j v => by rw [map_add, add_smul, add_smul, ← hG, ← hG],
          Polynomial.eval₂_add] }
  refine ⟨z', fun f hf => ?_, hev⟩
  rw [RingHom.mem_ker]
  show ev f = 0
  have h1 : Polynomial.aeval x (G f) ∈ ξ' := by
    have h0 : Polynomial.aeval x (G f) - f ∈ ξ' :=
      annMem ξ' M _ (fun j v => by rw [sub_smul, ← hG, sub_self]) j₀ hj₀
    have := ξ'.add_mem h0 hf
    rwa [sub_add_cancel] at this
  have h2 := hξz ((hchar (G f) (G f).natDegree le_rfl).mp h1)
  rw [RingHom.mem_ker, zRev S z x π _ _ le_rfl hx] at h2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hx)
end

end AdjacentRelabelling
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace AdjacentRelabelling

theorem suppOfChi {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (ξ : Ideal T) [ξ.IsPrime] (a : Ob)
    (h : 𝒦.chi ξ a ≠ 0) : ∃ j, lgP ξ (𝒦.K j a) ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  apply h
  unfold DeltaFunctor.chi alternatingLength
  apply Finset.sum_eq_zero
  intro k _
  rw [hc k]
  simp

theorem zUnit {T F : Type} [CommRing T] [Field F] (M : ℕ → Type) [∀ j, AddCommGroup (M j)]
    [∀ j, Module T (M j)] (ξ : Ideal T) [ξ.IsPrime] (z : T →+* F) (hξz : ξ ≤ RingHom.ker z) (j₀ : ℕ)
    (hj₀ : lgP ξ (M j₀) ≠ 0) (x y : T) (hy : ∀ j (v : M j), (x * y) • v = v) : z x ≠ 0 := by
  have h1 : x * y - 1 ∈ ξ := annMem ξ M _ (fun j v => by rw [sub_smul, hy, one_smul, sub_self]) j₀ hj₀
  have h2 := hξz h1
  rw [RingHom.mem_ker, map_sub, map_mul, map_one, sub_eq_zero] at h2
  intro h0
  rw [h0, zero_mul] at h2
  exact zero_ne_one h2

theorem zAct {T F : Type} [CommRing T] [Field F] (M : ℕ → Type) [∀ j, AddCommGroup (M j)]
    [∀ j, Module T (M j)] (ξ : Ideal T) [ξ.IsPrime] (z : T →+* F) (hξz : ξ ≤ RingHom.ker z) (j₀ : ℕ)
    (hj₀ : lgP ξ (M j₀) ≠ 0) (a b : T) (hab : ∀ j (v : M j), a • v = b • v) : z a = z b := by
  have h1 : a - b ∈ ξ := annMem ξ M _ (fun j v => by rw [sub_smul, hab, sub_self]) j₀ hj₀
  have h2 := hξz h1
  rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at h2

end AdjacentRelabelling
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IndicatorCocharacter
set_option linter.unusedSectionVars false

theorem initialIndicator_anti (m k : ℕ) : Antitone (T.initialIndicator m k) := by
  intro a b hab
  unfold T.initialIndicator
  split_ifs with h1 h2 <;> first | omega | (have : (a : ℕ) ≤ b := hab; omega)

def positiveEntryCount {m : ℕ} (e : Fin m → ℕ) : ℕ := (Finset.univ.filter fun a => 0 < e a).sup fun a => (a : ℕ) + 1

theorem pos_iff {m : ℕ} {e : Fin m → ℕ} (he : Antitone e) (a : Fin m) : 0 < e a ↔ (a : ℕ) < positiveEntryCount e := by
  unfold positiveEntryCount
  constructor
  · intro h
    have := Finset.le_sup (f := fun a : Fin m => (a : ℕ) + 1) (s := Finset.univ.filter fun a => 0 < e a) (b := a) (by simp [h])
    omega
  · intro h
    obtain ⟨b, hb, hab⟩ := (Finset.lt_sup_iff).mp h
    have hb' := (Finset.mem_filter.mp hb).2
    have hab' : (a : ℕ) < b + 1 := hab
    have : a ≤ b := Fin.le_iff_val_le_val.mpr (by omega)
    exact lt_of_lt_of_le hb' (he this)

theorem positiveEntryCount_le {m : ℕ} (e : Fin m → ℕ) : positiveEntryCount e ≤ m := by
  unfold positiveEntryCount
  exact Finset.sup_le fun a _ => by have := a.2; omega

section
variable {Rg : Type} [CommRing Rg] {N : ℕ → Type} [∀ j, AddCommGroup (N j)] [∀ j, Module Rg (N j)]

theorem dom_split {m : ℕ} (i : Fin m) (hi : (i : ℕ) + 1 < m) (w : (Fin m → ℕ) → Rg) (S : Subring Rg)
    (hw0 : ∀ j (v : N j), w 0 • v = v)
    (hmul : ∀ e e', Antitone e → Antitone e' → ∀ j (v : N j), w (e + e') • v = w e • w e' • v)
    (hS : ∀ k, 1 ≤ k → k ≤ m → k ≠ (i : ℕ) + 1 → w (T.initialIndicator m k) ∈ S) :
    ∀ e, Antitone e → ∃ s ∈ S, ∀ j (v : N j),
      w e • v = (s * w (T.initialIndicator m ((i : ℕ) + 1)) ^ (e i - e ⟨(i : ℕ) + 1, hi⟩)) • v := by
  intro e
  induction' hs : ∑ a, e a using Nat.strong_induction_on with n ih generalizing e
  intro he
  by_cases h0 : e = 0
  · subst h0
    refine ⟨1, S.one_mem, fun j v => ?_⟩
    simp [hw0]
  set k := positiveEntryCount e with hk
  have hpos := pos_iff he
  have hk1 : 1 ≤ k := by
    by_contra hc
    apply h0; funext a
    have := (hpos a).not.mpr (by omega)
    simp only [Pi.zero_apply]; omega
  have hkm : k ≤ m := positiveEntryCount_le e
  set e' : Fin m → ℕ := fun a => e a - T.initialIndicator m k a with he'd
  have hee : e = e' + T.initialIndicator m k := by
    funext a
    simp only [Pi.add_apply, he'd, T.initialIndicator]
    have := hpos a
    split_ifs with h <;> omega
  have he' : Antitone e' := by
    intro a b hab
    have h1 := he hab
    have ha := hpos a
    have hb := hpos b
    have : (a : ℕ) ≤ b := hab
    simp only [he'd, T.initialIndicator]
    split_ifs <;> omega
  have hlt : ∑ a, e' a < n := by
    rw [← hs]
    have hm0 : 0 < m := by omega
    refine Finset.sum_lt_sum (fun a _ => by simp only [he'd]; omega) ⟨⟨0, hm0⟩, Finset.mem_univ _, ?_⟩
    have : 0 < e ⟨0, hm0⟩ := (hpos _).mpr (by simp; omega)
    simp only [he'd, T.initialIndicator]
    split_ifs <;> omega
  obtain ⟨s', hs', hact⟩ := ih _ hlt e' rfl he'
  have hi1 : (i : ℕ) < m := by omega
  have ei : 0 < e i ↔ (i : ℕ) < positiveEntryCount e := hpos i
  have ei1 : 0 < e ⟨(i : ℕ) + 1, hi⟩ ↔ (i : ℕ) + 1 < positiveEntryCount e := hpos ⟨(i : ℕ) + 1, hi⟩
  have eanti := he (show i ≤ ⟨(i : ℕ) + 1, hi⟩ from Fin.le_iff_val_le_val.mpr (by simp))
  by_cases hki : k = (i : ℕ) + 1
  · refine ⟨s', hs', fun j v => ?_⟩
    conv_lhs => rw [hee]
    rw [hmul e' _ he' (initialIndicator_anti m k), hact, hki, smul_smul]
    congr 1
    have hexp : e i - e ⟨(i : ℕ) + 1, hi⟩ = (e' i - e' ⟨(i : ℕ) + 1, hi⟩) + 1 := by
      simp only [he'd, T.initialIndicator, Fin.val_mk]
      split_ifs <;> omega
    rw [hexp, pow_succ]; ring
  · refine ⟨s' * w (T.initialIndicator m k), S.mul_mem hs' (hS k hk1 hkm hki), fun j v => ?_⟩
    conv_lhs => rw [hee]
    rw [hmul e' _ he' (initialIndicator_anti m k), hact, smul_smul]
    have hexp : e i - e ⟨(i : ℕ) + 1, hi⟩ = e' i - e' ⟨(i : ℕ) + 1, hi⟩ := by
      simp only [he'd, T.initialIndicator, Fin.val_mk]
      split_ifs <;> omega
    rw [hexp]
    congr 1; ring
end
end IndicatorCocharacter
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries

namespace ChangeOfWeight

theorem iterDensHolds : ChangeOfWeight.T.IterDens := by
  intro l _ E ϖ d M sq fd hU htri hne hlim f hf
  have hϖ : (ϖ : Ql l) ≠ 0 := fun h0 => by
    obtain ⟨c, hc⟩ := hU.2 (l : OE E) LocalLiftingRing.norm_natCast_coefficientRing_lt_one
    have := congrArg (fun o : OE E => (o : Ql l)) hc
    push_cast at this
    rw [h0, zero_mul] at this
    exact LocalLiftingRing.l_ne this
  obtain ⟨n, b, hb, hsq, hev⟩ := IteratedDivisionRestriction.iterStep fd ϖ hϖ M sq htri hne hlim f hf d le_rfl
  have hT : Finset.univ.filter (fun j : Fin d => j.val < d) = Finset.univ := by
    ext j; simp
  rw [hT] at hev
  obtain ⟨y, hy, hyf⟩ := IteratedDivisionRestriction.ptEv fd b hb f hev
  exact ⟨n, y, fun j => by rw [hy]; exact hsq j j.isLt, hyf⟩

theorem densSHolds : ChangeOfWeight.T.DensityOverDenseParameters := by
  intro l _ E k d B φ S fd hB hinj hfin hS x hx
  let _ : Algebra (PolarisedDeformation.PS E (k + d)) B.R := (φ : PolarisedDeformation.PS E (k + d) →+* B.R).toAlgebra
  have : Module.Finite (PolarisedDeformation.PS E (k + d)) B.R := hfin
  have hint : IsIntegral (PolarisedDeformation.PS E (k + d)) x := Algebra.IsIntegral.isIntegral x
  have hbot := Ideal.comap_ne_bot_of_integral_mem hx (Ideal.mem_span_singleton_self x) hint
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 ha)
  have hl : ((l : OE E) : Ql l) ≠ 0 := by push_cast; exact LocalLiftingRing.l_ne
  have hS0 := IteratedDivisionRestriction.skInfR (E := E) one_pos (fun n => (l : OE E) ^ (n + 1))
    (fun n h0 => hl (by have := congrArg (fun o : OE E => (o : Ql l)) h0
                        push_cast at this ⊢; exact pow_eq_zero_iff (Nat.succ_ne_zero n) |>.1 this))
    (by
      have h1 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (LocalLiftingRing.norm_natCast_coefficientRing_lt_one (E := E))
      have h2 := h1.comp (Filter.tendsto_add_atTop_nat 1)
      refine h2.congr fun n => ?_
      simp only [Function.comp_apply]; push_cast; rfl)
  set S0 : Set (OE E) := {t : OE E | ∃ n, (l : OE E) ^ (n + 1) = t ∧ ‖(t : Ql l)‖ < 1}
  have hsm : ∀ t ∈ S0, ‖(t : Ql l)‖ < 1 := fun t ht => by obtain ⟨_, _, h⟩ := ht; exact h
  obtain ⟨b, hbS, hb⟩ := PowerSeriesActions.exists_evalSet_ne_zero fd (fun _ : Fin (k + d) => S0) (fun _ => hS0)
    (fun _ => hsm) ha0 (Finset.univ.image (Fin.natAdd k : Fin d → Fin (k + d)))
  obtain ⟨ρ, hρX, hρa⟩ := IteratedDivisionRestriction.restr fd b (fun j => hsm _ (hbS j)) a hb
  obtain ⟨y, hyS, hy⟩ := hS (ρ a) hρa
  obtain ⟨w, hw⟩ := PowerSeriesActions.liftPt φ hinj hfin ((Algebra.ofId (OE E) (Ql l)).comp (y.comp ρ))
  refine ⟨w, fun h0 => hy ?_, y, hyS, fun i => ?_⟩
  · have h1 := hw a
    have h2 : w (φ a) = 0 := by
      change w (algebraMap _ B.R a) = 0
      rw [← hc, map_mul, h0, mul_zero]
    rw [h2] at h1
    exact Subtype.ext h1.symm
  · rw [hw, AlgHom.comp_apply, AlgHom.comp_apply, hρX]
    rfl

end ChangeOfWeight
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace TraceFromCharpoly

theorem eqDense {l : ℕ} [Fact l.Prime] {E : Cf l} {Ω : CompleteNoetherianLocalAlgebra E} {P : Pt Ω → Prop}
    (hD : ∀ x : Ω.R, x ≠ 0 → ∃ y : Pt Ω, y x ≠ 0 ∧ P y) {a b : Ω.R} (h : ∀ y, P y → y a = y b) : a = b := by
  by_contra hne
  obtain ⟨y, hy, hP⟩ := hD (a - b) (sub_ne_zero.2 hne)
  exact hy (by rw [map_sub, h y hP, sub_self])

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

variable {δ : ℕ} {c₀ : G} {hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L} {a : (ℕ → G) → OE E} {ε₀ : ℝ}

def IsDensePoint {B : CompleteNoetherianLocalAlgebra E} (cB : W.PP →+* B.R) {Ω : CompleteNoetherianLocalAlgebra E} (ψ : W.Z.R.R →ₐ[OE E] Ω.R) (ι : B.R →ₐ[OE E] Ω.R)
    (y : Pt Ω) : Prop :=
  ∃ (ψw : Pt W.Z.R) (g : BlockMatrix₃ m (Ql l)), DensePointHeckeCompatibility W B cB (y.comp ι) ψw ∧ (∀ v, (W.Z.α v).map ψw = 1) ∧
    IsIdentityComponentMultiplierOne D.pol g ∧ (∀ i j, ‖(g - 1) i j‖ < 1) ∧
    ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → (W.Z.r γ).map (y.comp ψ) * g = g * (W.Z.r γ).map ψw

theorem heckeEq (hH : W.Hyp δ c₀ hc a ε₀) {B : CompleteNoetherianLocalAlgebra E} {cB : W.PP →+* B.R} {Ω : CompleteNoetherianLocalAlgebra E}
    {ψ : W.Z.R.R →ₐ[OE E] Ω.R} {ι : B.R →ₐ[OE E] Ω.R}
    (hD : ∀ x : Ω.R, x ≠ 0 → ∃ y : Pt Ω, y x ≠ 0 ∧ IsDensePoint W cB ψ ι y)
    (x : {γ : ℕ → G // ∀ n, γ n ∈ Dn n} × Fin m) :
    ψ ((W.Z.r x.1.1).toBlocks₁₁.charpoly.coeff x.2) = ι (cB (MvPolynomial.X (Sum.inl x))) := by
  refine eqDense hD fun y ⟨ψw, g, hΦ, _, hgz, hg1, hcj⟩ => ?_
  obtain ⟨z, e, y', hz, -, -, -, -, -, -, hcp⟩ := hΦ
  have hu := FramedDeformation.NearPointGluing.unit_near hg1
  have hγ : IsSequenceInSubgroup (Gal D.F) x.1.1 := fun n => hH.gle (hH.den n (x.1.2 n))
  rw [← AlgHom.comp_apply y ψ, algHom_charpoly_coeff_toBlocks, charpoly_toBlocks_eq_of_conj hgz hu (hcj _ hγ), ← algHom_charpoly_coeff_toBlocks, hcp x.1.1 x.1.2 x.2,
    ← AlgHom.comp_apply y ι, hz, alphaL]

theorem uValEq (hH : W.Hyp δ c₀ hc a ε₀) {B : CompleteNoetherianLocalAlgebra E} {cB : W.PP →+* B.R} {Ω : CompleteNoetherianLocalAlgebra E}
    {ψ : W.Z.R.R →ₐ[OE E] Ω.R} {ι : B.R →ₐ[OE E] Ω.R}
    (hD : ∀ x : Ω.R, x ≠ 0 → ∃ y : Pt Ω, y x ≠ 0 ∧ IsDensePoint W cB ψ ι y) (v : W.Rt.R →ₐ[OE E] Ω.R)
    (hv3 : ∀ j, v (W.bR (W.tY j)) = ι (cB (MvPolynomial.X (Sum.inr (W.tY j))))) (t : Tp) :
    v (W.bR t) = ι (cB (MvPolynomial.X (Sum.inr t))) := by
  obtain ⟨n, hn, hk⟩ := hH.tgen t
  rw [hn, map_prod]
  simp_rw [map_pow, hv3]
  refine eqDense hD fun y ⟨ψw, g, ⟨z, e, y', hz, _, _, hsup, _⟩, _⟩ => ?_
  have hyz : ∀ t', y (ι (cB (MvPolynomial.X (Sum.inr t')))) = z (W.𝒜.𝔇.utT l t') := fun t' => by
    rw [← AlgHom.comp_apply y ι, hz, alphaR]
  rw [map_prod]
  simp_rw [map_pow, hyz]
  have hk' := supKill W.𝒜.𝒦 (RingHom.ker z) (W.L.Vc e) hsup _ (fun j v => hk (W.L.Vc e) j v)
  rw [RingHom.mem_ker, map_sub, map_prod, sub_eq_zero] at hk'
  simp_rw [map_pow] at hk'
  exact hk'.symm

theorem coneEq (hH : W.Hyp δ c₀ hc a ε₀) {B : CompleteNoetherianLocalAlgebra E} {cB : W.PP →+* B.R} {Ω : CompleteNoetherianLocalAlgebra E}
    {ψ : W.Z.R.R →ₐ[OE E] Ω.R} {ι : B.R →ₐ[OE E] Ω.R}
    (hD : ∀ x : Ω.R, x ≠ 0 → ∃ y : Pt Ω, y x ≠ 0 ∧ IsDensePoint W cB ψ ι y) :
    ι (cB (MvPolynomial.X (Sum.inr W.𝒜.t))) = ι (cB (MvPolynomial.C W.𝒜.u)) := by
  refine eqDense hD fun y ⟨ψw, g, ⟨z, e, y', hz, _, _, hsup, _⟩, _⟩ => ?_
  rw [← AlgHom.comp_apply y ι, ← AlgHom.comp_apply y ι, hz, hz, alphaR, alphaC]
  have hk' := supKill W.𝒜.𝒦 (RingHom.ker z) (W.L.Vc e) hsup _ (fun j v => hH.cone0 (W.L.Vc e) j v)
  rw [RingHom.mem_ker, map_pow, pow_eq_zero_iff two_ne_zero, map_sub, sub_eq_zero] at hk'
  exact hk'
end
end TraceFromCharpoly
end ChangeOfWeight
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace TraceFromCharpoly
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

variable {δ : ℕ} {c₀ : G} {hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L} {a : (ℕ → G) → OE E} {ε₀ : ℝ}

theorem betaEq (hH : W.Hyp δ c₀ hc a ε₀) {ξ : OPt W.𝓔} {B : CompleteNoetherianLocalAlgebra E} {cB : W.PP →+* B.R} {z₀ : OPt B}
    {D₀ : ℕ} (hK : W.HeckeComponentThrough ξ B cB z₀ D₀) {Ω : CompleteNoetherianLocalAlgebra E} [IsDomain Ω.R] {ψ : W.Z.R.R →ₐ[OE E] Ω.R}
    {ι : B.R →ₐ[OE E] Ω.R} (y₀ : OPt Ω) (hD : ∀ x : Ω.R, x ≠ 0 → ∃ y : Pt Ω, y x ≠ 0 ∧ IsDensePoint W cB ψ ι y)
    (hηΩ : ∀ i b, ψ (W.Z.η i b) = ι (etaInComponentRing W B cB i b)) (v : W.Rt.R →ₐ[OE E] Ω.R) (w : W.𝓔.R →ₐ[OE E] Ω.R)
    (hv2 : ∀ i, v (W.σR i) = ι (cB (MvPolynomial.C (W.L.σ i))))
    (hv3 : ∀ j, v (W.bR (W.tY j)) = ι (cB (MvPolynomial.X (Sum.inr (W.tY j)))))
    (hwg : w.comp W.g' = ψ) (hwf : w.comp W.f' = v) : ∀ p, w (W.β p) = ι (cB p) := by
  have hU : ∀ t, w (W.bU t) = ι (cB (MvPolynomial.X (Sum.inr t))) := fun t => by
    rw [hH.ok.operatorEqImage, ← AlgHom.comp_apply w W.f', hwf]; exact uValEq W hH hD v hv3 t
  have hne : algebraMap (OE E) Ω.R W.uc ≠ 0 := fun h => hH.ok.hu.2 (τinj Ω y₀ (h.trans (map_zero _).symm))
  have hA : ∀ x : A'.R, w (W.aE x) = ι (cB (MvPolynomial.C x)) := by
    intro x
    refine eqOfGen Ω ((w : W.𝓔.R →+* Ω.R).comp W.aE) (((ι : B.R →+* Ω.R).comp cB).comp MvPolynomial.C)
      (fun o => ?_) (fun o => ?_) ((Set.range fun ib : Fin q × Fin k => W.𝒜.η ib.1 ib.2) ∪ Set.range W.L.σ ∪ {W.yA})
      ?_ hH.ok.adjoin_dense₂ x
    · show w (W.aE (algebraMap _ _ o)) = _
      rw [hH.ok.aO, AlgHom.commutes]
    · show ι (cB (MvPolynomial.C (algebraMap _ _ o))) = _
      rw [hK.2.2.1, AlgHom.commutes]
    · rintro s ((⟨ib, rfl⟩ | ⟨i, rfl⟩) | hs)
      · show w (W.aE (W.𝒜.η ib.1 ib.2)) = ι (cB (MvPolynomial.C (W.𝒜.η ib.1 ib.2)))
        rw [hH.ok.aη, ← AlgHom.comp_apply w W.g', hwg]
        exact hηΩ _ _
      · show w (W.aE (W.L.σ i)) = ι (cB (MvPolynomial.C (W.L.σ i)))
        rw [hH.ok.aσ, ← AlgHom.comp_apply w W.f', hwf, hv2]
      · rw [Set.mem_singleton_iff] at hs
        subst hs
        show w (W.aE W.yA) = ι (cB (MvPolynomial.C W.yA))
        have h1 : w (W.aE W.𝒜.u) = ι (cB (MvPolynomial.C W.𝒜.u)) := by
          rw [hH.ok.aU, hU, coneEq W hH hD]
        simp only [hH.ok.hu.1, map_mul, map_add, map_one, hH.ok.aO, hK.2.2.1, AlgHom.commutes] at h1
        exact add_left_cancel (mul_left_cancel₀ hne h1)
  have hext : (w : W.𝓔.R →+* Ω.R).comp W.β = (ι : B.R →+* Ω.R).comp cB := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) ?_
    · show w (W.β (MvPolynomial.C x)) = ι (cB (MvPolynomial.C x))
      rw [beta_C₃]; exact hA x
    · rintro (x | t)
      · show w (W.β (MvPolynomial.X (Sum.inl x))) = ι (cB (MvPolynomial.X (Sum.inl x)))
        rw [beta_X_inl₂]
        unfold OneParameterSetting.cf
        rw [algHom_charpoly_coeff_toBlocks w, Matrix.map_map, ← AlgHom.coe_comp, hwg, ← algHom_charpoly_coeff_toBlocks ψ]
        exact heckeEq W hH hD x
      · show w (W.β (MvPolynomial.X (Sum.inr t))) = ι (cB (MvPolynomial.X (Sum.inr t)))
        rw [beta_X_inr]; exact hU t
  exact fun p => RingHom.congr_fun hext p
end
end TraceFromCharpoly
end ChangeOfWeight
end
end
