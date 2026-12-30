import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Incomparability
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.KonigLemma
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveEquivalences
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.ConstantTermMap
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.ChangeOfVariable
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.MultiplicationCone
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.CoefficientMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.SmallSlope
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.TorsionCriterion
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.MatrixDivisibility
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.PassageToFibre
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.RegularSequences
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.Augmentation
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.VariableIdeals
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.TripleExactSequence
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SupportVanishingNakayama

section
variable {T : Type} [CommRing T]

theorem zeroAt_iff_support (z : Ideal T) [hz : z.IsPrime] (M : Type) [AddCommGroup M] [Module T M] :
    ZeroAt z M ↔ (⟨z, hz⟩ : PrimeSpectrum T) ∉ Module.support T M := by
  rw [Module.notMem_support_iff']
  rfl

theorem nakayama_exists_not_divisible (z : Ideal T) [hz : z.IsPrime] (M : Type) [AddCommGroup M] [Module T M] [Module.Finite T M]
    (x : T) (hx : x ∈ z) (h : ¬ ZeroAt z M) : ∃ m : M, ∀ b ∉ z, ∀ w : M, b • m ≠ x • w := by
  rw [zeroAt_iff_support, not_not] at h
  have h2 : (⟨z, hz⟩ : PrimeSpectrum T) ∈
      Module.support T (M ⧸ ((Ideal.span {x} : Ideal T) • ⊤ : Submodule T M)) := by
    rw [Module.support_quotient]
    refine ⟨h, ?_⟩
    rw [PrimeSpectrum.mem_zeroLocus]
    intro y hy
    exact (Ideal.span_le.mpr (by simpa using hx)) hy
  rw [Module.mem_support_iff'] at h2
  obtain ⟨m', hm'⟩ := h2
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m'
  refine ⟨m, fun b hb w hw => hm' b hb ?_⟩
  rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hw]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) Submodule.mem_top

theorem kerLem (z : Ideal T) [hz : z.IsPrime] (M : Type) [AddCommGroup M] [Module T M] [Module.Finite T M]
    (x : T) (hx : x ∈ z) (h : ¬ ZeroAt z M) (hfl : ∀ p : Ideal T, p.IsPrime → p < z → ZeroAt p M) :
    ∃ v : M, x • v = 0 ∧ ∀ b ∉ z, b • v ≠ 0 := by
  have key : ∃ b ∉ z, ∃ n : ℕ, b * x ^ n ∈ Module.annihilator T M := by
    by_contra hne
    push Not at hne
    have hdis : Disjoint (Module.annihilator T M : Set T) (z.primeCompl ⊔ Submonoid.powers x : Submonoid T) := by
      rw [Set.disjoint_left]
      intro a ha haS
      obtain ⟨y, hy, w, hw, rfl⟩ := Submonoid.mem_sup.mp haS
      obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hw
      exact hne y hy n ha
    obtain ⟨p, hp, hJp, hpS⟩ := Ideal.exists_le_prime_disjoint _ _ hdis
    have hpz : p ≤ z := by
      intro a ha
      by_contra haz
      exact Set.disjoint_left.mp hpS ha ((le_sup_left : z.primeCompl ≤ _) haz)
    have hxp : x ∉ p := fun hxp =>
      Set.disjoint_left.mp hpS hxp ((le_sup_right : Submonoid.powers x ≤ _) (Submonoid.mem_powers x))
    have hlt : p < z := lt_of_le_of_ne hpz (fun e => hxp (e ▸ hx))
    have h0 := hfl p hp hlt
    rw [zeroAt_iff_support (hz := hp), Module.mem_support_iff_of_finite] at h0
    exact h0 hJp
  obtain ⟨b, hb, n, hbn⟩ := key
  rw [ZeroAt] at h
  push Not at h
  obtain ⟨m, hm⟩ := h
  have hP : ∃ k : ℕ, ∃ c ∉ z, (c * x ^ k) • (b • m) = 0 := by
    refine ⟨n, 1, fun h1 => hz.ne_top ((Ideal.eq_top_iff_one _).mpr h1), ?_⟩
    rw [smul_smul, one_mul, mul_comm]
    exact (Module.mem_annihilator.mp hbn) m
  classical
  let k0 := Nat.find hP
  obtain ⟨c, hc, hck⟩ := Nat.find_spec hP
  have hk0 : k0 ≠ 0 := by
    intro e
    have : (c * x ^ k0) • (b • m) = 0 := hck
    rw [e, pow_zero, mul_one, smul_smul] at this
    exact hm _ (fun hcb => (hz.mem_or_mem hcb).elim hc hb) this
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  refine ⟨(c * x ^ k) • (b • m), ?_, ?_⟩
  · have : (c * x ^ k0) • (b • m) = 0 := hck
    rw [hk, pow_succ] at this
    calc x • ((c * x ^ k) • (b • m)) = (c * (x ^ k * x)) • (b • m) := by
          rw [smul_smul]; congr 1; ring
      _ = 0 := this
  · intro e he hev
    have hlt : k < k0 := by omega
    apply Nat.find_min hP hlt
    refine ⟨e * c, fun hec => (hz.mem_or_mem hec).elim he hc, ?_⟩
    rw [mul_assoc, ← smul_smul, hev]

end

section
variable {T : Type} [CommRing T] {N N' : ℕ → Type} [∀ q, AddCommGroup (N q)] [∀ q, Module T (N q)]
  [∀ q, AddCommGroup (N' q)] [∀ q, Module T (N' q)] {x : T}

theorem kill (W : Wang N N' x) (y : T) (h1 : ∀ q (v : N q), x • v = 0 → y • v = 0)
    (h2 : ∀ q (v : N q), ∃ w, y • v = x • w) : ∀ q (w : N' q), (y * y) • w = 0 := by
  obtain ⟨a, d, ha0, h⟩ := W.ex
  intro q w
  have hy : a q (y • w) = 0 := by rw [map_smul]; exact h1 q _ (((h q).1 _).mp ⟨w, rfl⟩)
  cases q with
  | zero => rw [← smul_smul, ha0 (hy.trans (map_zero _).symm), smul_zero]
  | succ q =>
    have hk : y • w ∈ LinearMap.ker (a (q + 1)) := hy
    rw [← (h q).2.2] at hk
    obtain ⟨u, hu⟩ := hk
    obtain ⟨w', hw'⟩ := h2 q u
    rw [← smul_smul, ← hu, ← map_smul, ((h q).2.1 _).mpr ⟨w', hw'⟩]

theorem zeroProp (p : Ideal T) [hp : p.IsPrime] (W : Wang N N' x) (hN : ∀ q, ZeroAt p (N q)) :
    ∀ q, ZeroAt p (N' q) := by
  obtain ⟨a, d, ha0, h⟩ := W.ex
  intro q w
  obtain ⟨b, hb, hbw⟩ := hN q (a q w)
  rw [← map_smul] at hbw
  cases q with
  | zero => exact ⟨b, hb, ha0 (hbw.trans (map_zero _).symm)⟩
  | succ q =>
    have hk : b • w ∈ LinearMap.ker (a (q + 1)) := hbw
    rw [← (h q).2.2] at hk
    obtain ⟨u, hu⟩ := hk
    obtain ⟨c, hc, hcu⟩ := hN q u
    refine ⟨c * b, fun hcb => (hp.mem_or_mem hcb).elim hc hb, ?_⟩
    rw [← smul_smul, ← hu, ← map_smul, hcu, map_zero]

theorem stepUp (z : Ideal T) [z.IsPrime] (W : Wang N N' x) (hx : x ∈ z) (q : ℕ) (hf : Module.Finite T (N q))
    (h : ¬ ZeroAt z (N q)) : ¬ ZeroAt z (N' (q + 1)) := by
  obtain ⟨a, d, ha0, hW⟩ := W.ex
  obtain ⟨m, hm⟩ := nakayama_exists_not_divisible z (N q) x hx h
  intro hz
  obtain ⟨b, hb, hbm⟩ := hz (d q m)
  rw [← map_smul] at hbm
  obtain ⟨w, hw⟩ := ((hW q).2.1 _).mp hbm
  exact hm b hb w hw

theorem stepLow (z : Ideal T) [z.IsPrime] (W : Wang N N' x) (hx : x ∈ z) (q : ℕ) (hf : Module.Finite T (N q))
    (h : ¬ ZeroAt z (N q)) (hfl : ∀ p : Ideal T, p.IsPrime → p < z → ZeroAt p (N q)) : ¬ ZeroAt z (N' q) := by
  obtain ⟨a, d, ha0, hW⟩ := W.ex
  obtain ⟨v, hv, hv'⟩ := kerLem z (N q) x hx h hfl
  obtain ⟨w, rfl⟩ := ((hW q).1 v).mpr hv
  intro hz
  obtain ⟨b, hb, hbw⟩ := hz w
  exact hv' b hb (by rw [← map_smul, hbw, map_zero])

end

section
variable {T : Type} [CommRing T] (N : ℕ → ℕ → Type) [∀ j q, AddCommGroup (N j q)] [∀ j q, Module T (N j q)]
  (x : ℕ → T) (R : ℕ)

theorem killPow (hW : ∀ j < R, Wang (N j) (N (j + 1)) (x j)) (i : ℕ) :
    ∀ k, i + 1 + k ≤ R → ∃ e : ℕ, ∀ q (v : N (i + 1 + k) q), x i ^ e • v = 0 := by
  intro k
  induction k with
  | zero =>
    intro hk
    have h := kill (hW i (by omega)) (x i) (fun q v hv => hv) (fun q v => ⟨v, rfl⟩)
    exact ⟨2, fun q v => by rw [pow_two]; exact h q v⟩
  | succ k ih =>
    intro hk
    obtain ⟨e, he⟩ := ih (by omega)
    have h := kill (hW (i + 1 + k) (by omega)) (x i ^ e) (fun q v _ => he q v)
      (fun q v => ⟨0, by rw [he q v, smul_zero]⟩)
    exact ⟨e + e, fun q v => by rw [pow_add]; exact h q v⟩

theorem memOf (hW : ∀ j < R, Wang (N j) (N (j + 1)) (x j)) (p : Ideal T) (hp : p.IsPrime) (i j q : ℕ)
    (hij : i < j) (hj : j ≤ R) (h : ¬ ZeroAt p (N j q)) : x i ∈ p := by
  obtain ⟨k, rfl⟩ : ∃ k, j = i + 1 + k := ⟨j - i - 1, by omega⟩
  obtain ⟨e, he⟩ := killPow N x R hW i k hj
  by_contra hx
  exact h fun v => ⟨x i ^ e, fun hxe => hx (hp.mem_of_pow_mem e hxe), he q v⟩

theorem zeroUp (hW : ∀ j < R, Wang (N j) (N (j + 1)) (x j)) (p : Ideal T) (hp : p.IsPrime) (j : ℕ)
    (h : ∀ q, ZeroAt p (N j q)) : ∀ k, j + k ≤ R → ∀ q, ZeroAt p (N (j + k) q) := by
  intro k
  induction k with
  | zero => intro _; exact h
  | succ k ih => intro hk; exact zeroProp p (hW (j + k) (by omega)) (ih (by omega))

theorem nonzeroBelow (hW : ∀ j < R, Wang (N j) (N (j + 1)) (x j)) (p : Ideal T) (hp : p.IsPrime) (j j' : ℕ)
    (hj : j ≤ R) (hj' : j' ≤ j) (h : ∃ q, ¬ ZeroAt p (N j q)) : ∃ q, ¬ ZeroAt p (N j' q) := by
  by_contra hne
  push Not at hne
  obtain ⟨k, rfl⟩ : ∃ k, j = j' + k := ⟨j - j', by omega⟩
  obtain ⟨q, hq⟩ := h
  exact hq (zeroUp N x R hW p hp j' hne k hj q)

theorem idealLe (I : Ideal T) (hI : ∀ j q, ∀ a ∈ I, ∀ v : N j q, a • v = 0) (p : Ideal T) (j q : ℕ)
    (h : ¬ ZeroAt p (N j q)) : I ≤ p := by
  intro a ha
  by_contra hap
  exact h fun v => ⟨a, hap, hI j q a ha v⟩

theorem zeroMono {p z : Ideal T} (hpz : p ≤ z) (M : Type) [AddCommGroup M] [Module T M] (h : ¬ ZeroAt p M) :
    ¬ ZeroAt z M := fun hz => h fun v => by
  obtain ⟨b, hb, hbv⟩ := hz v
  exact ⟨b, fun hbp => hb (hpz hbp), hbv⟩

end

end SupportVanishingNakayama
end Classicality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace WangSequenceFiniteness

section
variable {T : Type} [CommRing T] (M : Type) [AddCommGroup M] [Module T M] (s : T)

def sub : Submodule T M := LinearMap.range (LinearMap.lsmul T M s)

theorem mem_sub (x : M) : s • x ∈ sub M s := ⟨x, rfl⟩

theorem zeroSub (P : Ideal T) (h : ZeroAt P M) : ZeroAt P (sub M s) := fun v => by
  obtain ⟨b, hb, hbv⟩ := h v.1
  exact ⟨b, hb, Subtype.ext hbv⟩

theorem nonzeroSub (P : Ideal T) [hP : P.IsPrime] (hs : s ∉ P) (h : ¬ ZeroAt P M) : ¬ ZeroAt P (sub M s) := by
  intro h0
  apply h
  intro x
  obtain ⟨b, hb, hbv⟩ := h0 ⟨s • x, mem_sub M s x⟩
  refine ⟨b * s, fun hbs => (hP.mem_or_mem hbs).elim hb hs, ?_⟩
  rw [mul_smul]
  exact congrArg Subtype.val hbv

theorem kerLe (P : Ideal T) [P.IsPrime] (hs : s ∉ P) (h : ¬ ZeroAt P M) (t : T)
    (ht : ∀ v : sub M s, t • v = 0) : t ∈ P := by
  by_contra htP
  exact nonzeroSub M s P hs h fun v => ⟨t, htP, ht v⟩

theorem nakayama_exists_smul_ne_smul_of_not_zeroAt (z : Ideal T) [hz : z.IsPrime] (hs : s ∉ z) [Module.Finite T (sub M s)] (x : T) (hx : x ∈ z)
    (h : ¬ ZeroAt z M) : ∃ m : M, ∀ b ∉ z, ∀ w : M, b • m ≠ x • w := by
  obtain ⟨m, hm⟩ := SupportVanishingNakayama.nakayama_exists_not_divisible z (sub M s) x hx (nonzeroSub M s z hs h)
  refine ⟨m.1, fun b hb w hw => hm (b * s) (fun hbs => (hz.mem_or_mem hbs).elim hb hs)
    ⟨s • w, mem_sub M s w⟩ (Subtype.ext ?_)⟩
  change (b * s) • m.1 = x • s • w
  rw [mul_comm, mul_smul, hw, smul_comm]

theorem kerLemU (z : Ideal T) [hz : z.IsPrime] (hs : s ∉ z) [Module.Finite T (sub M s)] (x : T) (hx : x ∈ z)
    (h : ¬ ZeroAt z M) (hfl : ∀ p : Ideal T, p.IsPrime → p < z → ZeroAt p M) :
    ∃ v : M, x • v = 0 ∧ ∀ b ∉ z, b • v ≠ 0 := by
  obtain ⟨v, hv, hv'⟩ := SupportVanishingNakayama.kerLem z (sub M s) x hx (nonzeroSub M s z hs h)
    (fun p hp hpz => zeroSub M s p (hfl p hp hpz))
  exact ⟨v.1, congrArg Subtype.val hv, fun b hb e => hv' b hb (Subtype.ext e)⟩

end

section
variable {A T : Type} [CommRing A] [IsNoetherianRing A] [CommRing T] [Algebra A T] (M : Type) [AddCommGroup M]
  [Module T M] [Module A M] [IsScalarTower A T M] (p : ℕ)

theorem exists_finite_pow_smul_of_isFiniteUpToPower (h : IsFiniteUpToPower (algebraMap A T) p M) : ∃ c : ℕ, Module.Finite A (sub M ((p : T) ^ c)) := by
  obtain ⟨c, r, y, hy⟩ := h
  refine ⟨c, ?_⟩
  let S : Submodule A M := Submodule.span A (Set.range y)
  have hle : (sub M ((p : T) ^ c)).restrictScalars A ≤ S := by
    rintro v ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := hy x
    change (p : T) ^ c • x ∈ S
    rw [ha]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have : Module.Finite A S := Module.Finite.span_of_finite A (Set.finite_range y)
  have hfg := isNoetherian_submodule.mp (inferInstance : IsNoetherian A S) _ hle
  exact Module.Finite.iff_fg.mpr hfg

omit [IsNoetherianRing A] in
theorem comapLt (P z : Ideal T) [P.IsPrime] [z.IsPrime] (hPz : P < z) (s : T) (hs : s ∉ P)
    [Module.Finite A (sub M s)] (h : ¬ ZeroAt P M) : P.comap (algebraMap A T) < z.comap (algebraMap A T) :=
  SupportPrimesIncomparable.incomp (sub M s) P z hPz (kerLe M s P hs h)

end

section
variable {T : Type} [CommRing T] {A : Type} [CommRing A] (α : A →+* T) (p : ℕ)

theorem finExt {K M Q : Type} [AddCommGroup K] [Module T K] [AddCommGroup M] [Module T M] [AddCommGroup Q]
    [Module T Q] (f : K →ₗ[T] M) (g : M →ₗ[T] Q) (hex : ∀ m, g m = 0 → ∃ k, f k = m) (hK : IsFiniteUpToPower α p K)
    (hQ : IsFiniteUpToPower α p (LinearMap.range g)) : IsFiniteUpToPower α p M := by
  obtain ⟨c1, r1, y1, hy1⟩ := hQ
  obtain ⟨c2, r2, y2, hy2⟩ := hK
  choose w hw using fun k => (y1 k).2
  refine ⟨c1 + c2, r1 + r2, Fin.append (fun k => (p : T) ^ c2 • w k) (fun k => f (y2 k)), fun m => ?_⟩
  obtain ⟨a1, ha1⟩ := hy1 ⟨g m, m, rfl⟩
  have hk : g ((p : T) ^ c1 • m - ∑ k, α (a1 k) • w k) = 0 := by
    have h1 := congrArg Subtype.val ha1
    simp only [Submodule.coe_smul, Submodule.coe_sum] at h1
    rw [map_sub, map_smul, map_sum, h1]
    simp [hw]
  obtain ⟨k0, hk0⟩ := hex _ hk
  obtain ⟨a2, ha2⟩ := hy2 k0
  refine ⟨Fin.append a1 a2, ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have e : (p : T) ^ c1 • m = ∑ k, α (a1 k) • w k + f k0 := by rw [hk0]; abel
  rw [pow_add, mul_comm ((p : T) ^ c1), mul_smul, e, smul_add, Finset.smul_sum, ← map_smul, ha2, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  · exact Finset.sum_congr rfl fun k _ => map_smul _ _ _

variable {N N' : ℕ → Type} [∀ q, AddCommGroup (N q)] [∀ q, Module T (N q)]
  [∀ q, AddCommGroup (N' q)] [∀ q, Module T (N' q)] {x : T}

theorem finWang (W : Wang N N' x) (hN : ∀ q, IsFiniteUpToPower α p (N q))
    (hsub : ∀ q (S : Submodule T (N q)), IsFiniteUpToPower α p S) : ∀ q, IsFiniteUpToPower α p (N' q) := by
  obtain ⟨a, d, ha0, h⟩ := W.ex
  intro q
  cases q with
  | zero =>
    refine finExt α p (0 : N 0 →ₗ[T] N' 0) (a 0) (fun m hm => ⟨0, ?_⟩) (hN 0) (hsub 0 _)
    rw [LinearMap.zero_apply]
    exact (ha0 (hm.trans (map_zero _).symm)).symm
  | succ q =>
    refine finExt α p (d q) (a (q + 1)) (fun m hm => ?_) (hN q) (hsub (q + 1) _)
    have hk : m ∈ LinearMap.ker (a (q + 1)) := hm
    rw [← (h q).2.2] at hk
    exact hk

end

section
variable {T : Type} [CommRing T] {A : Type} [CommRing A] (α : A →+* T) (p : ℕ)
  (N : ℕ → ℕ → Type) [∀ j q, AddCommGroup (N j q)] [∀ j q, Module T (N j q)] (x : ℕ → T) (R : ℕ)

theorem finAll (hW : ∀ j < R, Wang (N j) (N (j + 1)) (x j))
    (hsub : ∀ (M : Type) [AddCommGroup M] [Module T M], IsFiniteUpToPower α p M → ∀ S : Submodule T M, IsFiniteUpToPower α p S)
    (h0 : ∀ q, IsFiniteUpToPower α p (N 0 q)) : ∀ j ≤ R, ∀ q, IsFiniteUpToPower α p (N j q) := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    exact finWang α p (hW j (by omega)) (ih (by omega)) (fun q S => hsub _ (ih (by omega) q) S)

end

end WangSequenceFiniteness
end Classicality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace WangIntervalHeightInduction
open WangSequenceFiniteness

section
variable {A T : Type} [CommRing A] [IsNoetherianRing A] [CommRing T] [Algebra A T] (M : Type) [AddCommGroup M]
  [Module T M] [Module A M] [IsScalarTower A T M] (p : ℕ)

theorem exists_notMem_finite_smul (hf : IsFiniteUpToPower (algebraMap A T) p M) (z : Ideal T) [hz : z.IsPrime] (hp : (p : T) ∉ z) :
    ∃ s : T, s ∉ z ∧ Module.Finite A (sub M s) ∧ Module.Finite T (sub M s) := by
  obtain ⟨c, hc⟩ := exists_finite_pow_smul_of_isFiniteUpToPower M p hf
  exact ⟨(p : T) ^ c, fun h => hp (hz.mem_of_pow_mem c h), hc, Module.Finite.of_restrictScalars_finite A T _⟩

end

section
variable {T : Type} [CommRing T] {N N' : ℕ → Type} [∀ q, AddCommGroup (N q)] [∀ q, Module T (N q)]
  [∀ q, AddCommGroup (N' q)] [∀ q, Module T (N' q)] {x : T}

theorem stepUpU (z : Ideal T) [z.IsPrime] (W : Wang N N' x) (hx : x ∈ z) (q : ℕ) (s : T) (hs : s ∉ z)
    [Module.Finite T (sub (N q) s)] (h : ¬ ZeroAt z (N q)) : ¬ ZeroAt z (N' (q + 1)) := by
  obtain ⟨a, d, ha0, hW⟩ := W.ex
  obtain ⟨m, hm⟩ := nakayama_exists_smul_ne_smul_of_not_zeroAt (N q) s z hs x hx h
  intro hz
  obtain ⟨b, hb, hbm⟩ := hz (d q m)
  rw [← map_smul] at hbm
  obtain ⟨w, hw⟩ := ((hW q).2.1 _).mp hbm
  exact hm b hb w hw

theorem stepLowU (z : Ideal T) [z.IsPrime] (W : Wang N N' x) (hx : x ∈ z) (q : ℕ) (s : T) (hs : s ∉ z)
    [Module.Finite T (sub (N q) s)] (h : ¬ ZeroAt z (N q))
    (hfl : ∀ P : Ideal T, P.IsPrime → P < z → ZeroAt P (N q)) : ¬ ZeroAt z (N' q) := by
  obtain ⟨a, d, ha0, hW⟩ := W.ex
  obtain ⟨v, hv, hv'⟩ := kerLemU (N q) s z hs x hx h hfl
  obtain ⟨w, rfl⟩ := ((hW q).1 v).mpr hv
  intro hz
  obtain ⟨b, hb, hbw⟩ := hz w
  exact hv' b hb (by rw [← map_smul, hbw, map_zero])

end

section
variable {A T : Type} [CommRing A] [CommRing T] (α : A →+* T)

theorem height_comap_le_pred_of_lt (P z : Ideal T) [P.IsPrime] [z.IsPrime] (hlt : P.comap α < z.comap α) (d : ℕ)
    (hd : (z.comap α).height ≤ d) : 1 ≤ d ∧ (P.comap α).height ≤ ((d - 1 : ℕ) : ℕ∞) := by
  have : (z.comap α).FiniteHeight :=
    (z.comap α).finiteHeight_iff.mpr (Or.inr (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hd))
  have h2 := lt_of_lt_of_le (Ideal.height_strict_mono_of_isPrime_of_isPrime hlt) hd
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h2)
  rw [← hn] at h2 ⊢
  have h3 : n < d := by exact_mod_cast h2
  exact ⟨by omega, by exact_mod_cast (by omega : n ≤ d - 1)⟩

end

section
variable {A T : Type} [CommRing A] [IsNoetherianRing A] [CommRing T] [Algebra A T]
  (N : ℕ → ℕ → Type) [∀ j q, AddCommGroup (N j q)] [∀ j q, Module T (N j q)] [∀ j q, Module A (N j q)]
  [∀ j q, IsScalarTower A T (N j q)] (x : ℕ → T) (R p : ℕ)

theorem exists_interval_not_zeroAt (hf : ∀ j ≤ R, ∀ q, IsFiniteUpToPower (algebraMap A T) p (N j q))
    (hW : ∀ j < R, Wang (N j) (N (j + 1)) (x j)) (d : ℕ) :
    ∀ (z : Ideal T) (hz : z.IsPrime), (p : T) ∉ z → (z.comap (algebraMap A T)).height ≤ d → ∀ j ≤ R,
      (∃ q, ¬ ZeroAt z (N j q)) → ∃ c, ∀ q, c ≤ q → q < c + (j + 1 - d) → ¬ ZeroAt z (N j q) := by
  induction d using Nat.strong_induction_on with
  | _ d IH =>
  intro z hz hpz hd j hj hne
  have C : ∀ j', j' ≤ j → ∃ c, ∀ q, c ≤ q → q < c + max 1 (j' + 1 - d) → ¬ ZeroAt z (N j' q) := by
    intro j'
    induction j' with
    | zero =>
      intro _
      obtain ⟨q0, hq0⟩ := SupportVanishingNakayama.nonzeroBelow N x R hW z hz j 0 hj (by omega) hne
      exact ⟨q0, fun q h1 h2 => by
        have e : q = q0 := by omega
        subst e; exact hq0⟩
    | succ j' ih =>
      intro hj'
      obtain ⟨c, hc⟩ := ih (by omega)
      have hWj := hW j' (by omega)
      obtain ⟨q1, hq1⟩ := SupportVanishingNakayama.nonzeroBelow N x R hW z hz j (j' + 1) hj hj' hne
      have hx : x j' ∈ z := SupportVanishingNakayama.memOf N x R hW z hz j' (j' + 1) q1 (by omega) (by omega) hq1
      have up : ∀ q', ¬ ZeroAt z (N j' q') → ¬ ZeroAt z (N (j' + 1) (q' + 1)) := by
        intro q' hq'
        obtain ⟨s, hs, _, _⟩ := exists_notMem_finite_smul (N j' q') p (hf j' (by omega) q') z hpz
        exact stepUpU z hWj hx q' s hs hq'
      by_cases hFL : ∀ q, ∀ P : Ideal T, P.IsPrime → P < z → ZeroAt P (N j' q)
      · refine ⟨c, fun q h1 h2 => ?_⟩
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · subst e
          obtain ⟨s, hs, _, _⟩ := exists_notMem_finite_smul (N j' c) p (hf j' (by omega) c) z hpz
          exact stepLowU z hWj hx c s hs (hc c le_rfl (by omega)) (hFL c)
        · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
          exact up q' (hc q' (by omega) (by omega))
      · push Not at hFL
        obtain ⟨q, P, hP, hPz, hnP⟩ := hFL
        have hpP : (p : T) ∉ P := fun h => hpz (hPz.le h)
        obtain ⟨s, hs, _, _⟩ := exists_notMem_finite_smul (N j' q) p (hf j' (by omega) q) P hpP
        have hlt := comapLt (A := A) (N j' q) P z hPz s hs hnP
        obtain ⟨hd1, hdP⟩ := WangIntervalHeightInduction.height_comap_le_pred_of_lt (algebraMap A T) P z hlt d hd
        obtain ⟨c', hc'⟩ := IH (d - 1) (by omega) P hP hpP hdP j' (by omega) ⟨q, hnP⟩
        by_cases hL : 1 ≤ j' + 2 - d
        · refine ⟨c' + 1, fun q h1 h2 => ?_⟩
          obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
          exact up q' (SupportVanishingNakayama.zeroMono hPz.le _ (hc' q' (by omega) (by omega)))
        · exact ⟨q1, fun q h1 h2 => by
            have e : q = q1 := by omega
            subst e; exact hq1⟩
  obtain ⟨c, hc⟩ := C j le_rfl
  exact ⟨c, fun q h1 h2 => hc q h1 (by omega)⟩

end

end WangIntervalHeightInduction
end Classicality
end
end
section

noncomputable section
namespace Classicality

theorem intervalImpliesUniformForm_holds : Classicality.FiniteUpToPFormImplications.IntervalImpliesUniformForm := by
  intro _ A T _ _ _ α p z _ hpz r d N _ _ x D hN0 hD hd hW hne
  letI : Algebra A T := α.toAlgebra
  letI : ∀ j q, Module A (N j q) := fun j q => Module.compHom (N j q) α
  haveI : ∀ j q, IsScalarTower A T (N j q) := fun j q => ⟨fun a t v => by
    change (α a * t) • v = α a • t • v
    rw [mul_smul]⟩
  have hf : ∀ j ≤ r, ∀ q, IsFiniteUpToPower α p (N j q) :=
    WangSequenceFiniteness.finAll α p N x r (fun j hj => (hW j hj).2)
      (fun M _ _ hM S => ((Classicality.UniformNakayamaProof.nakayamaUniform_holds A T α p z hpz M hM).2.2.1 S).1) hN0
  obtain ⟨c, hc⟩ := WangIntervalHeightInduction.exists_interval_not_zeroAt N x r p hf (fun j hj => (hW j hj).2) d z inferInstance hpz hd r le_rfl hne
  exact ⟨c, fun q h1 h2 => hc q h1 (by omega)⟩

end Classicality

end
end
section

noncomputable section
namespace Classicality
namespace WangIntervalUniform

theorem intervalPropertyUniform₂ : T.IntervalPropertyUniform := by
  intro A T _ _ _ α p z _ hpz r d N _ _ x D hN0 hD hd hW hne
  letI : Algebra A T := α.toAlgebra
  letI : ∀ j q, Module A (N j q) := fun j q => Module.compHom (N j q) α
  haveI : ∀ j q, IsScalarTower A T (N j q) := fun j q => ⟨fun a t v => by
    change (α a * t) • v = α a • t • v
    rw [mul_smul]⟩
  have hf : ∀ j ≤ r, ∀ q, IsFiniteUpToPower α p (N j q) :=
    WangSequenceFiniteness.finAll α p N x r (fun j hj => (hW j hj).2)
      (fun M _ _ hM S => ((Classicality.UniformNakayamaProof.nakayamaUniform_holds A T α p z hpz M hM).2.2.1 S).1) hN0
  obtain ⟨c, hc⟩ := WangIntervalHeightInduction.exists_interval_not_zeroAt N x r p hf (fun j hj => (hW j hj).2) d z inferInstance hpz hd r le_rfl hne
  exact ⟨c, fun q h1 h2 => hc q h1 (by omega)⟩

end WangIntervalUniform
end Classicality
end
end
section

open ChangeOfWeight Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

set_option linter.unusedVariables false
noncomputable section
namespace Classicality

open AugmentationExtension in
theorem gSide_holds (hEx : T.ExtExB) (hBC : T.TowerBaseRingChange) (hPO : T.PowOfE) (hBr : T.BrF) (hRg : HeckeConeTransportStatements.Rings)
    (hFU : HeckeConeTransportStatements.UnitMultipleConeFiniteness) (hIT : HeckeConeTransportStatements.IndTr) (hMT : HeckeConeTransportStatements.ModTr) : T.GeneralLinearDegreeWindow := by
  intro l _ E ϖ Γ 𝒢 σ Mo _ _ U R₀ _ _ _ 𝒳₀ P deg C 𝔞 𝒳 e f M a ζ ε hfd hirr hI0 hext hbij hImax hX0 hmono hdiag hdiv hζ hε
    Y₀ _ _ _ r D ν M₀ u hu hν hF1 hF2 hM0 hne
  obtain ⟨f₃, g, g₁, g₂, ε₁, ε₃, φ₁, φ₂, hnoe, hcpl, gd3, gd2, gd1, gd0, hf₃C, hfX, hch, sg, kg, sg₁, kg₁, sg₂, kg₂, sε₁, kε₁,
    g₁X, g₂X, gX, hε₃, hεg, hε₁, φ₁X, φ₂X, φ₁C, φ₂C, hht, wr12, obj608, wr1p, wr2p, wr12p, rb12, rb1, rb2, ⟨e₀, w₀, he₀, hpw⟩, hdv⟩ :=
    hRg l E ϖ hfd hirr
  obtain ⟨h, v, rfl⟩ := hdv u hu
  obtain ⟨hgf, hφ₁, hφ₂⟩ := hfX f hX0
  have hϖm : ϖ ∈ maximalIdeal (OE E) := gd0.mem
  obtain ⟨𝒳A, eA, hIA, hextA, hbijA⟩ := hEx (OE E) (PS E 3) Γ U R₀ 𝒳₀ (maximalIdeal (PS E 3)) hext.s₀ (by
    rw [hI0, Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact gd3.mem)
  haveI := hnoe; haveI := hcpl
  obtain ⟨⟨MA, hMA⟩, -, hMA3, -, -, hMA6⟩ :=
    monoA_holds (PowerSeries (OE E)) (PS E 3) P.Δ Mo (PowerSeries.C ϖ) deg C 𝔞 f₃ (by rw [hf₃C]; exact gd3)
  have nMA : IsTopologicallyNilpotentOn (maximalIdeal (PS E 3)) MA := (hMA3 _ _ hMA).1
  have hnilpotentA : IsTopologicallyNilpotentOn 𝒳A.I MA := by rw [hIA]; exact nMA
  have bc := hBC twLaw_holds (OE E) Γ 𝒢 σ Y₀ U R₀ 𝒳₀ P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (PS E 3) 𝒳A eA MA hextA hbijA hnilpotentA
  have bc' := hBC twLaw_holds (OE E) ν.ker 𝒢 σ Y₀ U R₀ (𝒳₀.sub ν.ker) (P.sub ν.ker) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (PS E 3)
    (𝒳A.sub ν.ker) eA MA (isExt_sub hextA ν.ker) hbijA hnilpotentA
  have hBd := (hBr (PS E 3) Γ 𝒢 σ Y₀ U _ 𝒳A P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).1 D (bc.1 D hF1)
  have hBd' := (hBr (PS E 3) ν.ker 𝒢 σ Y₀ U _ (𝒳A.sub ν.ker) (P.sub ν.ker) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).1 D (bc'.1 D hF2)
  have gφ : ∀ (φ : PowerSeries (PS E 2) ≃ₐ[OE E] PS E 3),
      (φ : PowerSeries (PS E 2) →+* PS E 3).comp (PowerSeries.C.comp f) = f₃ → CompleteLocalCoefficient (PS E 3) (φ (PowerSeries.C (f (PowerSeries.C ϖ)))) :=
    fun φ hφ => by
      have := congrArg (fun F : PowerSeries (OE E) →+* PS E 3 => F (PowerSeries.C ϖ)) hφ
      simp only [RingHom.comp_apply, RingHom.coe_coe] at this
      rw [this, hf₃C]; exact gd3
  obtain ⟨S₂, mS₂, aS₂, spS₂, tw₂⟩ := hPO (OE E) Γ 𝒢 σ Y₀ U R₀ 𝒳₀ P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (PowerSeries (OE E)) (PS E 2) (PS E 3) Mo
    φ₂ 𝒳A eA (PowerSeries.C ϖ) deg C 𝔞 f MA [] hextA hbijA hIA (gφ φ₂ hφ₂) (by rw [hφ₂]; exact hMA)
  obtain ⟨S₁, mS₁, aS₁, spS₁, tw₁⟩ := hPO (OE E) Γ 𝒢 σ Y₀ U R₀ 𝒳₀ P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (PowerSeries (OE E)) (PS E 2) (PS E 3) Mo
    φ₁ 𝒳A eA (PowerSeries.C ϖ) deg C 𝔞 f MA [] hextA hbijA hIA (gφ φ₁ hφ₁) (by rw [hφ₁]; exact hMA)
  rw [φ₂X] at spS₂ tw₂
  rw [φ₁X] at spS₁ tw₁
  have xm := fun i : Fin 3 => xmem (O := OE E) i
  have mf₁ := monoF_holds (PowerSeries (OE E)) (PS E 3) Γ 𝒢 σ Mo P (PowerSeries.C ϖ) deg C 𝔞 f₃ a MA [MvPowerSeries.X 1]
    [MvPowerSeries.X 0, MvPowerSeries.X 2] (h + 1) (by rw [hf₃C]; exact gd3) hMA hdiag hdiv (by intro x hx; simp at hx; rcases hx with h | h | h <;> (subst h; exact xm _)) (by rw [hf₃C]; exact wr1p)
    (by rw [hf₃C]; exact rb1)
  have mf₂ := monoF_holds (PowerSeries (OE E)) (PS E 3) Γ 𝒢 σ Mo P (PowerSeries.C ϖ) deg C 𝔞 f₃ a MA [MvPowerSeries.X 2]
    [MvPowerSeries.X 0, MvPowerSeries.X 1] (h + 1) (by rw [hf₃C]; exact gd3) hMA hdiag hdiv (by intro x hx; simp at hx; rcases hx with h | h | h <;> (subst h; exact xm _)) (by rw [hf₃C]; exact wr2p)
    (by rw [hf₃C]; exact rb2)
  rw [hf₃C] at mf₁ mf₂
  have hgC : ∀ {k k' : ℕ} (G : PS E k →ₐ[OE E] PS E k') (o : OE E), G (MvPowerSeries.C o) = MvPowerSeries.C o := fun G o => by
    have := G.commutes o
    simpa [MvPowerSeries.algebraMap_apply] using this
  obtain ⟨⟨M₂, hM₂⟩, -, -, -, -, hM₂6⟩ := monoA_holds (PowerSeries (OE E)) (PS E 2) P.Δ Mo (PowerSeries.C ϖ) deg C 𝔞
    ((g₁ : PS E 3 →+* PS E 2).comp f₃) (by simp only [RingHom.comp_apply, RingHom.coe_coe, hf₃C, hgC]; exact gd2)
  obtain ⟨⟨M₁, hM₁⟩, -, -, -, -, hM₁6⟩ := monoA_holds (PowerSeries (OE E)) (PS E 1) P.Δ Mo (PowerSeries.C ϖ) deg C 𝔞
    ((g₂ : PS E 2 →+* PS E 1).comp ((g₁ : PS E 3 →+* PS E 2).comp f₃))
    (by simp only [RingHom.comp_apply, RingHom.coe_coe, hf₃C, hgC]; exact gd1)
  obtain ⟨-, -, hM₀3, -, -, -⟩ := monoA_holds (PowerSeries (OE E)) (OE E) P.Δ Mo (PowerSeries.C ϖ) deg C 𝔞
    PowerSeries.constantCoeff (by simpa using gd0)
  have nM₀ : IsTopologicallyNilpotentOn 𝒳₀.I M₀ := NilpotentModuloElement.isTopologicallyNilpotentOn_mono (by rw [hI0, Ideal.span_le, Set.singleton_subset_iff]; exact hϖm) (hM₀3 _ _ hM0).1
  have s1 := hMA6 (MvPowerSeries.X 1) (PS E 2) g₁ MA M₂ sg₁ kg₁ hMA hM₂
  have s2 := hMT _ _ _ (g₁ : PS E 3 →+* PS E 2) _ M₂ (MvPowerSeries.X 2) s1
  have s3 := hM₂6 (MvPowerSeries.X 1) (PS E 1) g₂ M₂ M₁ sg₂ kg₂ hM₂ hM₁
  rw [RingHom.coe_coe, g₁X] at s2
  have s4 := hMT _ _ _ _ _ _ (MvPowerSeries.X 0) (str_comp s2 s3)
  rw [RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe, g₂X] at s4
  have s5 := hM₁6 (MvPowerSeries.X 0) (OE E) ε₁ M₁ M₀ sε₁ kε₁ hM₁ (by rw [hch]; exact hM0)
  have e₃ : (ε₁ : PS E 1 →+* OE E).comp ((g₂ : PS E 2 →+* PS E 1).comp (g₁ : PS E 3 →+* PS E 2)) = (ε₃ : PS E 3 →+* OE E) :=
    RingHom.ext fun x => hε₁ x
  have sF := str_comp s4 s5
  rw [e₃] at sF
  obtain ⟨MF, hMF⟩ : ∃ N, N = filteredQuotientSMul (filteredQuotientSMul (filteredQuotientSMul MA (MvPowerSeries.X 1)) (MvPowerSeries.X 2)) (MvPowerSeries.X 0) := ⟨_, rfl⟩
  have nMF : IsTopologicallyNilpotentOn 𝒳A.I MF := hMF ▸ NilpotentModuloElement.isTopologicallyNilpotentOn_filteredQuotientSMul (NilpotentModuloElement.isTopologicallyNilpotentOn_filteredQuotientSMul (NilpotentModuloElement.isTopologicallyNilpotentOn_filteredQuotientSMul hnilpotentA _) _) _
  have bcF := hBC twLaw_holds (OE E) Γ 𝒢 σ Y₀ U R₀ 𝒳₀ P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (PS E 3) 𝒳A eA MF hextA hbijA nMF
  obtain ⟨vA, hvA⟩ : ∃ w : (PS E 3)ˣ, w = Units.map (MvPowerSeries.C : OE E →+* PS E 3).toMonoidHom v := ⟨_, rfl⟩
  obtain ⟨θF, hθF⟩ : ∃ t, t = 𝒳A.th a (MvPowerSeries.C ϖ ^ h * (vA : PS E 3) * (1 + MvPowerSeries.X 2)) := ⟨_, rfl⟩
  have hθ : piPolynomialAugmentation R₀ σ ε₃ θF = 𝒳₀.th a (ϖ ^ h * v) := by
    simp only [hθF, PrimeToPFunctor.th, map_sub, polyAugmentation_X, polyAugmentation_scalar hextA, hε₃, hvA]
    simp
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨EF, hEF⟩ := bcF.2.2.2 ε₃ M₀ nM₀ (str_semi (hMF ▸ sF)) θF q₀
  obtain ⟨z, hz⟩ : ∃ y, y = RingHom.ker (ζ.comp (piPolynomialAugmentation R₀ σ ε₃)) := ⟨_, rfl⟩
  have nF : ¬ ZeroAt z (((𝒳A.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp MF).cone θF).L U q₀) := fun hz0 => hq₀ (by
    rw [← hθ]; exact zeroAt_push (piPolynomialAugmentation R₀ σ ε₃) EF hEF (RingHom.ker ζ) (by rwa [RingHom.comap_ker, ← hz]))
  have mf₃ := monoF_holds (PowerSeries (OE E)) (PS E 3) Γ 𝒢 σ Mo P (PowerSeries.C ϖ) deg C 𝔞 f₃ a MA
    [MvPowerSeries.X 1, MvPowerSeries.X 2] [MvPowerSeries.X 0] (h + 1) (by rw [hf₃C]; exact gd3) hMA hdiag hdiv
    (by intro x hx; simp at hx; rcases hx with h | h | h <;> (subst h; exact xm _)) (by rw [hf₃C]; exact wr12p)
    (by rw [hf₃C]; exact rb12)
  rw [hf₃C] at mf₃
  haveI : z.IsPrime := by rw [hz]; exact RingHom.ker_isPrime _
  obtain ⟨wA, hwA⟩ : ∃ w : (PS E 3)ˣ, w = Units.map (MvPowerSeries.C : OE E →+* PS E 3).toMonoidHom w₀ := ⟨_, rfl⟩
  have hφC : ∀ (φ : PowerSeries (PS E 2) ≃ₐ[OE E] PS E 3) (o : OE E), φ (PowerSeries.C (MvPowerSeries.C o)) = MvPowerSeries.C o :=
    fun φ o => by
      have := φ.commutes o
      simp [MvPowerSeries.algebraMap_apply] at this
      exact this
  have cS₂ : ∀ (o : OE E) n, 𝒳A.al σ (MvPowerSeries.C o) n ∈ S₂ n := fun o n => by
    have := aS₂ (MvPowerSeries.C o) n; rwa [hφC] at this
  have cS₁ : ∀ (o : OE E) n, 𝒳A.al σ (MvPowerSeries.C o) n ∈ S₁ n := fun o n => by
    have := aS₁ (MvPowerSeries.C o) n; rwa [hφC] at this
  have cS : ∀ (o : OE E) n, 𝒳A.al σ (MvPowerSeries.C o) n ∈ S₂ n ⊓ S₁ n := fun o n => Subring.mem_inf.2 ⟨cS₂ o n, cS₁ o n⟩
  have alz : ∀ x, 𝒳A.al σ x ∈ z ↔ MvPowerSeries.constantCoeff x = 0 := fun x => by
    rw [hz, RingHom.mem_ker, RingHom.comp_apply, polyAugmentation_scalar hextA, hζ, hε₃]; simp
  have hcomap : z.comap (𝒳A.al σ) = RingHom.ker (ε₃ : PS E 3 →+* OE E) := by
    ext x; rw [Ideal.mem_comap, alz, RingHom.mem_ker, RingHom.coe_coe, hε₃]
  have mX : ∀ n, MvPolynomial.X a ∈ S₂ n ⊓ S₁ n := fun n => Subring.mem_inf.2
    ⟨by simpa [piPolynomialInclusion] using mS₂ (fun _ => MvPolynomial.X a) n, by simpa [piPolynomialInclusion] using mS₁ (fun _ => MvPolynomial.X a) n⟩
  have hpe : ((l : ℕ) : PS E 3) = MvPowerSeries.C ϖ ^ e₀ * (wA : PS E 3) := by
    have := congrArg (MvPowerSeries.C : OE E →+* PS E 3) hpw; simpa [hwA] using this
  obtain ⟨c, hc1, hc2⟩ := twoConeDegreeWindow_holds (twOf_holds towerLongExactSequence_holds twLaw_holds) towerLongExactSequence_holds twLaw_holds twDep_holds
    (twFin_holds towerLongExactSequence_holds twLaw_holds twDep_holds) towerNakayama_holds finM_holds intTw_holds WangIntervalUniform.intervalPropertyUniform₂ UniformNakayamaProof.nakayamaUniform_holds
    varH_holds conesCommute_holds (PS E 3) Γ 𝒢 σ Y₀ U (fun n => TensorExtensionRing (OE E) (PS E 3) (R₀ n)) 𝒳A P r 3 D (h + 1) h e₀ l ν MA a
    (MvPowerSeries.C ϖ) (MvPowerSeries.X 0) (MvPowerSeries.X 2) (MvPowerSeries.X 1) vA wA
    [MvPowerSeries.X 0, MvPowerSeries.X 2] [] S₂ S₁ z hν hBd hBd' (by omega) hpe he₀
    (by
      intro x hx; simp only [List.mem_cons, List.append_nil, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h | h | h | h <;> (subst h; first | exact gd3.mem | exact xm _))
    hIA.le nMA mf₁.1 (mf₁.2.2 _ (xm 2) wr12) (mf₃.2.2 _ (xm 0) obj608)
    (by rw [hz, RingHom.mem_ker, map_natCast]; exact Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
    (by rw [hcomap]; exact_mod_cast hht) ((alz _).2 (by simp)) ((alz _).2 (by simp)) ((alz _).2 (by simp)) tw₂ tw₁ spS₂ spS₁
    (fun n => ⟨mX n, by have := aS₂ (MvPowerSeries.X 1) n; rwa [φ₂C] at this, by have := aS₁ (MvPowerSeries.X 1) n; rwa [φ₁C] at this,
      cS ϖ n, by rw [hvA]; exact cS v n, by rw [hvA, Units.coe_map_inv]; exact cS _ n⟩)
    ⟨q₀, by rw [← hMF, ← hθF]; exact nF⟩
  refine ⟨c, by omega, fun q hq1 hq2 Z Z' c₀ η hZ hZZ => ?_⟩
  obtain ⟨cA, hcA⟩ : ∃ w : (PS E 3)ˣ, w = Units.map (MvPowerSeries.C : OE E →+* PS E 3).toMonoidHom c₀ := ⟨_, rfl⟩
  obtain ⟨ηA, hηA⟩ : ∃ w : (PS E 3)ˣ, w = Units.map (MvPowerSeries.C : OE E →+* PS E 3).toMonoidHom η := ⟨_, rfl⟩
  have hu1 : IsUnit (1 + MvPowerSeries.X 1 : PS E 3) := by
    have := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-(MvPowerSeries.X 1 : PS E 3)) (neg_mem (xm 1))
    rwa [sub_neg_eq_add] at this
  have hone : ∀ (N : ProfiniteCoefficientModule (PS E 3) P.Δ) n i j (x : ((𝒳A.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp N).X n i).X j),
      (piPolynomialInclusion (O := OE E) R₀ σ (PS E 3) Z * piPolynomialInclusion (O := OE E) R₀ σ (PS E 3) Z') n • x = x := fun N n i j x => by
    rw [← map_mul]; exact hIT (OE E) (PS E 3) Γ 𝒢 σ Y₀ U R₀ 𝒳₀ 𝒳A eA P _ _ (Z * Z') hextA hbijA hZZ N n i j x
  have fU := hFU (twOf_holds towerLongExactSequence_holds twLaw_holds) towerLongExactSequence_holds twLaw_holds (twFin_holds towerLongExactSequence_holds twLaw_holds twDep_holds)
    towerNakayama_holds twDep_holds (PS E 3) Γ 𝒢 σ Y₀ U _ 𝒳A P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D hBd (filteredQuotientSMul MA (MvPowerSeries.X 2)) a
    (MvPowerSeries.C ϖ) (vA * cA * hu1.unit) wA (h + 1) h e₀ l [MvPowerSeries.X 0, MvPowerSeries.X 1] (piPolynomialInclusion (O := OE E) R₀ σ (PS E 3) Z)
    (piPolynomialInclusion (O := OE E) R₀ σ (PS E 3) Z') (by omega) hpe he₀ gd3.mem
    (by intro x hx; simp at hx; rcases hx with h | h <;> (subst h; exact xm _)) hIA.le (NilpotentModuloElement.isTopologicallyNilpotentOn_filteredQuotientSMul nMA _) mf₂.1 (hone _)
  have e1 : (MvPowerSeries.C ϖ : PS E 3) ^ h * ((vA * cA * hu1.unit : (PS E 3)ˣ) : PS E 3) =
      (MvPowerSeries.C ϖ : PS E 3) ^ h * (vA : PS E 3) * (cA : PS E 3) * (1 + MvPowerSeries.X 1) := by
    rw [Units.val_mul, Units.val_mul, IsUnit.unit_spec]; ring
  rw [e1] at fU
  have hW := hc2 q hq1 hq2 (piPolynomialInclusion (O := OE E) R₀ σ (PS E 3) Z) (piPolynomialInclusion (O := OE E) R₀ σ (PS E 3) Z') cA ηA
    (fun n => ⟨Subring.mem_inf.2 ⟨mS₂ Z n, mS₁ Z n⟩, Subring.mem_inf.2 ⟨mS₂ Z' n, mS₁ Z' n⟩, by rw [hcA]; exact cS c₀ n,
      by rw [hcA, Units.coe_map_inv]; exact cS _ n⟩)
    (by rw [hz, RingHom.mem_ker, map_sub, RingHom.comp_apply, RingHom.comp_apply, polyAugmentation_polyInl, polyAugmentation_scalar hextA, hζ, hε₃, hcA]; simp [hZ])
    (hone _) fU
  have nM : IsTopologicallyNilpotentOn 𝒳.I M := by
    obtain ⟨-, -, hM3, -, -, -⟩ := monoA_holds (PowerSeries (OE E)) (PS E 2) P.Δ Mo (PowerSeries.C ϖ) deg C 𝔞 f
      (by rw [← hgf]; simp only [RingHom.comp_apply, RingHom.coe_coe, hf₃C, hgC]; exact gd2)
    rw [hImax]; exact (hM3 _ _ hmono).1
  have sY := hMA6 (MvPowerSeries.X 2) (PS E 2) g MA M sg kg hMA (by rw [hgf]; exact hmono)
  have hεg' : ε.comp g = ε₃ := AlgHom.ext fun x => by rw [AlgHom.comp_apply, hε, hεg, hε₃]
  rw [hz] at hW
  subst hvA hcA hηA
  exact PowerSeriesSpecialization.last hBC hextA hbijA hext hbij g sg gX ε ε₃ hεg' _ M (NilpotentModuloElement.isTopologicallyNilpotentOn_filteredQuotientSMul hnilpotentA _) nM (str_semi sY) ζ a ϖ h q
    v c₀ η Z hW

end Classicality

end
end
section

namespace Classicality.ShMain
theorem twOf : T.TwOf := twOf_holds towerLongExactSequence_holds twLaw_holds
theorem dichotomyUniform₂ : T.DichotomyUniform := DichotomyUpToPProof.dichotomyImpliesUltrafilterForm_holds dichotomy_holds₂
theorem fibreSupportUniform₂ : T.FibreSupportUniform := FibreSupportNonvanishing.fibreSupportUniform_holds
theorem gSide : T.GeneralLinearDegreeWindow := gSide_holds extExB_holds towerBaseRingChange_holds powOfE_holds brF_holds (rings_holds weaklyRegularThreeVar_holds regularModPowersThreeVar_holds)
  unitMultipleConeFiniteness_holds indTr_holds modTr_holds
theorem uSide : T.UnitaryGroupPart := uSide_holds intP_holds dichotomyUniform₂ fibreSupportUniform₂ towerBaseRingChange_holds powOfE_holds brF_holds uFacts_holds
end Classicality.ShMain

end
