import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Statement
import Gln.Results.Clauses.AutomorphicForms.NewformSatoTate.EquidistributedClasses

set_option autoImplicit false

noncomputable section

open NumberField Filter Complex
open GeneralLinearForms.MainStatements₂ (Equidistributed)
open GeneralLinearForms.MainStatements₂.Classical2 (nm two)
open GeneralLinearForms.MainStatements₂.Sato2 (LawIn UnitaryGroupProduct₃ FiniteDet)

namespace MainClauses.ArithmeticGeometry.Joint
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (satI)

namespace Modular
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem range_nm_eq_primes (σ : K ≃+* ℚ) : (Set.range fun v : RamanujanSelberg.Pl K => nm v) = {p | p.Prime} := Set.ext fun _ =>
  ⟨fun ⟨v, e⟩ => e ▸ (Newform.nm_prime_and_mem_asIdeal σ v).1, fun hp => have h := Newform.span_prime σ hp; ⟨⟨_, h.1.isPrime, h.2.1⟩, h.2.2⟩⟩

theorem exists_equiv (σ : K ≃+* ℚ) : ∃ e : RamanujanSelberg.Pl ℚ ≃ RamanujanSelberg.Pl K, ∀ v, nm (e v) = nm v := by
  choose f hf using fun v : RamanujanSelberg.Pl ℚ => (range_nm_eq_primes σ).ge (Newform.nm_prime_and_mem_asIdeal (.refl ℚ) v).1
  refine ⟨.ofBijective f ⟨fun v w e => Newform.nm_injective₂ (.refl ℚ) ((hf v).symm.trans (e ▸ hf w)), fun w => ?_⟩, hf⟩
  obtain ⟨v, e⟩ := (range_nm_eq_primes (.refl ℚ)).ge (Newform.nm_prime_and_mem_asIdeal σ w).1
  exact ⟨v, Newform.nm_injective₂ σ ((hf v).trans e)⟩

variable (e : RamanujanSelberg.Pl L ≃ RamanujanSelberg.Pl K) (h : ∀ v, nm (e v) = nm v)
include h

theorem equidistributed {Γ : Type} [Group Γ] [TopologicalSpace Γ] {g : RamanujanSelberg.Pl K → Γ} (d : Equidistributed g) : Equidistributed fun v => g (e v) := by
  have q (v) : RamanujanSelberg.q (e v) = RamanujanSelberg.q v := congrArg (Nat.cast : ℕ → ℝ) (h v)
  have b (x : ℝ) : Set.BijOn e {v | RamanujanSelberg.q v ≤ x} {v | RamanujanSelberg.q v ≤ x} := e.bijOn fun v => show RamanujanSelberg.q (e v) ≤ x ↔ RamanujanSelberg.q v ≤ x by rw [q]
  refine ⟨fun μ _ _ f c cl => (d.1 μ f c cl).congr fun x => ?_, fun n r => (d.2 n r).congr_left fun x => ?_⟩
  · rw [← finsum_mem_eq_of_bijOn e (b x) fun _ _ => rfl, (b x).ncard_eq]
  · rw [← finsum_mem_eq_of_bijOn e (b x) fun _ _ => rfl]
    simp only [q]

theorem lawIn {J : Type} [Fintype J] {n : J → ℕ} {α : J → ℕ → Multiset ℂ} {Γ : Subgroup (UnitaryGroupProduct₃ n)} (l : LawIn n (fun i (v : RamanujanSelberg.Pl K) => α i (nm v)) Γ) :
    LawIn n (fun i (v : RamanujanSelberg.Pl L) => α i (nm v)) Γ :=
  let ⟨c, g, a, d⟩ := l
  ⟨c, fun v => g (e v), (e.injective.tendsto_cofinite.eventually a).mono fun v a i => (a i).trans (congrArg _ (h v)), equidistributed e h d⟩

omit h in
theorem law {D : Datum} {k : Fld} [NumberField k] (S : Sums D k) {J : Type} [Fintype J] {n : J → ℕ} {A : J → AutomorphicTensorProduct.Isob k} {ρ : ∀ i, Rep D k (n i)}
    (h : ∀ i, IsParameter (A i) (ρ i) ∧ IsNormalised (A i)) {α : J → RamanujanSelberg.Pl k → Multiset ℂ} (e : ∀ i, satI (A i) =ᶠ[cofinite] α i) : LawIn n α (image (family ρ)) := by
  choose z f using S.frobenius
  have d := (S.joint J n ρ).1 z f
  have c (i) : ∀ᶠ v in cofinite, GeneralLinearForms.MainStatements₂.unitaryMatrixEigenvalues (ρ i (z v)) = α i v :=
    ((S.satake _ _ _ (h i).1).1.and (e i)).mono fun v a => ((S.satake _ _ _ (h i).1).2 v _ a.1 (f v)).trans a.2
  exact ⟨d.compact, fun v => toImage (family ρ) (z v), eventually_all.2 c, d.natural.1.2 ((S.joint J n ρ).2.2 A h)⟩

end Modular

theorem s_modular (N : Newform.LocalGlobal) (L : Laws) {D : Datum} {k : Fld} [NumberField k] (T : Twists k) (S : Sums D k) : ModularForms D k := by
  intro ⟨σ⟩ J _ κ M χ f b e η A ρ h
  obtain ⟨p, hp⟩ := Modular.exists_equiv σ
  have sat (i) : satI (A i) =ᶠ[cofinite] fun v => two (b i (nm v)) (χ i (nm v)) := (h i).2.2.1.2.mono fun _ => And.right
  have norm (i) : IsNormalised (A i) := by
    obtain ⟨π, only, -⟩ := N.2.2 k ⟨σ⟩ _ _ _ _ _ _ _ (h i).1
    have u := (h i).2.2.1.1
    have s := sat i
    rw [(only _).1 (h i).2.2.1] at u s ⊢
    have pos := (h i).1.pos
    refine ((T π).2 (u π (Multiset.mem_singleton_self π))).2.2 (.inl ⟨(M i).totient, Nat.totient_pos.2 pos, ?_⟩)
    filter_upwards [s, (Elliptic.Rational.primes σ (P := fun p => p.Coprime (M i))).2 ((eventually_gt_atTop (M i)).mono fun _ lt pr =>
      pr.coprime_iff_not_dvd.2 fun d => (Nat.le_of_dvd pos d).not_gt lt)] with v s c
    rw [s, (Elliptic.Rational.two_spec _ _).2.1, ← map_pow, ← Nat.cast_pow, (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient c), Nat.cast_one, map_one]
  refine ⟨fun i => ?_, fun no ap s => ?_⟩
  · have eq := (S.joint Unit (fun _ => 2) fun _ => ρ i).2.1 ()
    have law := Modular.law S (J := Unit) (ρ := fun _ => ρ i) (fun _ => ⟨(h i).2.2.2, norm i⟩) fun _ => sat i
    generalize image (family fun _ : Unit => ρ i) = Γ at eq law
    replace law := Modular.lawIn p hp (α := fun _ q => two (b i q) (χ i q)) law
    rw [← eq]
    refine ⟨norm i, fun no s => ?_, fun d => ?_⟩
    · have := Set.ext_iff.1 (((L.2.1 Unit (fun _ => κ i) (fun _ => M i) (fun _ => χ i) (fun _ => f i) (fun _ => b i) (fun _ => e i) (fun _ => η i)
        fun _ => ⟨(h i).1, (h i).2.1, no⟩).2.2 Subsingleton.pairwise).2 Γ law)
      exact ⟨fun ⟨y, m, c⟩ => ((this y).1 m).imp fun _ a => c ▸ a (), fun m => ⟨fun _ => s, (this _).2 (m.imp fun _ a _ => a), rfl⟩⟩
    · obtain ⟨a, c⟩ := (L.2.2 _ _ _ _ _ _ _ (h i).1 (h i).2.1 d).2 Γ law
      exact ⟨a, fun one => (c one).imp fun g c x => Iff.trans ⟨fun ⟨_, ⟨y, m, r⟩, t⟩ => ⟨y, m, (congrArg Subtype.val r).trans t⟩, fun ⟨y, m, t⟩ => ⟨_, ⟨y, m, rfl⟩, t⟩⟩ (c x)⟩
  · exact Set.ext_iff.1 (((L.2.1 J κ M χ f b e η fun i => ⟨(h i).1, (h i).2.1, no i⟩).2.2 ap).2 _ (Modular.lawIn p hp (α := fun i q => two (b i q) (χ i q))
      (Modular.law S (fun i => ⟨(h i).2.2.2, norm i⟩) sat))) s

end MainClauses.ArithmeticGeometry.Joint
