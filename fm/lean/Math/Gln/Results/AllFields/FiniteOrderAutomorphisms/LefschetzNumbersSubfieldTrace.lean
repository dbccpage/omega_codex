import Gln.Results.AllFields.ProperMotives.EquivariantChowLemma
import Gln.Results.AllFields.ProperMotives.EquivariantModification
import Gln.Results.AllFields.ProperMotives.FiniteOrderDevissage
import Gln.Results.AllFields.ProperMotives.TraceVanishing
import Gln.Results.AllFields.ProperMotives.EulerLefschetzNumbers
import Gln.Results.AllFields.ProperMotives.PeriodicTraces

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter MainClauses.ArithmeticGeometry.Mixed MainClauses.ArithmeticGeometry.Complete MainClauses.ArithmeticGeometry.Complete.Lefschetz

namespace MainClauses.ArithmeticGeometry.FiniteType.Action

open Proper.Euler (Good subsingleton_mid)

theorem zero_of_iso {G : Type} {ℓ : ℕ} [Fact ℓ.Prime] {A B : Tower G ℓ} (e : A.Iso B) (h : ∀ n, Subsingleton (B.M n)) (n) : Subsingleton (A.M n) :=
  e.elim fun _ u => (u.2 n).1.subsingleton

theorem stable {G K : Type} [Field K] (A : ℕ → OperatorSpace G K) {m n : ℕ} (zero : ∀ i, m ≤ i → Subsingleton (A i).V) (le : m ≤ n) (g) :
    Proper.euler A m g = Proper.euler A n g :=
  Finset.sum_subset (Finset.range_mono le) fun i _ hi => by
    have := zero i (not_lt.1 (mt Finset.mem_range.2 hi))
    rw [Subsingleton.elim ((A i).act g) 0, map_zero, mul_zero]

variable {k : CharactersWithLocalConditions.Fld}

theorem vanish {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (_ : IsProper f) (U : X.Opens) {d : ℕ} (hd : topologicalKrullDim U ≤ d) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∀ i, 2 * d < i → ∀ n, Subsingleton ((relTower f U ℓ i).M n) := by
  have hf : IsSeparatedOfFiniteType f := ⟨inferInstance, inferInstance, inferInstance⟩
  have T := towerLimitLaws_holds filt Gal(CharactersWithLocalConditions.Qb/k) ℓ
  have R := relLaws k ℓ
  exact (devissage baseChange_laws (MainClauses.ArithmeticGeometry.SchemeModifications.modification' BlowUps.chow MainClauses.ArithmeticGeometry.Proper.resolution baseChange_laws) k f hf).2 True
    (fun d _ f U => ∀ i, 2 * d < i → ∀ n, Subsingleton ((relTower f U ℓ i).M n))
    { bot := fun _ _ i _ _ => (hrs subs _).bot _ _ i rfl
      mono := fun _ _ _ h i lt => h i (by omega)
      mid := fun f _ _ _ _ _ t h h' i lt n => by
        obtain ⟨_, _, _, -, -, -, e⟩ := Proper.Euler.isLES_relTower_of_isTriple R f t
        exact subsingleton_mid ((e i).2 n).1 (h i lt n) (h' i lt n)
      left := fun f _ _ _ _ _ t h' h i lt n => by
        obtain ⟨_, _, _, -, -, -, e⟩ := Proper.Euler.isLES_relTower_of_isTriple R f t
        obtain ⟨i, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        exact subsingleton_mid ((e i).2 n).2.2 (h' i (by omega) n) (h _ lt n)
      exc := fun f π V hf _ p e h i lt => zero_of_iso ⟨_, R.pull π rfl V _ i le_rfl, excision k ℓ f π V hf.1 p e i⟩ (h i lt)
      base := fun Y _ j _ hj i lt =>
        have := hj trivial
        have := (R.preimage (f := Y.g) j rfl ⊤).2.1.isIso_snd_of_isIso
        zero_of_iso (T.trans (T.symm ⟨_, R.pull j rfl ⊤ ⊤ i le_top, fun _ => Proper.Euler.pull_bijective (hrs subs _) _ _ i⟩) (R.top Y.g i).1)
          ((R.variety Y i).2.2 lt) }
    ⟨hf, fun _ => inferInstance⟩ d U hd

variable (A : Pair k) (hA : IsOfFinOrder A.e) {U : A.X.Opens} (hU : A.Keeps U)
include hA hU

theorem good : ∃ L, ∀ (ℓ : ℕ) [Fact ℓ.Prime], Good (A.tower U ℓ) (virtualLefschetzNumber ℓ L) :=
  finite (modify chow) k (fun A U => ∃ L, ∀ (ℓ : ℕ) [Fact ℓ.Prime], Good (A.tower U ℓ) (virtualLefschetzNumber ℓ L))
    { free := fun A V h h' => ⟨[], fun ℓ _ => free finiteness k A V h h' ℓ⟩
      mid := fun _ _ _ _ _ _ m t hV' hV ⟨L, h⟩ ⟨L', h'⟩ =>
        ⟨_, fun ℓ _ => virtualLefschetzNumber_append (ℓ := ℓ) L L' ▸ (h ℓ).mid (towerLimitLaws_holds filt _ ℓ) Proper.additive (sequence m t hV' hV) (h' ℓ)⟩
      left := fun _ _ _ _ _ _ m t hV' hV ⟨L', h'⟩ ⟨L, h⟩ =>
        ⟨_, fun ℓ _ => virtualLefschetzNumber_append_neg (ℓ := ℓ) L L' ▸ (h ℓ).left (towerLimitLaws_holds filt _ ℓ) Proper.additive (sequence m t hV' hV) (h' ℓ)⟩
      exc := fun A _ π _ m p e hV ⟨L, h⟩ => ⟨L, fun ℓ _ => (h ℓ).iso (towerLimitLaws_holds filt _ ℓ) fun i =>
        have := A.proper
        ⟨_, hom _ (act_comp_baseChangeMap m) hV (keeps m hV) (Rel.bcMap_preimage_fibreOpen_le π m.1 le_rfl) i, bijective m.1 p e i⟩⟩
      base := fun A d hd => ⟨_, fun ℓ _ => virt_singleton_eq_euler (ℓ := ℓ) ⟨A, d, hd⟩ ▸ top A⟩ } A hA U hU

theorem rational [NumberField k] {d : ℕ} (hd : topologicalKrullDim U ≤ d) : ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, ∀ g, Projector.IsFrobenius v g → ∀ r : ℕ,
    ∃ t : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 k) ∉ v.asIdeal → Proper.euler (fun i => (A.tower U ℓ i).space) (2 * d + 1) (g⁻¹ ^ r) = t := by
  obtain ⟨L, hL⟩ := good A hA hU
  filter_upwards [Rational.virtual L] with v h g frob r
  refine (h g frob r).imp fun t ht ℓ _ away => ?_
  obtain ⟨n, le, one, two⟩ := ((eventually_ge_atTop (2 * d + 1)).and ((hL ℓ).eq.and (ht ℓ away))).exists
  exact (stable _ (fun i lt => Proper.Euler.space_zero (A := A.tower U ℓ i) (vanish A.f A.proper U hd ℓ i lt)) le _).trans ((one _).trans two)

end MainClauses.ArithmeticGeometry.FiniteType.Action
