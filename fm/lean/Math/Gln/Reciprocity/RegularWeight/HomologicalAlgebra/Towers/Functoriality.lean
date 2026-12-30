import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
section

open ChangeOfWeight Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TowerLawClauses
def Func : Prop := ForallRingSeqUltrafilter fun R _ U =>
  ∀ (T₁ T₂ T₃ : ComplexTower₂ R) (f : T₁.Hom T₂) (g : T₂.Hom T₃) (h : T₁.Hom T₃),
    (∀ i, ∃ (i' : ℕ) (h₁ : f.σ (g.σ i) ≤ i') (h₂ : h.σ i ≤ i'), ∀ᶠ n in (U : Filter ℕ), ∀ j v,
      hm (g.f n i) j (hm (f.f n (g.σ i)) j (hm (T₁.tr n h₁) j v)) = hm (h.f n i) j (hm (T₁.tr n h₂) j v)) →
    ∀ j x, g.lm U j (f.lm U j x) = h.lm U j x
def Scal : Prop := ForallRingSeqUltrafilter fun R _ U =>
  ∀ (T : ComplexTower₂ R) (f : T.Hom T) (b : ∀ n, R n), (∀ i, ∃ h : i ≤ f.σ i, ∀ᶠ n in (U : Filter ℕ), ∀ j v,
      hm (f.f n i) j v = b n • hm (T.tr n h) j v) → ∀ j x, f.lm U j x = b • x
def TowerQuasiIsoInvariance : Prop := ForallRingSeqUltrafilter fun R _ U =>
  ∀ (T T' : ComplexTower₂ R) (f : T.Hom T'), f.IsEventualQuasiIso U → (∀ j, Function.Bijective (f.lm U j)) ∧ (T.Bdd U ↔ T'.Bdd U) ∧
    (∀ D, T.Top U D ↔ T'.Top U D) ∧ (∀ j b, T.KillsCohomology₂ U j b ↔ T'.KillsCohomology₂ U j b) ∧ ∀ θ, (f.cone θ).IsEventualQuasiIso U
def Kill : Prop := ForallRingSeqUltrafilter fun R _ U =>
  ∀ (T : ComplexTower₂ R) j b, T.KillsCohomology₂ U j b → ∀ x : T.L U j, b • x = 0
def Cone : Prop := ForallRingSeqUltrafilter fun R _ U =>
  ∀ (T : ComplexTower₂ R) θ, (T.Bdd U → (T.cone θ).Bdd U) ∧ (T.Onto U → (T.cone θ).Onto U) ∧ (∀ D, T.Top U D → (T.cone θ).Top U (D + 1)) ∧
    (∀ x, T.Nil U x → (T.cone θ).Nil U x) ∧ (∀ j, (T.cone θ).KillsCohomology₂ U j θ) ∧ (∀ b, T.KillsCohomology₂ U 0 b → (T.cone θ).KillsCohomology₂ U 0 b) ∧
    (∀ j b b', T.KillsCohomology₂ U j b → T.KillsCohomology₂ U (j + 1) b' → (T.cone θ).KillsCohomology₂ U (j + 1) (b * b')) ∧
    (T.Bdd U → Wang (fun q => T.L U q) (fun q => (T.cone θ).L U q) θ)
def ConeShortExact : Prop := ForallRingSeqUltrafilter fun R _ U =>
  ∀ (T₁ T₂ T₃ : ComplexTower₂ R) (f : T₁.Hom T₂) (g : T₂.Hom T₃) θ, ComplexTower₂.Ses U f g → ComplexTower₂.Ses U (f.cone θ) (g.cone θ)
def Rest : Prop := ForallRingSeqUltrafilter fun R _ U =>
  ∀ (R' : ℕ → Type) [∀ n, CommRing (R' n)] (ρ : ∀ n, R' n →+* R n) (T : ComplexTower₂ R),
    (T.Bdd U ↔ (T.res ρ).Bdd U) ∧ (∀ D, T.Top U D ↔ (T.res ρ).Top U D) ∧ (∀ j b, (T.res ρ).KillsCohomology₂ U j b ↔ T.KillsCohomology₂ U j fun n => ρ n (b n)) ∧
    (∀ j, ∃ e : (T.res ρ).L U j ≃+ T.L U j, ∀ (b : ∀ n, R' n) x, e (b • x) = (fun n => ρ n (b n) : ∀ n, R n) • e x) ∧
    ∀ θ j, ∃ e : ((T.res ρ).cone θ).L U j ≃+ (T.cone fun n => ρ n (θ n)).L U j,
      ∀ (b : ∀ n, R' n) x, e (b • x) = (fun n => ρ n (b n) : ∀ n, R n) • e x
theorem assemble (h1 : Func) (h2 : Scal) (h3 : TowerQuasiIsoInvariance) (h4 : Kill) (h5 : Cone) (h6 : ConeShortExact) (h7 : Rest) : T.TwLaw := by
  unfold T.TwLaw Func Scal TowerQuasiIsoInvariance Kill Cone ConeShortExact Rest ForallRingSeqUltrafilter at *
  intro R _ U
  exact ⟨h1 R U, h2 R U, h3 R U, h4 R U, h5 R U, h6 R U, h7 R U⟩
end TowerLawClauses
end Classicality

end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace TowerLimitFunctoriality

theorem kill : TowerLawClauses.Kill := by
  intro R _ U T j b hb x
  apply Subtype.ext
  funext i
  exact ChangeOfWeight.Pk.up_kill b (hb i) (x.1 i)

theorem func : TowerLawClauses.Func := by
  intro R _ U T₁ T₂ T₃ f g h H j x
  apply Subtype.ext
  funext i
  obtain ⟨i', h₁, h₂, hev⟩ := H i
  show upH U (fun n => g.f n i) j (upH U (fun n => f.f n (g.σ i)) j (x.1 (f.σ (g.σ i)))) =
    upH U (fun n => h.f n i) j (x.1 (h.σ i))
  rw [← x.2 _ _ h₁, ← x.2 _ _ h₂]
  induction x.1 i' using Submodule.Quotient.induction_on with
  | H v =>
    refine (ChangeOfWeight.Pk.up_mk_eq _ _).2 ?_
    filter_upwards [hev] with n hn using hn j (v n)

theorem scal : TowerLawClauses.Scal := by
  intro R _ U T f b H j x
  apply Subtype.ext
  funext i
  obtain ⟨hi, hev⟩ := H i
  show upH U (fun n => f.f n i) j (x.1 (f.σ i)) = b • x.1 i
  rw [← x.2 _ _ hi]
  induction x.1 (f.σ i) using Submodule.Quotient.induction_on with
  | H v =>
    exact (ChangeOfWeight.Pk.up_mk_eq (U := U) (H := R) (fun n => hm (f.f n i) j (v n))
      (fun n => b n • hm (T.tr n hi) j (v n))).2 (by filter_upwards [hev] with n hn using hn j (v n))

end TowerLimitFunctoriality
end Classicality

end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace ConeShortExactSequence

theorem towerLaw_shortExactSequence : TowerLawClauses.ConeShortExact := by
  intro R _ U T₁ T₂ T₃ f g θ hS
  refine ⟨hS.cf, hS.cg, ?_, ?_, ?_, ?_⟩
  · intro i
    filter_upwards [hS.zero i] with n hn
    intro j v
    obtain ⟨a, b⟩ := v
    refine Prod.ext (hn j a) ?_
    cases j with
    | zero => rfl
    | succ k => exact hn k b
  · intro i
    filter_upwards [hS.surj i] with n hn
    intro j y
    obtain ⟨a, b⟩ := y
    cases j with
    | zero =>
      obtain ⟨x, hx⟩ := hn 0 a
      exact ⟨(x, PUnit.unit), Prod.ext hx rfl⟩
    | succ k =>
      obtain ⟨x, hx⟩ := hn (k + 1) a
      obtain ⟨x', hx'⟩ := hn k b
      exact ⟨(x, x'), Prod.ext hx hx'⟩
  · intro i
    obtain ⟨i', h, hev⟩ := hS.mid i
    refine ⟨i', h, ?_⟩
    filter_upwards [hev] with n hn
    intro j v hv
    obtain ⟨a, b⟩ := v
    cases j with
    | zero =>
      obtain ⟨w, hw⟩ := hn 0 a (congrArg Prod.fst hv)
      exact ⟨(w, PUnit.unit), Prod.ext hw rfl⟩
    | succ k =>
      obtain ⟨w, hw⟩ := hn (k + 1) a (congrArg Prod.fst hv)
      obtain ⟨w', hw'⟩ := hn k b (congrArg Prod.snd hv)
      exact ⟨(w, w'), Prod.ext hw hw'⟩
  · intro i
    obtain ⟨i', h, hev⟩ := hS.inj i
    refine ⟨i', h, ?_⟩
    filter_upwards [hev] with n hn
    intro j v hv
    obtain ⟨a, b⟩ := v
    refine Prod.ext (hn j a (congrArg Prod.fst hv)) ?_
    cases j with
    | zero => rfl
    | succ k => exact hn k b (congrArg Prod.snd hv)

end ConeShortExactSequence
end Classicality

end
end
