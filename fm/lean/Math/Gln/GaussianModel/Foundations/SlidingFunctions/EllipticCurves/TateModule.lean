import Gln.GaussianModel.Foundations.Statement.Representations
import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.GoodReduction
import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.Points

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField IsDedekindDomain WeierstrassCurve Affine Polynomial Filter Matrix EllipticCurves Motives.Example
open Motives.Series (count card_point)

theorem exists_frob {F κ : Type} [Field F] [Finite F] [Field κ] [DecidableEq κ] [IsAlgClosed κ] (g : F →+* κ) (V : WeierstrassCurve F) [V.IsElliptic]
    {W : Affine κ} (e : V.map g = W) : ∃ π : Module.End ℤ W.Point, HasDeg π (Nat.card F) ∧ HasDeg (π - 1) (count V + 1) ∧
    ∀ x y h, ∃ h', π (.some x y h) = .some (x ^ Nat.card F) (y ^ Nat.card F) h' := by
  let _ := g.toAlgebra
  have := Fintype.ofFinite F
  obtain rfl : V.toAffine⁄κ = W := e
  have : (V.toAffine⁄κ).IsElliptic := inferInstanceAs (V.map _).IsElliptic
  rw [Nat.card_eq_fintype_card]
  exact ⟨frob κ V.toAffine F, hasDeg_frob _ F, (degree_frob_sub _ F).congr rfl (congrArg Nat.cast (card_point V V.isUnit_Δ.ne_zero)),
    fun _ _ => frob_some _ F⟩

theorem exists_prime_mem {K : Type*} [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ 𝔭.asIdeal :=
  have : Finite (𝓞 K ⧸ 𝔭.asIdeal) := Nat.finite_of_card_ne_zero (one_lt_norm 𝔭).ne_bot
  ⟨ringChar (𝓞 K ⧸ 𝔭.asIdeal), CharP.prime_ringChar _, Ideal.Quotient.eq_zero_iff_mem.1 (by simp)⟩

variable {k : IntermediateField ℚ Qbar} [NumberField k] (E : WeierstrassCurve k) {𝔭 : HeightOneSpectrum (𝓞 k)} {ℓ : ℕ}

section
variable [DecidableEq Qbar]

def act (σ : k.fixingSubgroup) : (E.toAffine⁄Qbar).Point →+ (E.toAffine⁄Qbar).Point := Point.map (k.fixingSubgroupEquiv σ).toAlgHom

theorem exists_reduction (g : IsGood E 𝔭) (hℓ : (ℓ : 𝓞 k) ∉ 𝔭.asIdeal) (𝔓 : Ideal (𝓞 Qbar)) [𝔓.IsPrime] [𝔓.LiesOver 𝔭.asIdeal] :
    ∃ (κ : Type) (_ : Field κ) (_ : DecidableEq κ) (_ : IsAlgClosed κ) (V : Affine κ) (_ : V.IsElliptic) (π : Module.End ℤ V.Point)
    (r : (E.toAffine⁄Qbar).Point →+ V.Point), HasDeg π (normOf 𝔭) ∧ HasDeg (π - 1) (normOf 𝔭 - trace E 𝔭 + 1) ∧
    (∀ P, ℓ • P = 0 → r P = 0 → P = 0) ∧ ∀ σ P, (r P = 0 → P = 0) →
      ((∀ x, σ.1 • x - x ∈ 𝔓) → r (act E σ P) = r P) ∧ ((∀ x, σ.1 • x - x ^ normOf 𝔭 ∈ 𝔓) → r (act E σ P) = π (r P)) := by
  obtain ⟨W, m⟩ := exists_model g
  have tr := (of_model m).2
  obtain ⟨d, c, hc⟩ := m
  obtain ⟨p, hp, mp⟩ := exists_prime_mem 𝔭
  have lies := 𝔓.mem_of_liesOver 𝔭.asIdeal
  obtain ⟨R, κ, _, _, _, i, f, j, H, hi, hf, equi⟩ := exists_place 𝔓 hp (by simpa using (lies _).1 mp)
  let _ := Classical.decEq κ
  let J := j.comp (algebraMap (𝓞 k) _)
  have ker (x) : f (J x) = 0 ↔ x ∈ 𝔭.asIdeal := (hf _).trans (lies x).symm
  let V : Affine κ := (W.map J).map f
  let W' : Affine Qbar := (W.map J).map i
  have : V.IsElliptic := ⟨by simpa [V, ker] using d⟩
  have : W'.IsElliptic := ⟨Ne.isUnit fun e => d ((ker _).1 (by
    rw [map_Δ, map_Δ, map_eq_zero_iff i H.injective] at e; rw [e, map_zero]))⟩
  obtain ⟨π, d₁, d₂, hπ⟩ := by
    let _ := Ideal.Quotient.field 𝔭.asIdeal
    have : Finite (𝓞 k ⧸ 𝔭.asIdeal) := Nat.finite_of_card_ne_zero (one_lt_norm 𝔭).ne_bot
    have : (W.map (Ideal.Quotient.mk 𝔭.asIdeal)).IsElliptic := ⟨Ne.isUnit (by rwa [map_Δ, Ne, Ideal.Quotient.eq_zero_iff_mem])⟩
    exact exists_frob (Ideal.Quotient.lift 𝔭.asIdeal (f.comp J) fun x => (ker x).2) (W.map (Ideal.Quotient.mk _)) (W := V) rfl
  obtain ⟨r, hr⟩ := H.exists_hom (W.map J) (E := W') (E' := V) rfl rfl
  obtain ⟨φ, hφ⟩ := exists_change (W := W') (W' := E.toAffine⁄Qbar) (c⁻¹.map (algebraMap k _)) <| by
    rw [show W' = (c • E).map (algebraMap k _) by rw [← hc]; ext <;> exact hi _, map_variableChange, inv_smul_smul]; rfl
  generalize c⁻¹ = c at hφ
  refine ⟨κ, _, _, ‹_›, V, ‹_›, π, r.comp φ, d₁, d₂.congr rfl (by rw [tr, normOf]; ring), ?_, ?_⟩
  · rintro (_ | ⟨x, y, h⟩) t (e : r _ = 0)
    · rfl
    obtain ⟨x', y', h', e'⟩ : ∃ x' y' h', φ (.some x y h) = .some x' y' h' := ⟨_, _, hφ x y h⟩
    have int := torsion_integral H (W.map J) (E := W') rfl (h := h') (n := ℓ) (by simpa using (ker ℓ).not.2 hℓ) (by rw [← e', ← map_nsmul, t, map_zero])
    have := hr (φ (.some x y h))
    rw [e, e'] at this
    cases this
    contradiction
  rintro σ (_ | ⟨x, y, h⟩) e
  · simp [← Point.zero_def]
  suffices ∀ (n : ℕ) (τ : Module.End ℤ V.Point), (∀ x y h, ∃ h', τ (.some x y h) = .some (x ^ n) (y ^ n) h') → (∀ x, σ.1 • x - x ^ n ∈ 𝔓) →
      r (φ (act E σ (.some x y h))) = τ (r (φ (.some x y h))) from ⟨fun h => this 1 1 (fun x y h => by simpa) (by simpa), this _ π hπ⟩
  intro n τ hτ hσ
  obtain ⟨x', y', h₁, h₂, e₁, e₂⟩ : ∃ x' y' h₁ h₂, φ (.some x y h) = .some x' y' h₁ ∧ φ (act E σ (.some x y h)) = .some (σ.1 x') (σ.1 y') h₂ := by
    obtain ⟨h', e⟩ : ∃ h', act E σ (.some x y h) = .some (σ.1 x) (σ.1 y) h' := ⟨_, rfl⟩
    obtain ⟨h₁, e₁⟩ := hφ _ _ h
    have fix (a : k) : σ.1 a = a := σ.2 a
    refine ⟨_, _, h₁, ?_⟩
    simpa [e, e₁, fix] using hφ _ _ h'
  have red := hr (.some x' y' h₁)
  rw [AddMonoidHom.comp_apply, e₁] at e
  rw [e₁, e₂]
  generalize r (.some x' y' h₁) = A at red e
  rcases red with _ | _ | ⟨x, y, h, h'⟩
  · cases e rfl
  obtain ⟨a, ia, fa⟩ := equi σ n hσ x
  obtain ⟨b, ib, fb⟩ := equi σ n hσ y
  obtain ⟨_, e⟩ := hτ _ _ h'
  rw [e]
  exact H.unique (hr _) (.of_eq a b ia ib fa fb) rfl

variable [E.IsElliptic] (ℓ) [hℓ : Fact ℓ.Prime]

theorem exists_tate : ∃ (e : (Fin 2 → ℤ_[ℓ]) ≃+ Motives.tateModule ℓ (E.toAffine⁄Qbar).Point)
    (ρ : k.fixingSubgroup →ₜ* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]), (∀ σ v n, act E σ ((e v).1 n) = (e (ρ σ *ᵥ v)).1 n) ∧
    ∀ 𝔭 σ, IsGood E 𝔭 → (ℓ : 𝓞 k) ∉ 𝔭.asIdeal →
      (InInertiaAt 𝔭 σ → ρ σ = 1) ∧ (IsFrobAt 𝔭 σ → (ρ σ).trace = trace E 𝔭 ∧ (ρ σ).det = (normOf 𝔭 : ℤ)) := by
  have : (E.toAffine⁄Qbar).IsElliptic := inferInstanceAs (E.map _).IsElliptic
  obtain ⟨div, card⟩ := torsion (E.toAffine⁄Qbar) hℓ.out.pos
  obtain ⟨F⟩ := exists_frame div card
  obtain ⟨ρ, hρ⟩ := F.exists_rep (act E) (by rintro (_ | _) <;> rfl) (by rintro _ _ (_ | _) <;> rfl) <| by
    rintro (_ | ⟨x, y, h⟩) σ
    · exact .of_forall fun _ => rfl
    have o (x) := ((Motives.GalQ.isOpen_apply x (σ.1 x)).preimage continuous_subtype_val).mem_nhds (x := σ) rfl
    filter_upwards [o x, o y] with τ hx hy
    exact (Point.some.injEq ..).mpr ⟨hx, hy⟩
  refine ⟨F.equiv, ρ, fun σ v n => hρ σ n v, fun 𝔭 σ g m => ?_⟩
  suffices ∀ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime → 𝔓.LiesOver 𝔭.asIdeal → ((∀ x, σ.1 • x - x ∈ 𝔓) → ρ σ = 1) ∧
      ((∀ x, σ.1 • x - x ^ normOf 𝔭 ∈ 𝔓) → (ρ σ).trace = trace E 𝔭 ∧ (ρ σ).det = (normOf 𝔭 : ℤ)) from
    ⟨fun ⟨𝔓, a, b, c⟩ => (this 𝔓 a b).1 c, fun ⟨𝔓, a, b, c⟩ => (this 𝔓 a b).2 c⟩
  intro 𝔓 _ _
  obtain ⟨κ, _, _, _, V, _, π, r, d₁, d₂, inj, equi⟩ := exists_reduction E g m 𝔓
  let q (n : ℕ) := r.comp (F.pt n)
  have hq : Embeds q := .of_one (by simp [q, F.zero]) (fun n v => (map_nsmul r ..).symm.trans (congrArg r (F.succ n v))) fun v e => by
    simpa only [pow_one] using (F.embeds 1 v).1 (inj _ ((F.succ 0 v).trans (F.zero v)) e)
  replace equi (n v) := equi σ (F.pt n v) fun e => (F.embeds n v).2 ((hq n v).1 e)
  simp only [hρ] at equi
  exact ⟨fun h => mulVec_injective (funext fun v => hq.ext fun n => by rw [one_mulVec]; exact (equi n v).1 h),
    fun h => trace_det d₁ d₂ hq fun n v => ((equi n v).2 h).symm⟩

end
end GaussianFoundations.SlidingFunctions.Elliptic
