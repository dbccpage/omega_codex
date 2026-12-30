import Gln.GaussianModel.Ramanujan.Variety.Dimension.Family.SurjectiveFibres

noncomputable section
namespace RamanujanBound.Variety.Family
open MvPolynomial

private theorem exists_lift {R K E : Type} [CommRing R] [CommRing K] [CommRing E] (α : R →+* K) (inj : Function.Injective α)
    (frac : ∀ z, ∃ p q, IsUnit (α q) ∧ z * α q = α p) (ψ : R →+* E) (h : ∀ q, IsUnit (α q) → IsUnit (ψ q)) : ∃ g : K →+* E, ∀ p, g (α p) = ψ p := by
  algebraize [α]
  have : IsLocalization ((IsUnit.submonoid K).comap α) K :=
    (isLocalization_iff ..).2 ⟨(·.2), fun z => let ⟨p, q, u, e⟩ := frac z; ⟨⟨p, q, u⟩, e⟩, fun e => ⟨1, by rw [inj e]⟩⟩
  exact ⟨IsLocalization.lift (M := (IsUnit.submonoid K).comap α) fun q => h q q.2, IsLocalization.lift_eq _⟩

private theorem bijective_of_lift {A B : Type} [CommRing A] [CommRing B] {p : Ideal A} {q : Ideal B} [p.IsPrime] [q.IsPrime] (ρ : A →+* B)
    (h : p = q.comap ρ) (g : B →+* Localization.AtPrime p) (l : ∀ s, g (ρ s) = algebraMap A _ s)
    (r : (Localization.localRingHom p q ρ h).comp g = algebraMap B _) : Function.Bijective (Localization.localRingHom p q ρ h) := by
  have r (b) : Localization.localRingHom p q ρ h (g b) = algebraMap B _ b := congr($r b)
  have u (b : q.primeCompl) : IsUnit (g b) := .of_map (Localization.localRingHom p q ρ h) _ (r b ▸ IsLocalization.map_units _ b)
  exact (RingEquiv.ofRingHom (Localization.localRingHom p q ρ h) (IsLocalization.lift u) (IsLocalization.ringHom_ext q.primeCompl (by ext; simp [r]))
    (IsLocalization.ringHom_ext p.primeCompl (by ext; simp [l]))).bijective

variable {k : Type} [Field k] {P : Variety k} {ι K : Type} (F : P.Family ι) [CommRing K] [Algebra k K] {a : ι → K} (y : (F.fibre a).Point)

def localMap : ((F.fibreMap a).pt y).Ring →+* y.Ring := Localization.localRingHom _ _ (F.fibreMap a).ring (Ideal.ext fun _ => F.mem_pt_fibre y)

instance : IsLocalHom (F.localMap y) := Localization.isLocalHom_localRingHom ..

theorem localMap_algebraMap (s : P.A) : F.localMap y (algebraMap P.A _ s) = algebraMap _ _ ((F.fibreMap a).ring s) := Localization.localRingHom_to_map ..

theorem bijective_localMap [Fintype ι] (ha : AlgebraicIndependent k a) (frac : ∀ z, ∃ p q : MvPolynomial ι k, IsUnit (q.aeval a) ∧ z * q.aeval a = p.aeval a) :
    Function.Bijective (F.localMap y) := by
  have unit {s} (h : s ∉ ((F.fibreMap a).pt y).ideal) := IsLocalization.map_units (M := ((F.fibreMap a).pt y).ideal.primeCompl) ((F.fibreMap a).pt y).Ring ⟨s, h⟩
  obtain ⟨ψ, o⟩ := F.exists_over (unit (F.denom_notMem.2 (F.den_notMem_pt y)))
  let j := (algebraMap (F.fibre a).A y.Ring).comp (algebraMap K _)
  have o' := (F.over_fibre a).comp (algebraMap _ y.Ring)
  rw [← show (F.localMap y).comp (algebraMap P.A _) = (algebraMap _ y.Ring).comp (F.fibreMap a).ring from RingHom.ext (F.localMap_algebraMap y)] at o'
  have e := ringHom_ext (fun c => ((o.comp (F.localMap y)).const c).trans (o'.const c).symm)
    fun i => ((unit (F.den_notMem_pt y i)).map (F.localMap y)).mul_right_cancel (((o.comp (F.localMap y)).num i).symm.trans (o'.num i))
  have e (p) : F.localMap y (ψ p) = j (p.aeval a) := RingHom.congr_fun e p
  obtain ⟨β, hβ⟩ : ∃ β : K →+* _, ∀ p, β (aeval a p) = ψ p :=
    exists_lift (aeval (R := k) a).toRingHom ha frac ψ fun q u => .of_map (F.localMap y) _ (e q ▸ u.map j)
  obtain ⟨g, l, r⟩ := F.exists_fibre_lift (a := a) β (algebraMap P.A _) (fun c => by rw [← o.const, ← hβ, aeval_C]) fun i => by rw [o.num, ← hβ, aeval_X]
  refine bijective_of_lift _ _ g r (F.fibre_ext (fun z => ?_) fun s => (congrArg (F.localMap y) (r s)).trans (F.localMap_algebraMap y s))
  obtain ⟨p, q, u, h⟩ := frac z
  show F.localMap y (g _) = j z
  refine (u.map j).mul_right_cancel ?_
  rw [← map_mul j, h, ← e, ← e, l, ← hβ, ← hβ, ← h, map_mul, map_mul]

end RamanujanBound.Variety.Family
