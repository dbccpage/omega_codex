import Gln.Results.AllFields.WeilDeligne.GrothendieckMonodromyTheorem

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Topology Filter

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry FunctorialLifts
open Place (WeilDeligne)
open RamanujanSelberg (Pl)
open LocalCorrespondence (lf)
open LocalCorrespondence.LF (deg)

namespace GrothendieckMonodromyTheorem
variable {F : Type} [Field F] [NumberField F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} {ℓ : ℕ} [Fact ℓ.Prime]
  {ρ : Admissible (PadicAlgCl ℓ) F E n} {v : Pl F} {c : AlgebraicClosure F →+* (lf v).Kb}

theorem entry (away : (ℓ : 𝓞 F) ∉ v.asIdeal) {l N T} (D : Data ρ c l N T) {j τ} (H : HasEntries j ρ τ) (i) (t : Emb F (E i)) (u : Pl (E i)) (e : LocalCorrespondence.Ext (lf v) (lf u))
    (th : ∀ y : E i, e.b (c (t y)) = algebraMap (lf u).K _ (algebraMap (E i) _ y)) :
    ∃ V, Place.IsWeilDeligneAt (τ i) u V ∧ ∃ X : GL (Fin (n i)) (PadicAlgCl ℓ), V.N * X.val = X.val * N i t ∧ ∀ w' w, e.Im w' w → V.ρ w' * X.val = X.val * ((l w).left i t).val := by
  obtain ⟨κ, f, cκ, im, pos, q, d, pow⟩ := extension e
  have gal (w z) : e.b (c ((l (κ w)).right z)) = w.1.1 (e.b (c z)) := by rw [D.galois, (im w _).2 rfl]
  have fix (w) : act (l (κ w)).right⁻¹ t = t := AlgHom.ext fun y => (l (κ w)).right.symm_apply_eq.2 (c.injective (e.b.injective (by
    rw [gal, th]
    exact (th y).trans (w.1.1.commutes _).symm)))
  let A : (lf u).W →* GL (Fin (n i)) (PadicAlgCl ℓ) := .mk' (fun w => (l (κ w)).left i t) fun a b => by
    rw [map_mul, map_mul]
    exact congrArg (_ * (l (κ b)).left i ·) (fix a)
  let U : WeilDeligne (lf u) (PadicAlgCl ℓ) (n i) := ⟨(Units.coeHom _).comp A, N i t, isOpen_ker _
    (mem_of_superset (cκ.tendsto' 1 1 κ.map_one (D.smooth i t)) fun w h => congrArg Units.val h), D.nil i t, fun w => by
      have := D.rel (κ w) i t
      rwa [fix, d, _root_.zpow_mul, _root_.zpow_natCast, ← Nat.cast_pow, ← q] at this⟩
  have zero {w} : deg (κ w) = 0 ↔ deg w = 0 := by rw [d, mul_eq_zero_iff_left (by omega)]
  have tame : Tame (T ∘ κ) := by
    obtain ⟨add, ct, a, da, ne⟩ := id D.tame
    obtain ⟨m, pos, w, h⟩ := pow a
    exact ⟨fun a b p q => (congrArg T (κ.map_mul a b)).trans (add _ _ (zero.2 p) (zero.2 q)), ct.comp cκ.continuousOn fun _ => zero.2,
      w, zero.1 (by rw [← h, deg_pow, da, mul_zero]), (congrArg T h).symm.trans_ne (D.tame.ne_pow da ne pos)⟩
  obtain ⟨J, hJ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := AlgebraicClosure (E i)) t
  obtain ⟨g, hg⟩ := Place.LocalGaloisReading.differ (.id _) (J.comp (j i).symm.toAlgHom).toRingHom fun a => (AlgHom.commutes _ a).symm
  have hg (z) : g (j i z) = J z := (hg _).trans (congrArg J ((j i).symm_apply_apply z))
  have hJ (y) : J (algebraMap (E i) _ y) = t y := AlgHom.congr_fun hJ y
  let c' := e.b.toRingHom.comp (c.comp J.toRingHom)
  have o (y) : c' (algebraMap (E i) _ y) = algebraMap (lf u).K _ (algebraMap (E i) _ y) := (congrArg (fun z => e.b (c z)) (hJ y)).trans (th y)
  obtain ⟨φ, -, res⟩ := Place.LocalGaloisReading.restrict c' o
  obtain ⟨Φ, dΦ⟩ := (Place.result.1 (E i)).1 u
  let t₀ : Emb F (E i) := (j i).toAlgHom.comp (IsScalarTower.toAlgHom F (E i) _)
  have mul (a b) : (ρ.1 (a * b)).left i t₀ = (ρ.1 a).left i t₀ * (ρ.1 b).left i (act a⁻¹ t₀) := by
    rw [map_mul]
    exact congrArg (fun k => _ * (ρ.1 b).left i (act k⁻¹ t₀)) (ρ.2 a)
  obtain ⟨V, G, X, p, q⟩ := criterion (R := (τ i).comp φ) U (Z := (ρ.1 g⁻¹).left i t₀) tame (fun w => by
    have k (z) : (g⁻¹ * (l (κ w)).right * g) (j i z) = j i (φ w.1.1 z) := g.symm_apply_eq.2 (c.injective (e.b.injective ((gal w (g (j i z))).trans (by
      rw [hg, hg]
      exact (res ..).symm))))
    have a := mul (g⁻¹ * (l (κ w)).right * g) g⁻¹
    have b := D.eq (κ w) i t
    rw [mul_inv_cancel_right, mul, ← H i _ _ k, show act g⁻¹⁻¹ t₀ = t from AlgHom.ext fun y => (hg _).trans (hJ y),
      show act (g⁻¹ * (l (κ w)).right * g)⁻¹ t₀ = t₀ from AlgHom.ext fun y => (g⁻¹ * (l (κ w)).right * g).symm_apply_eq.2 ((k _).trans (congrArg (j i) ((φ w.1.1).commutes y))).symm] at a
    rw [fix] at b
    exact (congrArg Units.val a.symm).trans (congrArg (((ρ.1 g⁻¹).left i t₀).val * ·) b)) dΦ
  exact ⟨V, ⟨_, ⟨c', o, fun s g e => congrArg (τ i) (AlgEquiv.ext fun z => c'.injective ((res s z).trans (e z).symm))⟩, .inl ⟨mt (mem_iff e ℓ).1 away, G⟩⟩,
    X, p, fun w' w h => (im w' w).1 h ▸ q w'⟩

end GrothendieckMonodromyTheorem
open GrothendieckMonodromyTheorem

theorem a_attachedB : A_attachedB := fun x ε rec L F _ _ s E _ _ _ n ψ _ ℓ _ j ι ρ ⟨τ, H, C⟩ => ⟨fun v c away o => by
  obtain ⟨l, N, T, Φ, D, dΦ, hT⟩ := exists_data away ((((((FunctorialLifts.result x ε rec L F).2.2.2.2.2.2 s E n).2.2.2.2 ℓ j ι).shapiro.2 ρ).2 τ H).1.2 fun i => (C i).1.continuous) o
  have map {m : ℕ} {A B A' B' : Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)} (e : A * B = A' * B') : A.map ι.toRingHom * B.map ι.toRingHom = A'.map ι.toRingHom * B'.map ι.toRingHom := by
    rw [← Matrix.map_mul, e, Matrix.map_mul]
  refine ⟨(toComplex ι.toRingHom).comp l, fun i t => (N i t).map ι.toRingHom, Φ, T, ⟨D.galois, fun w i t => ?_, fun i t u e th => ?_⟩, dΦ, D.tame.1, D.tame.2.1, D.tame.2.2,
    fun k g a z ex => SemidirectProduct.ext (funext₂ fun i t => Units.ext ?_) ((ρ.2 _).trans (mul_one _).symm)⟩
  · refine (map ((D.rel w i t).trans (smul_mul_assoc ..).symm)).trans (.trans (congrArg (· * _) (Matrix.ext fun _ _ => (map_mul ι _ _).trans ?_)) (smul_mul_assoc ..))
    rw [map_zpow₀, map_natCast, LocalCorrespondence.LF.nrm, mul_one, Complex.cpow_intCast]
    rfl
  · obtain ⟨V, wd, X, p, q⟩ := entry away D H i t u e th
    obtain ⟨Y, p', q'⟩ := ((Place.result.2 x ε rec L (E i)).1 ℓ _ ι _ _ (C i).1 (C i).2.2.1 (C i).2.2.2).semisimple (C i).2.1 u V wd
    simp only [_root_.one_zpow, Units.val_one, mul_one] at q'
    exact ⟨Y * GeneralLinearGroup.map ι.toRingHom X, LiftsAlongModels.chain (map p) p', fun w' w h => LiftsAlongModels.chain (map (q w' w h)) (q' w')⟩
  · refine (congrArg ι.toRingHom.mapMatrix (D.eq _ i t)).trans ?_
    rw [map_mul, hT k g z, Rest.WeilDeligneOperations₂.map_exp ι (D.nil ..), ← ex]
    rfl⟩

end SectionsAndComplements.Close.Gq
