import Gln.Results.Clauses.EllipticCurves.ComplexMultiplication.SemisimplicitySteps
import Gln.Reciprocity.FontaineMazur.Local.Periods.TateCurve.Basis

set_option autoImplicit false

noncomputable section

open Matrix Map

namespace MainClauses.ArithmeticGeometry.Elliptic

open FontaineMazurTheory.Elliptic

theorem limit_conj {T : Type} [Monoid T] (P U : Tˣ) (X : T)
    (h : Commute ((P * U * P⁻¹).val * X * (P * U * P⁻¹)⁻¹.val) X) :
    Commute (U.val * (P⁻¹.val * X * P.val) * U⁻¹.val) (P⁻¹.val * X * P.val) := by
  have := congrArg (fun t => P⁻¹.val * t * P.val) h.eq
  simp only [Units.val_mul, _root_.mul_inv_rev, inv_inv, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul,
    mul_one] at this
  simp only [Commute, SemiconjBy, mul_assoc]
  exact this

theorem limit_change {R A : Type} [CommRing R] [AddCommGroup A] {N : ℕ} [NeZero N] (π : R →+* ZMod N)
    (b : (Fin 2 → R) →+ A) (hb : ∀ v w, b v = b w ↔ ∀ i, π (v i) = π (w i))
    (e : (Fin 2 → ZMod N) →+ A) (inj : Function.Injective e) (mem : ∀ v, b v ∈ e.range) :
    ∃ P : GL (Fin 2) (ZMod N), ∀ v, b v = e (P.val *ᵥ fun i => π (v i)) := by
  choose s hs using ZMod.ringHom_surjective π
  choose c hc using fun x : Fin 2 → ZMod N => AddMonoidHom.mem_range.1 (mem fun i => s (x i))
  have add : ∀ x y, c (x + y) = c x + c y := fun x y => inj (by
    rw [map_add, hc, hc, hc, ← map_add, hb]
    intro i
    simp [hs])
  let c' : (Fin 2 → ZMod N) →ₗ[ZMod N] (Fin 2 → ZMod N) := (AddMonoidHom.mk' c add).toZModLinearMap N
  have hP : ∀ x, LinearMap.toMatrix' c' *ᵥ x = c x := fun x => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  have cinj : Function.Injective c := fun x y h => by
    have h' := congrArg e h
    rw [hc, hc, hb] at h'
    funext i
    simpa [hs] using h' i
  have unit : IsUnit (LinearMap.toMatrix' c') := by
    rw [← Matrix.mulVec_surjective_iff_isUnit]
    intro y
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective cinj y
    exact ⟨x, (hP x).trans hx⟩
  obtain ⟨P, hP'⟩ := unit
  refine ⟨P, fun v => ?_⟩
  rw [hP', hP, hc, hb]
  intro i
  rw [hs]

def LimitCond {R S G : Type} [CommRing R] [CommRing S] [Group G] (π : R →+* S) (ρ : G →* Matrix (Fin 2) (Fin 2) R)
    (X : Matrix (Fin 2) (Fin 2) ℤ) (Y : Matrix (Fin 2) (Fin 2) R) : Prop :=
  π Y.trace = π X.trace ∧ π Y.det = π X.det ∧
    ∀ g, π.mapMatrix (ρ g * Y * ρ g⁻¹ * Y) = π.mapMatrix (Y * (ρ g * Y * ρ g⁻¹))

theorem limit_map_trace {R S : Type} [CommRing R] [CommRing S] (π : R →+* S) (Y : Matrix (Fin 2) (Fin 2) R) :
    π Y.trace = (π.mapMatrix Y).trace := by
  simp [Matrix.trace_fin_two]

theorem limit_level {R A G : Type} [CommRing R] [AddCommGroup A] [Group G] {N : ℕ} [NeZero N] (π : R →+* ZMod N)
    (b : (Fin 2 → R) →+ A) (hb : ∀ v w, b v = b w ↔ ∀ i, π (v i) = π (w i))
    (e : (Fin 2 → ZMod N) →+ A) (inj : Function.Injective e) (mem : ∀ v, b v ∈ e.range)
    (f : G → A → A) (ρ : G →* Matrix (Fin 2) (Fin 2) R) (hρ : ∀ g v, f g (b v) = b (ρ g *ᵥ v))
    (X : Matrix (Fin 2) (Fin 2) ℤ)
    (hX : ∀ g (M : GL (Fin 2) (ZMod N)), (∀ v, f g (e v) = e (M.val *ᵥ v)) →
      Commute (M.val * X.map ((↑) : ℤ → ZMod N) * M⁻¹.val) (X.map ((↑) : ℤ → ZMod N))) :
    ∃ Y, LimitCond π ρ X Y := by
  obtain ⟨P, hP⟩ := limit_change π b hb e inj mem
  choose s hs using ZMod.ringHom_surjective π
  let U : G →* (Matrix (Fin 2) (Fin 2) (ZMod N))ˣ :=
    ((π.mapMatrix : Matrix (Fin 2) (Fin 2) R →+* _).toMonoidHom.comp ρ).toHomUnits
  have hU : ∀ g, (U g).val = π.mapMatrix (ρ g) := fun g => rfl
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin 2) (Fin 2) R,
      π.mapMatrix Y = P⁻¹.val * X.map ((↑) : ℤ → ZMod N) * P.val :=
    ⟨(P⁻¹.val * X.map ((↑) : ℤ → ZMod N) * P.val).map s, by
      ext i j
      exact hs _⟩
  refine ⟨Y, ?_, ?_, fun g => ?_⟩
  · rw [limit_map_trace, hY, Matrix.trace_mul_cycle, Units.mul_inv, one_mul]
    simp [Matrix.trace_fin_two]
  · rw [RingHom.map_det, hY, Matrix.det_units_conj']
    simp [Matrix.det_fin_two]
  · have h := limit_conj P (U g) _ (hX g (P * U g * P⁻¹) fun v => ?_)
    · rw [← map_inv, hU, hU, ← hY] at h
      simpa only [map_mul] using h.eq
    · have h1 : (fun i => π (s ((P⁻¹.val *ᵥ v) i))) = P⁻¹.val *ᵥ v := funext fun i => hs _
      have h2 : b (fun i => s ((P⁻¹.val *ᵥ v) i)) = e v := by
        rw [hP, h1, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      rw [← h2, hρ, hP, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU]
      congr 2
      generalize P⁻¹.val *ᵥ v = w
      funext i
      simp [Matrix.mulVec, dotProduct, hs]

theorem LimitCond.congr {R S G : Type} [CommRing R] [CommRing S] [Group G] {π : R →+* S}
    {ρ : G →* Matrix (Fin 2) (Fin 2) R} {X : Matrix (Fin 2) (Fin 2) ℤ} {Y Z : Matrix (Fin 2) (Fin 2) R}
    (e : π.mapMatrix Y = π.mapMatrix Z) (h : LimitCond π ρ X Y) : LimitCond π ρ X Z := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun g => ?_⟩
  · rw [← h1, limit_map_trace, limit_map_trace, e]
  · rw [← h2, RingHom.map_det, RingHom.map_det, e]
  · have := h3 g
    simp only [map_mul] at this ⊢
    rwa [e] at this

theorem LimitCond.comp {R S T G : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] {π : R →+* S} (φ : S →+* T)
    {ρ : G →* Matrix (Fin 2) (Fin 2) R} {X : Matrix (Fin 2) (Fin 2) ℤ} {Y : Matrix (Fin 2) (Fin 2) R}
    (h : LimitCond π ρ X Y) : LimitCond (φ.comp π) ρ X Y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨congrArg φ h1, congrArg φ h2, fun g => ?_⟩
  ext i j
  exact congrArg φ (congrFun (congrFun (h3 g) i) j)

theorem st_limit : St_limit := by
  classical
  intro K _ _ W _ ℓ _ X ρ hρ hX
  obtain ⟨b, hb, hρ⟩ := hρ
  obtain ⟨v, hv⟩ := FontaineMazurTheory.Local.Periods.Tate.exists_forall_residues (ℓ := ℓ) (ι := Fin 2 × Fin 2)
    (p := fun n v => LimitCond (PadicInt.toZModPow n) ρ X (Matrix.of fun i j => v (i, j)))
    (fun n v w h => LimitCond.congr (by ext i j; exact h (i, j)))
    (fun n v h => by
      have := h.comp (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n)))
      rwa [PadicInt.zmod_cast_comp_toZModPow n (n + 1) n.le_succ] at this)
    (fun n => by
      obtain ⟨e, he, hX⟩ := hX n
      obtain ⟨Y, hY⟩ := limit_level (PadicInt.toZModPow n) (b n) (fun _ _ => hb.eq_iff) e he.injective
        (fun v => he.mem_range _ (hb.torsion n v))
        (fun (g : Gal(AlgebraicClosure K/K)) x => ptMap W (g : _ →ₐ[K] _) x) ρ (fun g v => hρ g n v) X hX
      exact ⟨fun x => Y x.1 x.2, hY⟩)
  refine ⟨Matrix.of fun i j => v (i, j), PadicInt.ext_of_toZModPow.1 fun n => (hv n).1,
    PadicInt.ext_of_toZModPow.1 fun n => (hv n).2.1, fun g => ?_⟩
  refine Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun n => ?_
  exact congrFun (congrFun ((hv n).2.2 g) i) j

end MainClauses.ArithmeticGeometry.Elliptic
