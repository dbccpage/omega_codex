import Gln.Results.Clauses.EllipticCurves.ComplexMultiplication.DefinitionFieldSteps
import Gln.Results.Clauses.EllipticCurves.ComplexMultiplication.SemisimpleTateModuleLimit

set_option autoImplicit false

noncomputable section

open Matrix Map

namespace MainClauses.ArithmeticGeometry.Law

open FontaineMazurTheory.Elliptic MainClauses.ArithmeticGeometry.Elliptic

namespace Limit

variable {R S T G : Type} [CommRing R] [CommRing S] [CommRing T] [Group G]

def TraceDetIdentitiesAfterMap (π : R →+* S) (ρ : G →* Matrix (Fin 2) (Fin 2) R) (p q : G → Prop) (X : Matrix (Fin 2) (Fin 2) ℤ) (Y : Matrix (Fin 2) (Fin 2) R) : Prop :=
  π Y.trace = π X.trace ∧ π Y.det = π X.det ∧
    ∀ g, (p g → π.mapMatrix (ρ g * Y) = π.mapMatrix (Y * ρ g)) ∧ (q g → π.mapMatrix (ρ g * Y) = π.mapMatrix (-(Y * ρ g)))

theorem level {A : Type} [AddCommGroup A] {N : ℕ} [NeZero N] (π : R →+* ZMod N)
    (b : (Fin 2 → R) →+ A) (hb : ∀ v w, b v = b w ↔ ∀ i, π (v i) = π (w i))
    (e : (Fin 2 → ZMod N) →+ A) (inj : Function.Injective e) (mem : ∀ v, b v ∈ e.range)
    (f : G → A → A) (ρ : G →* Matrix (Fin 2) (Fin 2) R) (hρ : ∀ g v, f g (b v) = b (ρ g *ᵥ v)) (p q : G → Prop)
    (X : Matrix (Fin 2) (Fin 2) ℤ)
    (hX : ∀ g (M : GL (Fin 2) (ZMod N)), (∀ v, f g (e v) = e (M.val *ᵥ v)) →
      (p g → M.val * X.map ((↑) : ℤ → ZMod N) = X.map ((↑) : ℤ → ZMod N) * M.val) ∧
      (q g → M.val * X.map ((↑) : ℤ → ZMod N) = -(X.map ((↑) : ℤ → ZMod N) * M.val))) :
    ∃ Y, TraceDetIdentitiesAfterMap π ρ p q X Y := by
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
  · have h := hX g (P * U g * P⁻¹) fun v => ?_
    · simp only [map_mul, map_neg, hY, ← hU]
      refine h.imp (fun h a => ?_) fun h a => ?_
      all_goals
        have := congrArg (fun t => P⁻¹.val * t * P.val) (h a)
        simpa only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one, mul_neg, neg_mul] using this
    · have h1 : (fun i => π (s ((P⁻¹.val *ᵥ v) i))) = P⁻¹.val *ᵥ v := funext fun i => hs _
      have h2 : b (fun i => s ((P⁻¹.val *ᵥ v) i)) = e v := by
        rw [hP, h1, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      rw [← h2, hρ, hP, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU]
      congr 2
      generalize P⁻¹.val *ᵥ v = w
      funext i
      simp [Matrix.mulVec, dotProduct, hs]

variable {π : R →+* S} {ρ : G →* Matrix (Fin 2) (Fin 2) R} {p q : G → Prop} {X : Matrix (Fin 2) (Fin 2) ℤ} {Y Z : Matrix (Fin 2) (Fin 2) R}

theorem TraceDetIdentitiesAfterMap.congr (e : π.mapMatrix Y = π.mapMatrix Z) (h : TraceDetIdentitiesAfterMap π ρ p q X Y) : TraceDetIdentitiesAfterMap π ρ p q X Z := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun g => ?_⟩
  · rw [← h1, limit_map_trace, limit_map_trace, e]
  · rw [← h2, RingHom.map_det, RingHom.map_det, e]
  · have := h3 g
    simp only [map_mul, map_neg] at this ⊢
    rwa [e] at this

theorem TraceDetIdentitiesAfterMap.comp (φ : S →+* T) (h : TraceDetIdentitiesAfterMap π ρ p q X Y) : TraceDetIdentitiesAfterMap (φ.comp π) ρ p q X Y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨congrArg φ h1, congrArg φ h2, fun g => (h3 g).imp (fun h a => ?_) fun h a => ?_⟩
  all_goals
    ext i j
    exact congrArg φ (congrFun (congrFun (h a) i) j)

end Limit

theorem st_limit : St_limit := by
  classical
  intro K _ _ W _ X s zero hX ℓ _ ρ hρ
  obtain ⟨b, hb, hρ⟩ := hρ
  obtain ⟨v, hv⟩ := FontaineMazurTheory.Local.Periods.Tate.exists_forall_residues (ℓ := ℓ) (ι := Fin 2 × Fin 2)
    (p := fun n v => Limit.TraceDetIdentitiesAfterMap (PadicInt.toZModPow n) ρ (fun g => g s = s) (fun g => g s = -s) X (Matrix.of fun i j => v (i, j)))
    (fun n v w h => Limit.TraceDetIdentitiesAfterMap.congr (by ext i j; exact h (i, j)))
    (fun n v h => by
      have := h.comp (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n)))
      rwa [PadicInt.zmod_cast_comp_toZModPow n (n + 1) n.le_succ] at this)
    (fun n => by
      obtain ⟨e, he, hX⟩ := hX (ℓ ^ n)
      obtain ⟨Y, hY⟩ := Limit.level (PadicInt.toZModPow n) (b n) (fun _ _ => hb.eq_iff) e he.injective
        (fun v => he.mem_range _ (hb.torsion n v))
        (fun (g : Gal(AlgebraicClosure K/K)) x => ptMap W (g : _ →ₐ[K] _) x) ρ (fun g v => hρ g n v) _ _ X hX
      exact ⟨fun x => Y x.1 x.2, hY⟩)
  refine ⟨Matrix.of fun i j => v (i, j), (PadicInt.ext_of_toZModPow.1 fun n => (hv n).1).trans (by rw [zero, Int.cast_zero]),
    (PadicInt.ext_of_toZModPow.1 fun n => (hv n).2.1).trans (by rw [Int.cast_neg, neg_neg]), fun g => ⟨fun a => ?_, fun a => ?_⟩⟩
  · exact Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun n => congrFun (congrFun (((hv n).2.2 g).1 a) i) j
  · exact Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun n => congrFun (congrFun (((hv n).2.2 g).2 a) i) j

end MainClauses.ArithmeticGeometry.Law
