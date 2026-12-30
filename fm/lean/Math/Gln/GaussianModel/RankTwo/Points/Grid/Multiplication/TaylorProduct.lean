import Gln.GaussianModel.RankTwo.Points.Grid.OrdinaryGridRing
import Gln.GaussianModel.RankTwo.Points.Grid.Multiplication.NilpotentTranslations

noncomputable section
namespace RankTwoForms.Points.Grid.Net
open TensorProduct Function
open Algebra.TensorProduct (includeLeft includeRight)

variable {n e k : ℕ} {p : RayPrime} {a b : Side n} {V U : Type} [AddCommGroup V] [Module (LocalRingAtPrime p) V] {Z : Fin n → Fin n → Submodule (LocalRingAtPrime p) V}
  [CommRing U] [Algebra (LocalRingAtPrime p) U] (N : Net e p a b Z) (c : Fin n) {υ ξ : U}

theorem exists_algHom (r) (h : (υ - a.pt r) ^ a.d = 0) (h' : (ξ - b.pt c) ^ b.d = 0) : ∃ φ : N.T r c →ₐ[LocalRingAtPrime p] U, φ (N.u r c) = υ ∧ φ (N.x r c) = ξ :=
  ⟨(Algebra.TensorProduct.productMap (Jet.lift (x := υ) (by simpa)) (Jet.lift (x := ξ) (by simpa))).comp (N.iso r c).symm.toAlgHom,
    by simp [← N.iso_u], by simp [← N.iso_x]⟩

variable (U) in
def tensorColumnEval : V ⊗[LocalRingAtPrime p] U →ₗ[LocalRingAtPrime p] ∀ r, N.T r c ⊗[LocalRingAtPrime p] U := .pi fun r => (N.eval r c).rTensor U

variable (U) in
def multipliers : Subalgebra (LocalRingAtPrime p) (∀ r, N.T r c ⊗[LocalRingAtPrime p] U) := ((N.tensorColumnEval U c).range / (N.tensorColumnEval U c).range).toSubalgebra
  (fun _ h => by rwa [one_mul]) fun _ _ h k _ m => by rw [mul_assoc]; exact h _ (k _ m)

theorem mem_multipliers {f : ∀ r, N.T r c} (w : U) (h : ∀ i j l, j ≤ a.ℓ * (i + e) → l ≤ b.ℓ * (i + e) →
    f * ((N.t · c) ^ i * (N.u · c) ^ j * (N.x · c) ^ l) ∈ ring (LocalRingAtPrime p) a.ℓ b.ℓ e (N.t · c) (N.u · c) (N.x · c)) : (f · ⊗ₜ w) ∈ N.multipliers U c := by
  rintro _ ⟨z, rfl⟩
  induction z with
  | tmul v w' =>
    obtain ⟨v', h⟩ := (N.mem_ring_at (·) fun _ => c).1 <| ring_le (U := .comap (.mulLeft _ f) (ring (LocalRingAtPrime p) a.ℓ b.ℓ e (N.t · c) (N.u · c) (N.x · c))) h <|
      (N.mem_ring_at (·) fun _ => c).2 ⟨v, fun _ => rfl⟩
    exact ⟨v' ⊗ₜ (w * w'), funext fun r => by simp [tensorColumnEval, h]⟩
  | add _ _ h k => rw [map_add, mul_add]; exact add_mem h k

variable [Module.Free (LocalRingAtPrime p) V] [Module.Finite (LocalRingAtPrime p) U]

theorem exists_taylor (h : υ ^ k = 0) (h' : (ξ - b.pt c) ^ b.d = 0) (le : k ≤ a.d) : ∃ π : V ⊗[LocalRingAtPrime p] V →ₗ[LocalRingAtPrime p] V ⊗[LocalRingAtPrime p] U, ∀ r,
    ∃ G : V →ₗ[LocalRingAtPrime p] N.T r c ⊗[LocalRingAtPrime p] U, (∀ v v', (N.eval r c).rTensor U (π (v ⊗ₜ v')) = ((p : ℕ) ^ (4 * e) * N.t r c ^ e * N.eval r c v) • G v') ∧
      (∀ v ∈ Z r c, algebraMap (N.T r c) _ ((N.u r c - a.pt r) ^ (a.d - k)) ∣ G v) ∧
      ∀ i j, ∃ v, algebraMap (N.T r c) _ ((N.u r c - a.pt r) ^ (a.d - k)) ∣ (algebraMap _ _ (N.u r c) + 1 ⊗ₜ υ) ^ i * (1 ⊗ₜ ξ) ^ j - G v := by
  let A r := N.T r c ⊗[LocalRingAtPrime p] U
  let ι : (∀ r, N.T r c) →ₐ[LocalRingAtPrime p] ∀ r, A r := .pi fun r => includeLeft.comp (Pi.evalAlgHom _ _ r)
  let κ : U →ₐ[LocalRingAtPrime p] ∀ r, A r := .pi fun _ => includeRight
  let u := ι (N.u · c); let x := ι (N.x · c)
  have hu r : (u r - a.pt r) ^ a.d = 0 := by simpa only [map_pow, map_sub, map_natCast, map_zero] using! congrArg (algebraMap _ (A r)) (N.u_pow r c)
  have hx r : (x r - b.pt c) ^ b.d = 0 := by simpa only [map_pow, map_sub, map_natCast, map_zero] using! congrArg (algebraMap _ (A r)) (N.x_pow r c)
  have hυ r : κ υ r ^ k = 0 := by simpa using congrArg (κ · r) h
  have hξ r : (κ ξ r - b.pt c) ^ b.d = 0 := by simpa using congrArg (κ · r) h'
  have unit : IsUnit ((u + κ υ) ^ a.ℓ - κ ξ ^ b.ℓ) := Pi.isUnit_iff.2 fun r => isUnit_pow_sub_pow (p := p) (u := u r + κ υ r) (y := a.pt r) (d := a.d + k)
    (by rw [add_sub_right_comm]; exact add_pow_add_eq_zero (hu r) (hυ r)) (hξ r) (by simpa [N.row.fermat, N.col.fermat] using N.ne r c)
  obtain ⟨t, ht⟩ := exists_eq_mul_left_of_dvd (unit.dvd (a := ((p : ℕ) : ∀ r, A r)))
  let R := ring (LocalRingAtPrime p) a.ℓ b.ℓ e t (u + κ υ) (κ ξ)
  have mem {g} (m : g ∈ R) : (p : ℕ) ^ (4 * e) * ι (N.t · c) ^ e * g ∈ N.multipliers U c := by
    have right w : κ w ∈ N.multipliers U c := N.mem_multipliers c (f := 1) w fun i _ _ h k => by rw [one_mul]; exact Grid.mem_ring i h k
    refine shift_mem (u := u) (x := x) p.2 N.row.level N.col.level ?_ ht.symm ?_ unit (fun f m => ?_) (by simpa using right υ)
      (sub_mem (right ξ) (N.mem_multipliers c (f := (N.x · c)) 1 fun i j l h _ => ?_)) (funext fun r => ?_) (funext fun r => ?_) m
    · simpa only [map_mul, map_pow, map_sub, map_natCast] using congrArg ι (show (N.t · c) * ((N.u · c) ^ a.ℓ - (N.x · c) ^ b.ℓ) = (p : ℕ) from funext (N.t_mul · c))
    · simpa only [map_pow, map_sub] using (Pi.isUnit_iff.2 (N.isUnit · c) : IsUnit ((N.u · c) ^ a.ℓ - (N.x · c) ^ b.ℓ)).map ι
    · obtain ⟨f, mf, rfl⟩ := (map_ring ι).ge m
      exact N.mem_multipliers c (f := f) 1 fun i _ _ h k => by simpa only [zero_add] using mul_mem_ring mf (Grid.mem_ring i h k)
    · rw [mul_comm, mul_assoc, ← pow_succ]
      exact below_mem_ring i (pow_mem_below (by omega)) (below_mono (by nlinarith [N.col.le]) <| mem_below_of_pow (c := (b.pt c : LocalRingAtPrime p)) (d := b.d)
        (funext fun r => by simpa using N.x_pow r c) (pow_mem (Algebra.self_mem_adjoin_singleton (LocalRingAtPrime p) (N.x · c)) _))
    · simpa using pow_eq_zero_of_le (n := a.ℓ * (2 * e)) (by linarith [N.row.le]) (hυ r)
    · simpa using pow_eq_zero_of_le (n := b.ℓ * (2 * e)) (by linarith [N.col.le]) (sub_pow_add_eq_zero (hξ r) (hx r))
  let q r := Ideal.Quotient.mkₐ (LocalRingAtPrime p) (.span {algebraMap (N.T r c) (A r) ((N.u r c - a.pt r) ^ (a.d - k))})
  have dvd r f : q r f = 0 ↔ _ ∣ f := Ideal.Quotient.eq_zero_iff_dvd ..
  choose φ φu φx using fun r => N.exists_algHom c r (υ := q r (u r) + q r (κ υ r)) (ξ := q r (κ ξ r)) (by
    rw [add_sub_right_comm]
    refine pow_eq_zero_of_le (m := a.d - k + k) (by omega) (add_pow_add_eq_zero ?_ (by rw [← map_pow, hυ, map_zero]))
    have := (dvd r ((u r - a.pt r) ^ (a.d - k))).2 (by rw [map_pow, map_sub, map_natCast]; rfl)
    rwa [map_pow (q r), map_sub (q r), map_natCast (q r)] at this) (by rw [← map_natCast (q r), ← map_sub, ← map_pow, hξ, map_zero])
  have φt r : φ r (N.t r c) = q r (t r) := by
    have : φ r (N.u r c ^ a.ℓ - N.x r c ^ b.ℓ) = q r (((u + κ υ) ^ a.ℓ - κ ξ ^ b.ℓ) r) := by simp [φu, φx]
    rw [← ((Pi.isUnit_iff.1 unit r).map (q r)).mul_left_inj, ← map_mul (q r), ← Pi.mul_apply, ← ht, ← this, ← map_mul, N.t_mul]; simp
  let Φ := AlgHom.pi fun r => (φ r).comp (Pi.evalAlgHom _ (N.T · c) r); let Q := AlgHom.pi fun r => (q r).comp (Pi.evalAlgHom _ A r)
  have same : (ring (LocalRingAtPrime p) a.ℓ b.ℓ e (N.t · c) (N.u · c) (N.x · c)).map Φ.toLinearMap = R.map Q.toLinearMap := by
    rw [map_ring, map_ring]; congr 1; exacts [funext φt, funext φu, funext φx]
  obtain ⟨G, hG⟩ := exists_factor (a := Φ.toLinearMap ∘ₗ .pi (N.eval · c)) (b := Q.toLinearMap ∘ₗ R.subtype) <| by
    rintro _ ⟨v, rfl⟩
    obtain ⟨g, m, h⟩ := same.le ⟨_, (N.mem_ring_at (·) fun _ => c).2 ⟨v, fun _ => rfl⟩, rfl⟩
    exact ⟨⟨g, m⟩, h⟩
  have hG r v : q r ((G v).1 r) = φ r (N.eval r c v) := congrFun (hG v) r
  obtain ⟨π, hπ⟩ := exists_factor (b := N.tensorColumnEval U c) (a := .mul' _ _ ∘ₗ
      map (ι.toLinearMap ∘ₗ .pi (N.eval · c)) (.mulLeft _ ((p : ℕ) ^ (4 * e) * ι (N.t · c) ^ e) ∘ₗ R.subtype ∘ₗ G)) <| by
    rintro _ ⟨z, rfl⟩
    induction z with
    | tmul v v' => exact (mem (G v').2 _ ⟨v ⊗ₜ 1, rfl⟩).imp fun _ h => h.trans (mul_comm ..)
    | add _ _ h k => rw [map_add]; exact add_mem h k
  refine ⟨π, fun r => ⟨.proj r ∘ₗ R.subtype ∘ₗ G, fun v v' => (congrFun (hπ _) r).trans ?_, fun v m => (dvd ..).1 ((hG r v).trans ?_), fun i j => ?_⟩⟩
  · rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow, map_natCast, mul_right_comm]; exact mul_comm ..
  · rw [(N.ker_eval r c).ge m, map_zero]
  · refine (N.surjective r c (N.u r c ^ i * N.x r c ^ j)).imp fun v h => (dvd r ((u r + κ υ r) ^ i * κ ξ r ^ j - (G v).1 r)).1 ?_
    simp [hG, h, φu, φx]

end RankTwoForms.Points.Grid.Net
