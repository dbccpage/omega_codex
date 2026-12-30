import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.Hull
import Gln.GaussianModel.RankTwo.BaseChange.GroundField
import Gln.GaussianModel.RankTwo.BaseChange.Values.Main

noncomputable section
namespace RankTwoForms.Algebraicity₂.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {L M : Ground} {ι κ β : Type} [Finite ι] [Finite κ] [Finite β] {c ε Λ : ℝ}

structure Spot (M : Ground) (κ : Type) where
  A : Ground
  f : M.Hom A
  b : A.k.Sub κ

abbrev Spot.restrict (p : Spot M κ) (d : L.Hom M) : Spot L κ := ⟨p.A, p.f.comp d, p.b⟩

def Spot.formula (p : Spot M κ) (R : (Fun M.k).Sub κ) (g : Mat κ ι) : (Fun p.A.k).Sub ι := (Fun.const _ p.b ⊓ Fun.map p.f.emb R).map g

def Spot.test (p : Spot M κ) (Z : M.k.Sub (β × κ)) : ℝ := rk (p.b.right β ⊓ p.f.emb Z)

theorem Spot.test_prod {γ : Type} [Finite γ] (p : Spot M κ) (Z : M.k.Sub (β × κ)) (Z' : M.k.Sub (γ × κ)) :
    p.test ((Z.prod Z').reindex (Equiv.sumProdDistrib ..).symm) = p.test Z + p.test Z' := by
  rw [test, test, test, ← rk_prod, ← rk_reindex (Equiv.sumProdDistrib ..).symm (Lin.Sub.prod ..)]
  congr 1; ext; simp; tauto

theorem Spot.test_reindex {γ : Type} [Finite γ] (p : Spot M κ) (e : β ≃ γ) (Z : M.k.Sub (β × κ)) : p.test (Z.reindex (e.prodCongr (.refl κ))) = p.test Z := by
  rw [test, test, ← rk_reindex (e.prodCongr (.refl κ)) (_ ⊓ p.f.emb Z)]
  congr 1; ext; simp [e.surjective.forall]

def differences (d : L.Hom M) : AddSubmonoid (Spot M κ → ℝ) where
  carrier := {φ | ∃ (β : Type) (_ : Finite β) (Z : L.k.Sub (β × κ)) (Z' : M.k.Sub (β × κ)) (c : ℝ), ∀ p, φ p = c + (p.test (d.emb Z) - p.test Z')}
  zero_mem' := ⟨Unit, inferInstance, ⊥, ⊥, 0, by simp⟩
  add_mem' := fun ⟨_, _, X, X', a, h⟩ ⟨_, _, Z, Z', b, k⟩ => ⟨_, inferInstance, (X.prod Z).reindex (Equiv.sumProdDistrib ..).symm,
    (X'.prod Z').reindex (Equiv.sumProdDistrib ..).symm, a + b, fun p => by simp only [Lax.map_reindex, Lax.map_prod, p.test_prod, Pi.add_apply, h, k]; ring⟩

def Testable (d : L.Hom M) (φ : Spot M κ → ℝ) : Prop := ∀ ε > 0, ∃ ψ ∈ differences d, ∃ C ≥ 0, ∀ p, |φ p - C * ψ p| ≤ ε

namespace Testable
variable {d : L.Hom M} {φ ψ : Spot M κ → ℝ}

theorem const (c : ℝ) : Testable d fun _ : Spot M κ => c :=
  fun _ e => ⟨fun _ => c, ⟨Unit, inferInstance, ⊥, ⊥, c, by simp⟩, 1, zero_le_one, by simp [e.le]⟩

theorem mul (h : Testable d φ) (c0 : 0 ≤ c) : Testable d fun p => c * φ p := fun ε e => by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e c
  obtain ⟨ψ, m, C, p, h⟩ := h δ d
  exact ⟨ψ, m, c * C, by positivity, fun p => by grw [mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg c0, h p, l]⟩

theorem eventually (h : Testable d φ) (e : 0 < ε) : ∀ᶠ C in 𝓝[>] 0, ∃ ψ ∈ differences d, ∀ p, |φ p - C * ψ p| ≤ ε := by
  obtain ⟨ψ, m, C, c, h⟩ := h _ (half_pos e)
  obtain ⟨B, b⟩ : ∃ B, ∀ p, |ψ p| ≤ B := by
    obtain ⟨β, _, Z, Z', c, h⟩ := m
    exact ⟨|c| + Nat.card (β × κ), fun p => h p ▸ (abs_add_le ..).trans (add_le_add le_rfl (abs_sub_le_of_nonneg_of_le (rk_nonneg _) (rk_le_card _) (rk_nonneg _) (rk_le_card _)))⟩
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt (half_pos e) B
  filter_upwards [Ioc_mem_nhdsGT d] with t ⟨t0, t1⟩
  refine ⟨_, nsmul_mem m ⌊C / t⌋₊, fun p => ?_⟩
  have a := (le_div_iff₀ t0).1 (Nat.floor_le (div_nonneg c t0.le))
  have a' := (div_lt_iff₀ t0).1 (Nat.lt_floor_add_one (C / t))
  grw [abs_sub_le _ (C * ψ p), h p, Pi.smul_apply, nsmul_eq_mul, ← mul_assoc, ← sub_mul, abs_mul, show |C - t * ⌊C / t⌋₊| ≤ δ from abs_le.2 ⟨by linarith, by linarith⟩, b p]
  linarith

theorem add (h : Testable d φ) (k : Testable d ψ) : Testable d fun p => φ p + ψ p := fun ε e => by
  obtain ⟨C, c, ⟨u, m, h⟩, v, n, k⟩ := (eventually_mem_nhdsWithin.and ((h.eventually (half_pos e)).and (k.eventually (half_pos e)))).exists
  exact ⟨_, add_mem m n, C, le_of_lt c, fun p => by grw [Pi.add_apply, mul_add, add_sub_add_comm, abs_add_le, h p, k p, add_halves]⟩

theorem restrict {φ : Spot L κ → ℝ} (h : Testable L.id φ) (d : L.Hom M) (c : ℝ) : Testable d fun p => c * φ (p.restrict d) := by
  obtain l | l := le_total 0 c
  · refine .mul (fun ε e => ?_) l
    obtain ⟨ψ, ⟨β, _, Z, Z', a, m⟩, C, p, h⟩ := h ε e
    exact ⟨fun p => ψ (p.restrict d), ⟨β, ‹_›, Z, d.emb Z', a, fun _ => m _⟩, C, p, fun _ => h _⟩
  · simp only [← neg_mul_neg c]
    refine .mul (fun ε e => ?_) (neg_nonneg.2 l)
    obtain ⟨ψ, ⟨β, _, Z, Z', a, m⟩, C, p, h⟩ := h ε e
    exact ⟨fun p => -ψ (p.restrict d), ⟨β, ‹_›, Z', d.emb Z, -a, fun _ => by simp only [m, neg_add, neg_sub]; rfl⟩, C, p,
      fun _ => by rw [mul_neg, neg_sub_neg, abs_sub_comm]; exact h _⟩

theorem exists_fin (h : Testable d φ) (e : 0 < ε) : ∃ (m : ℕ) (Z : L.k.Sub (Fin m × κ)) (Z' : M.k.Sub (Fin m × κ)) (c C : ℝ), 0 ≤ C ∧
    ∀ p, |φ p - (c + C * (p.test (d.emb Z) - p.test Z'))| ≤ ε := by
  obtain ⟨ψ, ⟨β, _, Z, Z', a, m⟩, C, p, h⟩ := h ε e
  exact ⟨_, Z.reindex ((Finite.equivFin β).prodCongr (.refl κ)), Z'.reindex ((Finite.equivFin β).prodCongr (.refl κ)), C * a, C, p,
    fun p => by simpa only [Lax.map_reindex, p.test_reindex, m, mul_add] using h p⟩

end Testable

theorem testable_monotoneHull (d : L.Hom M) (N : M.k.Sub ι) {A : (Fun M.k).Sub ι} {R : (Fun L.k).Sub κ} (a : M.S.V.field A) (r : L.S.V.field R) (g) (o : 1 ≤ Λ) :
    Testable d fun p => monotoneHull Λ (p.f.emb N) (Fun.map p.f.emb A ⊔ (p.restrict d).formula R g) := fun ε e => by
  obtain ⟨δ, d0, small⟩ := exists_pos_mul_lt e (1 + 2 * Λ)
  obtain ⟨A, _, rfl⟩ := exists_ultralimit_eq A
  obtain ⟨R, _, rfl⟩ := exists_ultralimit_eq R
  obtain ⟨m, m0, s⟩ := ((eventually_gt_atTop 0).and (L.S.eventually_samples (f := d.emb) (y := fun n => (A n).prod (d.emb (R n)))
    (by simpa using Class.prod _ (d.change.field_eq ▸ a) (Surf.fieldOver_map (f := d.emb) r)) d0)).exists
  obtain ⟨z, s⟩ := s.exists
  have : Nonempty (Fin m) := ⟨⟨0, m0⟩⟩
  obtain ⟨β, _, j, Z, c, c0, -, -, -, h⟩ := exists_test (Fin m) N o d0
  let B := Z ⊔ .pi fun i => A (z (j i))
  let Q := Lin.Sub.pi fun i => R (z (j i))
  refine ⟨fun p => rk (p.f.emb Z ⊔ .pi fun i => p.f.emb (A (z (j i))) ⊔ (p.b ⊓ p.f.emb (d.emb (R (z (j i))))).map g),
    ⟨β, inferInstance, Q, d.emb Q ⊓ B.comap (.pi fun _ => g), rk B, fun p => ?_⟩, c, c0, fun p => ?_⟩
  · simp only [pi_sup, ← sup_assoc, pi_map, rk_sup_map, pi_inf, Spot.test, ← p.f.emb.rk_eq B]
    simp only [B, Q, Hom.map_inf, Hom.map_sup, Hom.map_comap, Lax.map_pi, inf_assoc, add_sub_assoc, Lin.Sub.right]
  have q {K : Lin} (b R : K.Sub κ) (A : K.Sub ι) : (b.comap .snd ⊓ A.prod R).map (.fst + g.comp .snd) = A ⊔ (b ⊓ R).map g := by
    ext; simp only [Lin.Sub.mem_map, Lin.Sub.mem_inf, Lin.Sub.mem_comap, Lin.Sub.mem_prod, Lin.Sub.mem_sup, Mat.add_app, Mat.comp_app, Mat.pull_app, exists_exists_and_eq_and]
    exact ⟨fun ⟨_, ⟨b, a, r⟩, e⟩ => ⟨_, a, _, ⟨b, r⟩, e⟩, fun ⟨x, a, y, ⟨b, r⟩, e⟩ => ⟨Sum.elim x y, ⟨b, a, r⟩, e⟩⟩
  have := h p.f.emb (Fun.Samples.spans s p.f.emb (p.b.comap .snd) (.fst + g.comp .snd))
  rw [abs_sub_comm]
  refine le_trans ?_ (show δ + Λ * (2 * δ) ≤ ε by linarith)
  simpa [q, Spot.formula] using this

theorem testable_rk (d : L.Hom M) {R : (Fun L.k).Sub κ} (r : L.S.V.field R) (g : Mat κ ι) (c : ℝ) : Testable d fun p => c * rk ((p.restrict d).formula R g) := by
  convert (testable_monotoneHull L.id ⊥ (Class.bot _) r g le_rfl).restrict d c using 3
  rw [monotoneHull, unnormalisedHull_eq_zero (SitedFieldEmbedding.range_self ..) zero_le_one (by simp)]
  simp; rfl

end RankTwoForms.Algebraicity₂.Gauss
