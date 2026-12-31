import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ComplexAutomorphisms
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Basic

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix
open AppellHumbert₂ (E Period lat)
open SiegelFamily (Frame Frames Pts)

namespace AutActionOnTori
variable {g n d : ℕ}

def lattice (Ω : Period g) : AddSubgroup (E g) where
  carrier := Set.range (lat Ω)
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by rw [lat, lat, lat, ← map_add]; congr 1; funext i; simp⟩
  zero_mem' := ⟨0, by rw [lat, ← map_zero Ω]; congr 1; funext i; simp⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, by rw [lat, lat, ← map_neg]; congr 1; funext i; simp⟩

def cl (Ω : Period g) : E g →+ E g ⧸ lattice Ω := QuotientAddGroup.mk' _

theorem cl_eq {Ω : Period g} {v w : E g} : cl Ω v = cl Ω w ↔ ∃ a, v = w + lat Ω a := by
  rw [cl, eq_comm, QuotientAddGroup.mk'_eq_mk']
  exact ⟨fun ⟨_, ⟨a, h⟩, k⟩ => ⟨a, by rw [h, k]⟩, fun ⟨a, h⟩ => ⟨_, ⟨a, rfl⟩, h.symm⟩⟩

theorem cl_lat (Ω : Period g) (a) : cl Ω (lat Ω a) = 0 := by
  rw [← map_zero (cl Ω)]
  exact cl_eq.2 ⟨a, (zero_add _).symm⟩

theorem same_cl (F : Frame g n d) {v w : E g} : Same (F.θ v) (F.θ w) ↔ cl F.Ω v = cl F.Ω w := by
  rw [cl_eq]
  constructor
  · obtain ⟨x, rfl⟩ := F.Ω.surjective v
    obtain ⟨y, rfl⟩ := F.Ω.surjective w
    intro h
    choose a ha using F.inj x y h
    refine ⟨a, ?_⟩
    rw [lat, ← map_add]
    congr 1
    funext i
    simp [← ha i]
  · rintro ⟨a, rfl⟩
    exact ⟨F.ne _, _, funext fun i => (F.theta i).shift a w⟩

theorem same_mulVec {ι : Type} [Fintype ι] {P Q R : ι → ℂ} {γ : Matrix ι ι ℂ} (h : Same P (γ *ᵥ Q)) (k : Same Q R) :
    Same P (γ *ᵥ R) := by
  obtain ⟨h0, c, rfl⟩ := h
  obtain ⟨-, c', rfl⟩ := k
  exact ⟨h0, c * c', by rw [mulVec_smul, mul_smul]⟩

theorem comp_mulVec {ι : Type} [Fintype ι] (τ : ℂ ≃+* ℂ) (γ : Matrix ι ι ℂ) (Q : ι → ℂ) :
    τ ∘ (γ *ᵥ Q) = γ.map τ *ᵥ (τ ∘ Q) := funext fun i => RingHom.map_mulVec τ.toRingHom γ Q i

theorem same_map {ι : Type} {P Q : ι → ℂ} (h : Same P Q) (τ : ℂ ≃+* ℂ) : Same (τ ∘ P) (τ ∘ Q) := h.map τ.toRingHom

theorem same_div {ι : Type} {P Q : ι → ℂ} (h : Same P Q) (i j) : P j / P i = Q j / Q i := by
  obtain ⟨c, hc, rfl⟩ := h.exists_ne
  exact mul_div_mul_left _ _ hc

theorem finite_torsion (Ω : Period g) {M : ℕ} (hM : 0 < M) : {q : E g ⧸ lattice Ω | M • q = 0}.Finite := by
  refine ((Set.Finite.pi' fun _ : HomologyBasisIndex g => Set.finite_Icc (0 : ℤ) M).image fun s => cl Ω (Ω fun i => s i / M)).subset fun q hq => ?_
  obtain ⟨v, rfl⟩ : ∃ v, cl Ω v = q := QuotientAddGroup.mk'_surjective _ q
  obtain ⟨v, rfl⟩ := Ω.surjective v
  have hq : cl Ω (M • Ω v) = cl Ω 0 := by rw [map_nsmul, map_zero]; exact hq
  obtain ⟨a, ha⟩ := cl_eq.1 hq
  rw [zero_add, lat, ← map_nsmul, Ω.injective.eq_iff] at ha
  have hz : (0 : ℤ) < M := by exact_mod_cast hM
  have hr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨fun i => a i % M, fun i => ⟨Int.emod_nonneg _ hz.ne', (Int.emod_lt_of_pos _ hz).le⟩,
    (cl_eq.2 ⟨fun i => a i / M, ?_⟩).symm⟩
  rw [lat, ← map_add]
  congr 1
  funext i
  have h1 : (M : ℝ) * v i = a i := by simpa using congrFun ha i
  have h2 : ((a i % M : ℤ) : ℝ) + M * ((a i / M : ℤ) : ℝ) = a i := by exact_mod_cast Int.emod_add_mul_ediv (a i) M
  rw [Pi.add_apply]
  field_simp
  linarith

theorem exists_order (Ω : Period g) (a : HomologyBasisIndex g → ℚ) : ∃ (N : ℕ) (s : HomologyBasisIndex g → ℤ), 0 < N ∧ N • rat Ω a = lat Ω s := by
  have h (i) : ∃ k : ℤ, ((∏ i, (a i).den : ℕ) : ℚ) * a i = k := by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)
    exact ⟨m * (a i).num, by rw [hm]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩
  choose s hs using h
  refine ⟨∏ i, (a i).den, s, Finset.prod_pos fun i _ => (a i).den_pos, ?_⟩
  rw [rat, lat, ← map_nsmul]
  congr 1
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul]
  exact_mod_cast hs i

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Family ℓ g} {Φ : Frames X d}

theorem conj (h : Conj Φ) (τ : ℂ ≃+* ℂ) {z z' : Pts X} (hz : z'.1 = τ ∘ z.1) (v w : E g) : ∃ a b,
    Same (τ ∘ (Φ.fr z).θ v) ((Φ.fr z').θ a) ∧ Same (τ ∘ (Φ.fr z).θ w) ((Φ.fr z').θ b) ∧
      Same (τ ∘ (Φ.fr z).θ (v + w)) ((Φ.fr z').θ (a + b)) := by
  obtain ⟨z'', a, b, e, k⟩ := h τ (z.1, ![(Φ.fr z).θ v, (Φ.fr z).θ w, (Φ.fr z).θ (v + w)])
    ⟨z, v, w, rfl, .refl ((Φ.fr z).ne _), .refl ((Φ.fr z).ne _), .refl ((Φ.fr z).ne _)⟩
  obtain rfl : z' = z'' := Subtype.ext (hz.trans e)
  exact ⟨a, b, k⟩

theorem action (h : Conj Φ) (τ : ℂ ≃+* ℂ) (z z' : Pts X) (hz : z'.1 = τ ∘ z.1) : ∃ t : E g → E g,
    (∀ w, Same (τ ∘ (Φ.fr z).θ w) ((Φ.fr z').θ (t w))) ∧ (∀ v w, ∃ a, t (v + w) = t v + t w + lat (Φ.fr z').Ω a) ∧
    (∀ w', ∃ w a, t w = w' + lat (Φ.fr z').Ω a) ∧ ∀ y, Sym (Φ.fr z) y → Sym (Φ.fr z') (t y) := by
  choose t _ ht _ using fun w => conj h τ hz w 0
  have add (v w) : cl (Φ.fr z').Ω (t (v + w)) = cl _ (t v) + cl _ (t w) := by
    obtain ⟨a, b, h₁, h₂, h₃⟩ := conj h τ hz v w
    rw [(same_cl _).1 ((ht _).symm.trans h₁), (same_cl _).1 ((ht _).symm.trans h₂), (same_cl _).1 ((ht _).symm.trans h₃), map_add]
  have onto (w') : ∃ w, cl (Φ.fr z').Ω (t w) = cl _ w' := by
    obtain ⟨w, -, k, -⟩ := conj h τ.symm (z := z') (z' := z) (by rw [hz]; funext i; simp) w' 0
    have k := same_map k τ
    rw [show τ ∘ τ.symm ∘ (Φ.fr z').θ w' = (Φ.fr z').θ w' from funext fun i => τ.apply_symm_apply _] at k
    exact ⟨w, (same_cl _).1 (k.trans (ht w)).symm⟩
  refine ⟨t, ht, fun v w => cl_eq.1 (by rw [add, map_add]), fun w' => (onto w').imp fun w => cl_eq.1,
    fun y ⟨γ, hγ⟩ => ⟨γ.map τ, fun w' => ?_⟩⟩
  obtain ⟨w, hw⟩ := onto w'
  have k := same_map (hγ w) τ
  rw [comp_mulVec] at k
  refine ((same_cl _).2 ?_).trans (same_mulVec ((ht _).symm.trans k) ((ht _).trans ((same_cl _).2 ?_)))
  · rw [map_sub, ← hw, sub_eq_iff_eq_add, ← add, sub_add_cancel]
  · rw [add, hw, map_add]

end AutActionOnTori
open AutActionOnTori

theorem lAct (hS : SymmetricTranslateExistence) : ActionOfConjugation := by
  intro ℓ _ g d X Φ h
  refine ⟨action h, fun x e z y a hz hy => ?_⟩
  have hd : 0 < d := two_pos.trans_le Φ.two
  obtain ⟨N, s, hN, hs⟩ := exists_order (Φ.fr z).Ω a
  generalize rat (Φ.fr z).Ω a = r at hs
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((Φ.fr z).ne (y + r))
  have alg (j) : ∃ b, e b = (Φ.fr z).θ (y + r) j / (Φ.fr z).θ (y + r) i := by
    refine complexAutomorphismExtension_holds.2.2 e _ (((finite_torsion (Φ.fr z).Ω (M := N * (2 * d)) (by positivity)).image fun q =>
      (Φ.fr z).θ (y + r + q.out) j / (Φ.fr z).θ (y + r + q.out) i).subset ?_)
    rintro _ ⟨τ, hτ, rfl⟩
    obtain ⟨t, ht, add, -, sym⟩ := action h τ z z (by rw [hz]; exact funext fun i => (hτ _).symm)
    let T : E g →+ _ := .mk' (fun w => cl (Φ.fr z).Ω (t w)) fun v w => by rw [← map_add]; exact cl_eq.2 (add v w)
    have h₁ : N • T r = 0 := by
      rw [← map_nsmul, hs, ← map_zero T]
      exact (same_cl _).1 ((ht _).symm.trans ((same_map ((same_cl _).2 (by rw [cl_lat, map_zero])) τ).trans (ht _)))
    have h₂ : N • cl (Φ.fr z).Ω r = 0 := by rw [← map_nsmul, hs, cl_lat]
    have h₃ : (2 * d) • (T y - cl _ y) = 0 := by
      rcases hy with rfl | hy
      · rw [map_zero, map_zero, sub_zero, smul_zero]
      · obtain ⟨b, hb⟩ := ((hS _ _ _ _ hd Φ.card).2 _ (sym y hy)).1 y hy
        rw [← cl_lat (Φ.fr z).Ω b, ← hb, map_nsmul, map_sub]
        rfl
    refine ⟨T (y + r) - cl _ (y + r), ?_, ?_⟩
    · change _ • _ = _
      rw [map_add, map_add, add_sub_add_comm, smul_add, mul_smul, h₃, mul_comm, mul_smul, smul_sub, h₁, h₂]
      simp
    · rw [map_div₀]
      refine (same_div ((ht _).trans ((same_cl _).2 ?_)) i j).symm
      rw [map_add _ (y + r), show ∀ q, cl (Φ.fr z).Ω (Quotient.out q) = q from Quotient.out_eq, add_sub_cancel]
      rfl
  choose P hP using alg
  refine ⟨P, Same.symm ⟨(Φ.fr z).ne _, (Φ.fr z).θ (y + r) i, funext fun j => ?_⟩⟩
  rw [Pi.smul_apply, Function.comp_apply, hP, smul_eq_mul, mul_div_cancel₀ _ hi]

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
