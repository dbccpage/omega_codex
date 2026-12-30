import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.RootTower
import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.KummerRamification

noncomputable section

open DeRhamLocal Polynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

namespace Disc

theorem exists_glue {k R A C : Type} [CommRing k] [CommRing R] [CommRing A] [CommRing C] [Algebra k R] [Algebra k A]
    [Algebra k C] (ι : ℕ → R →ₐ[k] A) (x : ℕ → R →ₐ[k] C) (inj : ∀ n, Function.Injective (ι n))
    (step : ∀ n r, ∃ r', ι (n + 1) r' = ι n r ∧ x (n + 1) r' = x n r) :
    ∃ (S : Subalgebra k A) (y : S →ₐ[k] C), ∀ n r, ∃ h : ι n r ∈ S, y ⟨ι n r, h⟩ = x n r := by
  let K : ℕ → Subalgebra k (A × C) := fun n => ((ι n).prod (x n)).range
  have mono : Monotone K := monotone_nat_of_le_succ fun n => by
    rintro _ ⟨r, rfl⟩
    obtain ⟨r', h, h'⟩ := step n r
    exact ⟨r', Prod.ext h h'⟩
  let F : ↥(iSup K) →ₐ[k] A := (AlgHom.fst k A C).comp (iSup K).val
  have hF : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, ha⟩ h
    have ha' := ha
    rw [← SetLike.mem_coe, Subalgebra.coe_iSup_of_directed mono.directed_le, Set.mem_iUnion] at ha'
    obtain ⟨n, r, rfl⟩ := ha'
    obtain rfl : r = 0 := (injective_iff_map_eq_zero _).1 (inj n) r h
    exact Subtype.ext (map_zero _)
  refine ⟨F.range, ((AlgHom.snd k A C).comp (iSup K).val).comp (AlgEquiv.ofInjective F hF).symm.toAlgHom, fun n r => ?_⟩
  have mem : (ι n r, x n r) ∈ iSup K := le_iSup K n ⟨r, rfl⟩
  refine ⟨⟨⟨_, mem⟩, rfl⟩, ?_⟩
  have e : (AlgEquiv.ofInjective F hF).symm ⟨ι n r, ⟨⟨_, mem⟩, rfl⟩⟩ = ⟨_, mem⟩ :=
    (AlgEquiv.symm_apply_eq _).2 (Subtype.ext rfl)
  exact congrArg (fun z : ↥(iSup K) => z.1.2) e

theorem eq_of_pow_eq {A C : Type} [CommRing A] [IsDomain A] [Field C] [CharZero C] (x : A →+* C) {a b : A} {N : ℕ}
    (hN : N ≠ 0) (pow : a ^ N = b ^ N) (same : x a = x b) (ne : x b ≠ 0) : a = b := by
  have h := geom_sum₂_mul a b N
  rw [pow, sub_self, mul_eq_zero] at h
  refine sub_eq_zero.1 (h.resolve_left fun h => ?_)
  have h' := congrArg x h
  simp only [map_sum, map_mul, map_pow, same, geom_sum₂_self, map_zero] at h'
  exact mul_ne_zero (Nat.cast_ne_zero.2 hN) (pow_ne_zero _ ne) h'

theorem continuous_of_le {B : Type} [NormedCommRing B] (F : Tate p →+* B) (le : ∀ f, ‖F f‖ ≤ ‖f‖) : Continuous F :=
  AddMonoidHomClass.continuous_of_bound F 1 fun f => by simpa using le f

theorem smul_const (h : Deck p) (c : ℂ_[p]) :
    h • algebraMap ℂ_[p] (TateIntegralClosure₂ p) c = algebraMap ℂ_[p] (TateIntegralClosure₂ p) (galoisPadicComplex h.1.2 c) := by
  rw [IsScalarTower.algebraMap_apply ℂ_[p] (Tate p) (TateIntegralClosure₂ p), Deck.smul_algebraMap, Tate.act_const,
    ← IsScalarTower.algebraMap_apply]

theorem exists_split [DecidableEq ℂ_[p]] {c : ℂ_[p]} (hc : c ≠ 0) (Z : Multiset ℂ_[p]) {u : Tate p} (hu : ‖u - 1‖ < 1) {z : ℂ_[p]} (hz : ‖z‖ ≤ 1) :
    ∃ u' : Tate p, ¬ Tate.T p - algebraMap ℂ_[p] _ z ∣ u' ∧
      algebraMap ℂ_[p] _ c * (Z.map fun z => Tate.T p - algebraMap ℂ_[p] _ z).prod * u =
        (Tate.T p - algebraMap ℂ_[p] _ z) ^ Z.count z * u' := by
  obtain ⟨x, rfl⟩ := Tate.exists_point hz
  simp only [← Tate.point_eq_zero]
  induction Z using Multiset.induction_on with
  | empty =>
    refine ⟨algebraMap ℂ_[p] _ c * u, ?_, by simp⟩
    have h := (Tate.norm_point x _).trans_lt hu
    rw [map_mul, x.commutes]
    refine mul_ne_zero hc fun h0 => ?_
    simp [h0] at h
  | cons a Z ih =>
    obtain ⟨u', ne, e⟩ := ih
    rw [Multiset.map_cons, Multiset.prod_cons]
    by_cases h : x (Tate.T p) = a
    · subst h
      refine ⟨u', ne, ?_⟩
      rw [Multiset.count_cons_self, pow_succ]
      linear_combination (Tate.T p - algebraMap ℂ_[p] _ (x (Tate.T p))) * e
    · refine ⟨(Tate.T p - algebraMap ℂ_[p] _ a) * u', ?_, ?_⟩
      · rw [map_mul, map_sub, x.commutes]
        exact mul_ne_zero (sub_ne_zero.2 h) ne
      · rw [Multiset.count_cons_of_ne h]
        linear_combination (Tate.T p - algebraMap ℂ_[p] _ a) * e

theorem exists_div {w r a : TateIntegralClosure₂ p} (ne : r ≠ 0) (e : w ^ p = r ^ p * a) : ∃ v, w = r * v ∧ v ^ p = a := by
  have ne' : algebraMap _ (TateFractionAlgebraicClosure p) r ≠ 0 := fun h => ne (Tower.algebraMap_Clo_Om_injective (by rw [h, map_zero]))
  have pow : (algebraMap _ (TateFractionAlgebraicClosure p) w / algebraMap _ (TateFractionAlgebraicClosure p) r) ^ p = algebraMap _ (TateFractionAlgebraicClosure p) a := by
    rw [div_pow, ← map_pow, e, map_mul, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ ne')]
  have int : IsIntegral (Tate p) (algebraMap _ (TateFractionAlgebraicClosure p) w / algebraMap _ (TateFractionAlgebraicClosure p) r) :=
    IsIntegral.of_pow (Fact.out : p.Prime).pos (by rw [pow]; exact a.2)
  obtain ⟨v, hv⟩ := (IsIntegralClosure.isIntegral_iff (A := TateIntegralClosure₂ p)).1 int
  refine ⟨v, Tower.algebraMap_Clo_Om_injective ?_, Tower.algebraMap_Clo_Om_injective ?_⟩
  · rw [map_mul, hv, mul_div_cancel₀ _ ne']
  · rw [map_pow, hv, pow]

variable (S : Shift p)

def emb (n : ℕ) : Tate p →ₐ[ℂ_[p]] TateIntegralClosure₂ p :=
  (S.Ψ ^ n).symm.toAlgHom.comp (IsScalarTower.toAlgHom ℂ_[p] (Tate p) (TateIntegralClosure₂ p))

theorem emb_apply (n : ℕ) (r : Tate p) : emb S n r = (S.Ψ ^ n).symm (algebraMap _ _ r) := rfl

theorem pow_emb (n : ℕ) (r : Tate p) : (S.Ψ ^ n) (emb S n r) = algebraMap _ _ r := (S.Ψ ^ n).apply_symm_apply _

theorem emb_zero (r : Tate p) : emb S 0 r = algebraMap _ _ r := pow_emb S 0 r

theorem norm_pow_apply (n : ℕ) (f : TateIntegralClosure₂ p) : ‖(S.Ψ ^ n) f‖ = ‖f‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, S.norm_eq, ih]

theorem norm_emb (n : ℕ) (r : Tate p) : ‖emb S n r‖ = ‖r‖ := by
  rw [← norm_pow_apply S n, pow_emb, TateIntegralClosure₂.norm_algebraMap]

theorem injective_emb (n : ℕ) : Function.Injective (emb S n) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [← norm_eq_zero, ← norm_emb S n, ha, norm_zero]

theorem emb_T_pow (n : ℕ) : emb S (n + 1) (Tate.T p) ^ p = emb S n (Tate.T p) := by
  apply (S.Ψ ^ (n + 1)).injective
  rw [map_pow, pow_emb, pow_succ', AlgEquiv.mul_apply, pow_emb, S.map_T]

theorem emb_T_pow_pow (n : ℕ) : emb S n (Tate.T p) ^ p ^ n = algebraMap _ _ (Tate.T p) := by
  induction n with
  | zero => rw [pow_zero, pow_one, emb_zero]
  | succ n ih => rw [pow_succ', pow_mul, emb_T_pow, ih]

theorem smul_emb {h : Deck p} (one : h.1.2 = 1) {n : ℕ} (fix : h • emb S n (Tate.T p) = emb S n (Tate.T p)) (r : Tate p) :
    h • emb S n r = emb S n r := by
  refine Tate.ext (F := (MulSemiringAction.toRingHom (Deck p) (TateIntegralClosure₂ p) h).comp (emb S n : Tate p →+* TateIntegralClosure₂ p))
    (F' := (emb S n : Tate p →+* TateIntegralClosure₂ p)) (continuous_of_le _ fun f => ?_) (continuous_of_le _ fun f => (norm_emb S n f).le)
    (fun c => ?_) fix r
  · change ‖h • emb S n f‖ ≤ _
    rw [Deck.norm_smul, norm_emb]
  · change h • emb S n _ = emb S n _
    rw [AlgHom.commutes, smul_const, one, padicComplexGalois_one]

theorem exists_emb {f : TateIntegralClosure₂ p}
    (fix : ∀ h : Deck p, h.1.2 = 1 → (∀ n, h • emb S n (Tate.T p) = emb S n (Tate.T p)) → h • f = f) :
    ∃ n r, f = emb S n r := by
  obtain ⟨n, r, e⟩ := S.fixed f fix
  exact ⟨n, r, (S.Ψ ^ n).injective (by rw [e, pow_emb])⟩

theorem exists_conj_pow (n : ℕ) (h : Deck p) (one : h.1.2 = 1) :
    ∃ h' : Deck p, h'.1.2 = 1 ∧ ∀ f : TateIntegralClosure₂ p, (S.Ψ ^ n) (h' • f) = h • (S.Ψ ^ n) f := by
  induction n with
  | zero => exact ⟨h, one, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨h₁, one₁, e₁⟩ := ih
    obtain ⟨h₂, one₂, e₂⟩ := S.conj h₁ one₁
    exact ⟨h₂, one₂, fun f => by rw [pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e₂, e₁]⟩

theorem exists_point (y : ℕ → ℂ_[p]) (le : ‖y 0‖ ≤ 1) (pow : ∀ n, y (n + 1) ^ p = y n) :
    ∃ x : TateIntegralClosure₂ p →ₐ[ℂ_[p]] ℂ_[p], ∀ n, x (emb S n (Tate.T p)) = y n := by
  have all : ∀ n, ‖y n‖ ≤ 1 := by
    intro n
    induction n with
    | zero => exact le
    | succ n ih => rwa [← pow n, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero] at ih
  choose x hx using fun n => Tate.exists_point (all n)
  obtain ⟨ψ, iso, ψT, -⟩ := Tate.exists_expand (p := p)
  obtain ⟨B, z, hz⟩ := exists_glue (emb S) x (injective_emb S) fun n r => ⟨ψ r,
    Tate.ext (F := (((emb S (n + 1)).comp ψ : Tate p →ₐ[ℂ_[p]] TateIntegralClosure₂ p) : Tate p →+* TateIntegralClosure₂ p)) (F' := (emb S n : Tate p →+* TateIntegralClosure₂ p))
      (continuous_of_le _ fun f => ((norm_emb S (n + 1) (ψ f)).trans (iso f)).le) (continuous_of_le _ fun f => (norm_emb S n f).le)
      (fun c => (((emb S (n + 1)).comp ψ).commutes c).trans ((emb S n).commutes c).symm)
      (by change emb S (n + 1) (ψ _) = emb S n _; rw [ψT, map_pow, emb_T_pow]) r,
    Tate.ext (F := (((x (n + 1)).comp ψ : Tate p →ₐ[ℂ_[p]] ℂ_[p]) : Tate p →+* ℂ_[p])) (F' := (x n : Tate p →+* ℂ_[p]))
      (continuous_of_le _ (Tate.norm_point ((x (n + 1)).comp ψ))) (continuous_of_le _ (Tate.norm_point (x n)))
      (fun c => (((x (n + 1)).comp ψ).commutes c).trans ((x n).commutes c).symm)
      (by change x (n + 1) (ψ _) = x n _; rw [ψT, map_pow, hx, hx, pow]) r⟩
  obtain ⟨x', hx'⟩ := Deck.exists_extension B (fun r => emb_zero S r ▸ (hz 0 r).1) z
  exact ⟨x', fun n => (hx' ⟨_, (hz n _).1⟩).trans ((hz n _).2.trans (hx n))⟩

theorem exists_near (n : ℕ) (r : Tate p) {η : ℝ} (pos : 0 < η) :
    ∃ P : ℂ_[p][X], (∀ i, ‖P.coeff i‖ ≤ ‖emb S n r‖) ∧ ‖emb S n r - aeval (emb S n (Tate.T p)) P‖ ≤ η := by
  simp only [aeval_algHom_apply, ← map_sub, norm_emb]
  rcases le_total ‖r‖ η with h | h
  · exact ⟨0, by simp, by simpa using h⟩
  · obtain ⟨P, hP⟩ := (Tate.dense (p := p)).exists_dist_lt r pos
    rw [dist_eq_norm] at hP
    refine ⟨P, (Tate.norm_le_iff P (norm_nonneg _)).1 ?_, hP.le⟩
    have e : aeval (Tate.T p) P = r + -(r - aeval (Tate.T p) P) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    rw [norm_neg]
    exact hP.le.trans h

theorem smul_root {h : Deck p} {x : TateIntegralClosure₂ p →ₐ[ℂ_[p]] ℂ_[p]} (fix : ∀ f, x (h • f) = x f) {n : ℕ}
    (ne : x (emb S n (Tate.T p)) ≠ 0) (m : ℕ) : h • emb S m (Tate.T p) = emb S m (Tate.T p) := by
  have hp : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  refine eq_of_pow_eq (x : TateIntegralClosure₂ p →+* ℂ_[p]) hp ?_ (fix _) fun h0 => ?_
  · rw [← smul_pow', emb_T_pow_pow, Deck.smul_algebraMap, Tate.act_T]
  · replace h0 : x (emb S m (Tate.T p)) = 0 := h0
    apply pow_ne_zero (p ^ n) ne
    rw [← map_pow, emb_T_pow_pow, ← emb_T_pow_pow S m, map_pow, h0, zero_pow hp]

theorem exists_principal {w : TateIntegralClosure₂ p} (ne : w ≠ 0)
    (fix : ∀ h : Deck p, h.1.2 = 1 → (∀ n, h • emb S n (Tate.T p) = emb S n (Tate.T p)) → h • w ^ p = w ^ p)
    (unr : ∀ (h : Deck p) (x : TateIntegralClosure₂ p →ₐ[ℂ_[p]] ℂ_[p]), h.1.2 = 1 → (∀ n, h • emb S n (Tate.T p) = emb S n (Tate.T p)) →
      (∀ f, x (h • f) = x f) → h • w = w) :
    ∃ r v : TateIntegralClosure₂ p, w = r * v ∧
      (∀ h : Deck p, h.1.2 = 1 → (∀ n, h • emb S n (Tate.T p) = emb S n (Tate.T p)) → h • r = r) ∧ ‖v ^ p - 1‖ < 1 := by
  classical
  obtain ⟨n, f, hf⟩ := exists_emb S fix
  have f0 : f ≠ 0 := by
    rintro rfl
    exact pow_ne_zero _ ne (hf.trans (map_zero _))
  obtain ⟨c, Z, u, hc, hZ, hu, rfl⟩ := Tate.exists_factors f0
  have dvd : ∀ z ∈ Z, z ≠ 0 → p ∣ Z.count z := by
    intro z hz z0
    by_contra order
    obtain ⟨u', prime, e⟩ := exists_split hc Z hu (hZ z hz)
    obtain ⟨h, x, one, hx, inert, move⟩ := exists_inertia (w := (S.Ψ ^ n) w) (hZ z hz) prime order
      (by rw [← map_pow, hf, pow_emb, e])
    obtain ⟨h', one', e'⟩ := exists_conj_pow S n h one
    have inert' : ∀ f, x.comp (S.Ψ ^ n).toAlgHom (h' • f) = x.comp (S.Ψ ^ n).toAlgHom f := fun f => by
      change x ((S.Ψ ^ n) _) = x ((S.Ψ ^ n) _)
      rw [e', inert]
    have ne' : x.comp (S.Ψ ^ n).toAlgHom (emb S n (Tate.T p)) ≠ 0 := by
      change x ((S.Ψ ^ n) _) ≠ 0
      rwa [pow_emb, hx]
    exact move (by rw [← e', unr h' _ one' (smul_root S inert' ne') inert'])
  let Q : Tate p → Prop := fun a => ∃ r : TateIntegralClosure₂ p,
    (∀ h : Deck p, h.1.2 = 1 → (∀ n, h • emb S n (Tate.T p) = emb S n (Tate.T p)) → h • r = r) ∧ r ^ p = emb S n a
  have Qmul : ∀ a b, Q a → Q b → Q (a * b) := by
    rintro a b ⟨r, hr, ea⟩ ⟨s, hs, eb⟩
    exact ⟨r * s, fun h one t => by rw [smul_mul', hr h one t, hs h one t], by rw [mul_pow, map_mul, ea, eb]⟩
  have Qpow : ∀ a, Q (a ^ p) := fun a => ⟨emb S n a, fun h one t => smul_emb S one (t n) a, (map_pow _ _ _).symm⟩
  have Qc : Q (algebraMap ℂ_[p] _ c) := by
    obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (Fact.out : p.Prime).pos
    rw [map_pow]
    exact Qpow _
  have QZ : Q (Z.map fun z => Tate.T p - algebraMap ℂ_[p] _ z).prod := by
    rw [Finset.prod_multiset_map_count]
    refine Finset.prod_induction _ Q Qmul (by simpa using Qpow 1) fun z hz => ?_
    by_cases z0 : z = 0
    · refine ⟨emb S (n + 1) (Tate.T p ^ Z.count z), fun h one t => smul_emb S one (t _) _, ?_⟩
      rw [z0, map_zero, sub_zero, map_pow, map_pow, pow_right_comm, emb_T_pow]
    · obtain ⟨k, hk⟩ := dvd z (Multiset.mem_toFinset.1 hz) z0
      rw [hk, pow_mul']
      exact Qpow _
  obtain ⟨r, hr, e⟩ := Qmul _ _ Qc QZ
  rw [map_mul, ← e] at hf
  have r0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (Fact.out : p.Prime).ne_zero, zero_mul] at hf
    exact pow_ne_zero _ ne hf
  obtain ⟨v, hv, hv'⟩ := exists_div r0 hf
  refine ⟨r, v, hv, hr, ?_⟩
  rwa [hv', ← map_one (emb S n), ← map_sub, norm_emb]

end Disc

open Disc in
variable (p) in
theorem exists_cover : ∃ 𝒞 : Cover p (TateIntegralClosure₂ p) (Deck p), (∀ h, 𝒞.gal h = h.1.2) ∧ 𝒞.T 0 = algebraMap _ _ (Tate.T p) := by
  obtain ⟨S⟩ := nonempty_shift p
  refine ⟨{ gal := (MonoidHom.snd _ _).comp (Deck p).subtype
            T := fun n => emb S n (Tate.T p)
            smul_const := smul_const
            norm_smul := Deck.norm_smul
            norm_pow := TateIntegralClosure₂.norm_pow
            T_pow := emb_T_pow S
            norm_T := fun n => (norm_emb S n _).trans Tower.norm_T
            smul_T := fun h => by rw [emb_zero, Deck.smul_algebraMap, Tate.act_T]
            root := TateIntegralClosure₂.exists_root
            complete := TateIntegralClosure₂.exists_complete
            finite := Deck.finite_orbit
            norm_point := fun x => TateIntegralClosure₂.norm_map_le norm_pow (x : TateIntegralClosure₂ p →+* ℂ_[p])
              (Tate.norm_point (x.comp (IsScalarTower.toAlgHom ℂ_[p] (Tate p) (TateIntegralClosure₂ p))))
            point := exists_point S
            conj := fun g x x' same => Deck.exists_conj g (by rwa [emb_zero] at same)
            near := fun f fix η pos => ?_
            principal := fun w ne fix unr => exists_principal S ne fix unr }, fun _ => rfl, emb_zero S _⟩
  obtain ⟨n, r, rfl⟩ := exists_emb S fix
  exact ⟨n, exists_near S n r pos⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
