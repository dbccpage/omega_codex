import Gln.GaussianModel.Varieties.Transfer.TaylorFormula
noncomputable section
namespace GaussianVarieties.Transfer
open MvPolynomial Module

section
variable {K E E' F F' : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E'] [AddCommGroup F] [Module K F] [AddCommGroup F'] [Module K F']

theorem nullity (V : Submodule K E) [Module.Finite K V] (f : E →ₗ[K] F) : finrank K (V.map f) + finrank K ↥(V ⊓ f.ker) = finrank K V := by
  rw [← (f ∘ₗ V.subtype).finrank_range_add_finrank_ker, LinearMap.range_comp, V.range_subtype, ← V.finrank_map_subtype_eq, LinearMap.ker_comp, V.map_comap_subtype]

theorem finrank_map_le {V : Submodule K E} {W : Submodule K F'} [Module.Finite K V] [Module.Finite K W] {f : E →ₗ[K] F} (g : E →ₗ[K] F')
    (h : ∀ v ∈ V, g v ∈ W ∧ (g v = 0 → f v = 0)) : finrank K (V.map f) ≤ finrank K W := by
  linarith [nullity V f, nullity V g, Submodule.finrank_mono (show V.map g ≤ W from Submodule.map_le_iff_le_comap.2 fun v m => (h v m).1),
    Submodule.finrank_mono (show V ⊓ g.ker ≤ V ⊓ f.ker from fun v m => ⟨m.1, (h v m.1).2 m.2⟩)]

theorem exists_regular [Infinite K] {P : Type} [CommRing P] [IsNoetherianRing P] [Algebra K P] {N : Ideal P} (W : Submodule K P)
    (h : ∀ g, (∀ w ∈ W, w * g ∈ N) → g ∈ N) : ∃ w ∈ W, w ∈ regular N := by
  have := (associatedPrimes.finite P (P ⧸ N)).to_subtype
  obtain ⟨w, k⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun p : associatedPrimes P (P ⧸ N) => (p.1.restrictScalars K).comap W.subtype) fun ⟨p, a⟩ t => by
    obtain ⟨pr, x, rfl⟩ := isAssociatedPrime_iff.1 a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    have : g ∈ N := h g fun w m => by simpa [Algebra.smul_def, ← Ideal.Quotient.eq_zero_iff_mem (I := N)] using Submodule.eq_top_iff'.1 t ⟨w, m⟩
    exact pr.ne_top (by simp [Ideal.Quotient.eq_zero_iff_mem.2 this])
  have := not_congr (Set.ext_iff.1 (biUnion_associatedPrimes_eq_compl_regular P (P ⧸ N)) w)
  exact ⟨w, w.2, (isSMulRegular_quotient_iff_mem_of_smul_mem N w.1).1 (not_not.1 (this.1 (by simpa using k)))⟩
end

variable {K σ τ ι : Type} [Field K] [CharZero K] [Fintype σ] [Fintype τ] [DecidableEq τ] [Fintype ι] {I N N' : Ideal (MvPolynomial σ K)} {h : MvPolynomial σ K}
  {e r k : ℕ} {J : ι → Finset (MvPolynomial σ K)} {j₀ : σ}

instance instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule : Module.Finite K (homogeneousSubmodule σ K e) := .of_fg (homogeneousSubmodule_fg ..)

def hilb (N : Ideal (MvPolynomial σ K)) (e : ℕ) : ℕ := finrank K ((homogeneousSubmodule σ K e).map (N.restrictScalars K).mkQ)

theorem hilb_add (l : I ≤ N) (e) : hilb N e + finrank K ((homogeneousSubmodule σ K e ⊓ N.restrictScalars K).map (I.restrictScalars K).mkQ) = hilb I e := by
  have a := nullity (homogeneousSubmodule σ K e) (N.restrictScalars K).mkQ
  have b := nullity (homogeneousSubmodule σ K e) (I.restrictScalars K).mkQ
  have c := nullity (homogeneousSubmodule σ K e ⊓ N.restrictScalars K) (I.restrictScalars K).mkQ
  rw [Submodule.ker_mkQ] at a b c
  rw [inf_assoc, inf_eq_right.2 (show I.restrictScalars K ≤ N.restrictScalars K from l)] at c
  unfold hilb; omega

theorem hilb_anti (l : I ≤ N) (e) : hilb N e ≤ hilb I e := hilb_add l e ▸ le_self_add

theorem hilb_mono (h : ∀ g, (∀ j, X j * g ∈ N) → g ∈ N) : Monotone (hilb N) := by
  obtain ⟨w, m, r⟩ := exists_regular (homogeneousSubmodule σ K 1) fun g k => h g fun j => k _ (isHomogeneous_X ..)
  exact monotone_nat_of_le_succ fun e => finrank_map_le ((N.restrictScalars K).mkQ ∘ₗ .mulRight K w) fun v k =>
    ⟨⟨_, IsHomogeneous.mul k m, rfl⟩, by simpa [mul_comm] using r v⟩

theorem hilb_sat_mono : Monotone (hilb (sat N)) := hilb_mono fun _ h => mem_sat.2 fun j => (mem_sat.1 (h j) j).elim fun k m => ⟨k + 1, by rwa [pow_succ, mul_assoc]⟩

theorem hilb_shift (l : I ≤ N) (l' : I ≤ N') (hh : h.IsHomogeneous r) (m : ∀ a ∈ N, h * a ∈ N' ∧ (h * a ∈ I → a ∈ I)) (e) :
    hilb N' (r + e) + hilb I e ≤ hilb N e + hilb I (r + e) := by
  linarith [hilb_add l e, hilb_add l' (r + e), finrank_map_le (V := homogeneousSubmodule σ K e ⊓ N.restrictScalars K) (f := (I.restrictScalars K).mkQ)
    (W := (homogeneousSubmodule σ K (r + e) ⊓ N'.restrictScalars K).map (I.restrictScalars K).mkQ) ((I.restrictScalars K).mkQ ∘ₗ .mulLeft K h) fun a k =>
      ⟨⟨_, ⟨hh.mul k.1, (m a k.2).1⟩, rfl⟩, by simpa using (m a k.2).2⟩]

theorem exists_multiplier (reg : X j₀ ∈ regular I) (s : Finset (MvPolynomial σ K)) (hs : ∀ f ∈ s, f ∈ forms σ K) :
    ∃ f ∈ Ideal.span (s : Set _), f ∈ forms σ K ∧ ∃ n : ℕ, ∀ a ∈ sat (.span s ^ n ⊔ I), f * a ∈ I → a ∈ I := by
  set J := Ideal.span (s : Set (MvPolynomial σ K))
  obtain ⟨m, st⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstanceAs (IsNoetherianRing (MvPolynomial σ K)))
    ⟨fun n : ℕ => I.colon (J ^ n : Ideal _), fun _ _ l => Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right l)⟩
  choose! d hd using hs
  obtain ⟨f, ⟨a, b⟩, r⟩ := exists_regular (N := I.colon (J ^ m : Ideal _)) (homogeneousSubmodule σ K (s.sup d) ⊓ J.restrictScalars K) fun g h => by
    have : J ≤ Submodule.comap (LinearMap.mulRight _ g) (I.colon (J ^ m : Ideal _)) := Ideal.span_le.2 fun f k => Submodule.mem_colon.2 fun x hx =>
      pow_mem reg (s.sup d - d f) _ (by
        simpa [mul_assoc] using Submodule.mem_colon.1 (h (X j₀ ^ (s.sup d - d f) * f)
          ⟨by simpa [Nat.sub_add_cancel (Finset.le_sup k)] using (isHomogeneous_X_pow j₀ (s.sup d - d f)).mul (hd f k), J.mul_mem_left _ (Ideal.subset_span k)⟩) x hx)
    refine (st (m + 1) m.le_succ).ge (Submodule.mem_colon.2 fun x k => Submodule.mul_induction_on k (fun x a y b => ?_) fun _ _ a b => by simpa [mul_add] using add_mem a b)
    simpa only [LinearMap.mulRight_apply, smul_eq_mul, mul_comm, mul_left_comm] using Submodule.mem_colon.1 (Submodule.mem_comap.1 (this b)) x a
  obtain ⟨k, ar⟩ := J.exists_pow_inf_eq_pow_smul (I.colon (J ^ m : Ideal _))
  refine ⟨f, b, ⟨_, a⟩, m + k, fun g h z => ?_⟩
  obtain ⟨e, h⟩ := mem_sat.1 h j₀
  obtain ⟨x, hx, y, hy, eq⟩ := Submodule.mem_sup.1 h
  refine pow_mem reg e _ (eq ▸ add_mem ((ar (m + k) le_add_self).trans_le (Submodule.smul_le.2 fun a ha b hb => ?_) ⟨by simpa, ?_⟩) hy)
  · rw [smul_eq_mul, mul_comm]; exact Submodule.mem_colon.1 hb.2 a (by simpa using ha)
  · rw [eq_sub_of_add_eq eq]; exact sub_mem (Ideal.mul_mem_left _ _ (r g (Ideal.le_colon z))) (Ideal.le_colon hy)

variable (τ) in
def jets (k : ℕ) : Finset (τ →₀ ℕ) := (Finsupp.finite_of_degree_lt k).toFinset

@[simp] theorem mem_jets {κ} : κ ∈ jets τ k ↔ κ.degree < k := Set.Finite.mem_toFinset _

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem mul_component_mem {s : Finset (MvPolynomial σ K)} (hJ : ∀ i, ∀ f ∈ J i, f ∈ forms σ K) (hs : ∀ f ∈ s, f ∈ forms σ K) (hh : h ∈ forms σ K) {n g}
    (m : h * g ∈ power J n ⊔ .span s ^ k) (e) : h * homogeneousComponent e g ∈ power J n ⊔ .span s ^ k := by
  let H : Submonoid (Ideal (MvPolynomial σ K)) := ⟨⟨{I | I.IsHomogeneous (homogeneousSubmodule σ K)}, .mul⟩, by simp [Ideal.IsHomogeneous.top]⟩
  rw [← component_mul hh.choose_spec, ← decomposition.decompose'_apply]
  exact Ideal.IsHomogeneous.sup (H.prod_mem fun i _ => H.pow_mem (Ideal.homogeneous_span _ _ (hJ i)) _) (H.pow_mem (Ideal.homogeneous_span _ _ hs) _) _ m

theorem exists_count {ν : τ → σ → ℤ} {s : Finset (MvPolynomial σ K)} (hJ : ∀ i, ∀ f ∈ J i, f ∈ forms σ K) (hs : ∀ f ∈ s, f ∈ forms σ K) (eq : .span s = I)
    (reg : X j₀ ∈ regular I) (ch : h ∈ chart ν I) (hh : h.IsHomogeneous r) (rh : h ∈ regular I) :
    ∃ (C b : ℕ) (n₀ : ι → ℕ), ∀ n ≥ n₀, ∀ k e B, b * ∑ i, (n i + 7 * k) + 3 * k ≤ B → ∀ {E : Type} [AddCommGroup E] [Module K E] (π : MvPolynomial σ K →ₗ[K] E),
      (∀ g : MvPolynomial σ K, g.IsHomogeneous (C * k + e) → h ^ B * g ∈ I ^ k ∨ (∀ j, X j ^ B * g ∈ power J (n · + 6 * k) ⊔ I ^ k) → π g = 0) →
        (finrank K ((homogeneousSubmodule σ K (C * k + e)).map π) : ℝ) ≤ (jets τ k).card * (hilb (sat (power J n ⊔ I)) e + hilb I (C * k + e) - hilb I e) := by
  choose f mf hf n₀ inj using fun i => exists_multiplier reg (J i) (hJ i)
  choose b hb using fun j => exists_linear J I (X j)
  obtain ⟨C, hC⟩ : X j₀ * h ^ 8 * (∏ i, f i) ^ 7 ∈ forms σ K := mul_mem ⟨_, (isHomogeneous_X ..).mul (hh.pow _)⟩ (pow_mem (prod_mem fun i _ => hf i) _)
  refine ⟨C, Finset.univ.sup b, n₀, fun n ge k e B hB E _ _ π kill => ?_⟩
  let N' := I ⊔ .span {X j₀ ^ k * h ^ (8 * k)} * sat (power J (n · + 7 * k) ⊔ I)
  have shift := hilb_shift (N := sat (power J n ⊔ I)) (N' := N') (le_sup_right.trans le_sat) le_sup_left (hC.pow k) (fun a m => by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← Finset.prod_pow]
    refine ⟨Ideal.mem_sup_right (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (mem_sat.2 fun j => (mem_sat.1 m j).imp fun _ m => ?_)), fun z => ?_⟩
    · rw [mul_comm _ a, ← mul_assoc]
      exact (Ideal.sup_mul ..).trans_le (sup_le_sup (power_add (n' := fun _ => 7 * k)).ge (Ideal.mul_le_inf.trans inf_le_left))
        (Ideal.mul_mem_mul m (Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (mf i) _))
    let M : Submonoid _ := ⟨⟨{f | ∀ a ∈ sat (power J n ⊔ I), f * a ∈ I → a ∈ I}, fun x y a m z => y a m (x _ (Ideal.mul_mem_left _ _ m) (mul_assoc _ _ a ▸ z))⟩, by simp⟩
    exact M.prod_mem (fun i k => M.pow_mem (fun a m => inj i a (sat_mono (sup_le_sup_right
      ((Ideal.prod_le_inf.trans (Finset.inf_le k)).trans (Ideal.pow_le_pow_right (ge i))) _) m)) _) a m (mul_mem (pow_mem reg _) (pow_mem rh _) _ z)) e
  suffices finrank K ((homogeneousSubmodule σ K (C * k + e)).map π) ≤ (jets τ k).card * hilb N' (C * k + e) by
    grw [this]; push_cast; gcongr; exact le_sub_iff_add_le.2 (mod_cast shift)
  let W := (homogeneousSubmodule σ K (C * k + e)).map (N'.restrictScalars K).mkQ
  refine (finrank_map_le (W := (W.subtype.compLeft (jets τ k)).range) (.pi fun κ => (N'.restrictScalars K).mkQ ∘ₗ jet ν j₀ κ.1) fun g hg =>
    ⟨⟨fun κ => ⟨_, jet ν j₀ κ.1 g, jet_homogeneous hg, rfl⟩, rfl⟩, fun z => ?_⟩).trans ((LinearMap.finrank_range_le _).trans (by simp [finrank_pi_fintype, hilb, W]))
  have (κ : jets τ k) : ∃ a ∈ sat (power J (n · + 7 * k) ⊔ I), (taylor ν g).coeff κ - h ^ (8 * k) * a ∈ I := by
    obtain ⟨x, hx, _, hy, e⟩ := Submodule.mem_sup.1 (show jet ν j₀ κ.1 g ∈ N' by simpa using congr($z κ))
    obtain ⟨a, m, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy
    obtain ⟨y, d⟩ := pow_dvd_pow (X j₀ : MvPolynomial σ K) (mem_jets.1 κ.2).le
    exact ⟨y * a, Ideal.mul_mem_left _ _ m, pow_mem reg κ.1.degree _ (by convert hx; rw [mul_sub, ← jet_apply, ← e, d]; ring)⟩
  choose a ma ha using this
  choose G hG mark using fun κ : jets τ k => exists_lift ch k κ (a κ)
  rw [← homogeneousComponent_eq_self hg, ← sub_add_cancel g (∑ κ, h ^ (3 * k) * G κ), map_add, map_add,
    kill _ (homogeneousComponent_isHomogeneous ..) (.inl _), kill _ (homogeneousComponent_isHomogeneous ..) (.inr fun j => _), add_zero]
  · intro j
    subst eq
    refine mul_component_mem hJ hs ⟨_, isHomogeneous_X_pow j B⟩ ?_ _
    rw [Finset.mul_sum]
    refine sum_mem fun κ _ => ?_
    obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.1 (mark κ (n := (n · + 6 * k)) (x := X j) (e := b j * ∑ i, (n i + 7 * k)) (J := J)
      (by simpa only [add_assoc, ← Nat.succ_mul] using hb j _ _ (Ideal.mem_iInf.1 (ma κ) j)))
    refine Ideal.mem_of_dvd _ ?_ (Submodule.add_mem_sup (Ideal.mul_mem_left _ (h ^ (3 * k)) hx) (mem_pow_of_thick ch hy))
    rw [← mul_add, e, mul_left_comm]
    exact mul_dvd_mul_right (pow_dvd_pow _ (by grw [← hB, ← Finset.le_sup (Finset.mem_univ j)]; omega)) _
  · have := mem_pow_of_thick (g := g - ∑ κ, h ^ (3 * k) * G κ) (k := k) ch ((mem_thick ν).2 fun κ l => by
      convert sub_mem (ha ⟨κ, mem_jets.2 l⟩) (sum_mem (t := .univ) fun κ' _ => mem_jetIdeal.1 (hG κ') κ l) using 1
      simp only [map_sub, map_sum, coeff_sub, coeff_sum, Finset.sum_sub_distrib]
      nth_rw 3 [Fintype.sum_eq_single ⟨κ, mem_jets.2 l⟩]
      · simp
      · simp +contextual)
    subst eq
    simpa [power] using mul_component_mem (J := fun _ : Unit => ∅) (n := 1) (by simp) hs ⟨_, hh.pow B⟩
      (Ideal.mem_sup_right (Ideal.mem_of_dvd _ (mul_dvd_mul_right (pow_dvd_pow _ (by omega)) _) this)) _

end GaussianVarieties.Transfer
