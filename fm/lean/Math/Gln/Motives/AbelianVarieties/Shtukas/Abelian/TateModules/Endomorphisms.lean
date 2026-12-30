import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.CompatibleSystem
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.Commutant

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Abelian.TateModuleRepresentations
open Filter Module Weights.Field Weights.Rep Representation TensorProduct Function
open Weights.Statement hiding AbsoluteGaloisGroupOfRationals TheoremB MostPrimesBoundEveryPrime
open scoped Quaternion

local notation "Ω" => PadicAlgCl 2

variable [Chebotarev] {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] {S : Compatible K M}
  {X : Model K} {n : ℕ}

variable (S) in
def Compatible.Distinct : Prop := Injective fun ι => (S.ρ 2 ι).character

theorem Compatible.Distinct.exists_coeff (d : S.Distinct) {c : (M →+* Ω) → Ω}
    (h : ∀ᶠ σ in cofiniteFrobeniusFilter₂ K, IsRat (∑ ι, c ι * (S.ρ 2 ι).character σ)) : ∃ x : M, ∀ ι, c ι = ι x := by
  let j : M →+* (M →+* Ω) → Ω := RingHom.pi id
  have span : Submodule.span Ω (Set.range j) = ⊤ := span_flip_eq_top_iff_linearIndependent (f := fun ι : M →+* Ω => ⇑ι) |>.2
    ((linearIndependent_monoidHom M Ω).comp RingHom.toMonoidHom RingHom.coe_monoidHom_injective)
  obtain ⟨_, ⟨x, rfl⟩, s, hs, key⟩ := exists_rational (k := Ω) j.range.toAddSubmonoid
    (by rintro q _ ⟨x, rfl⟩; exact ⟨q * x, funext fun ι => by simp [j]⟩) (z := c) (span.ge trivial)
  refine ⟨x, fun ι => sub_eq_zero.1 (characters_independent (S.irreducible 2) d (c := fun ι => c ι - ι x) (congrFun ?_) ι)⟩
  refine eq_of_cofiniteFrobeniusFilter₂ (continuous_finsetSum _ fun ι _ => continuous_const.mul (S.continuous_character 2 ι)) continuous_const
    (eventually_frobs.2 ?_)
  filter_upwards [eventually_frobs.1 h, S.character_frob 2] with v h e σ hσ
  generalize -(S.Q v).nextCoeff = a at e
  simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  refine (key (Fintype.linearCombination Ω fun ι => (S.ρ 2 ι).character σ) (fun y hy => ?_) (h σ hσ)).symm
  obtain ⟨y, rfl⟩ := hs y hy
  simpa [Fintype.linearCombination_apply, j, e _ σ hσ] using isRat_sum (k := Ω) (y * a)

theorem IsRat.map {x : ℚ_[2]} (h : IsRat x) : IsRat (algebraMap _ Ω x) := h.imp fun _ e => by rw [e, map_ratCast]

variable (S X n) in
structure Frame where
  has : S.Has X n
  distinct : S.Distinct
  Φ : ((M →+* Ω) → Matrix (Fin n) (Fin n) Ω) →ₐ[Ω] End Ω (Ω ⊗[ℚ_[2]] (Fin (2 * X.g) → ℚ_[2]))
  e : ((M →+* Ω) × Fin n → Fin 2 → Ω) ≃ₗ[Ω] Ω ⊗[ℚ_[2]] (Fin (2 * X.g) → ℚ_[2])
  injective : Injective Φ
  commute_iff (f) : (∀ σ, Commute (overClosure (X.ρ 2) σ) f) ↔ ∃ u, Φ u = f
  trace (u σ) : LinearMap.trace _ _ (Φ u * overClosure (X.ρ 2) σ) = ∑ ι, (u ι).trace * (S.ρ 2 ι).character σ
  e_rep (σ x) : overClosure (X.ρ 2) σ (e x) = e fun i => S.ρ 2 i.1 σ (x i)
  e_mix (u x) : Φ u (e x) = e fun i => ∑ b, u i.1 i.2 b • x (i.1, b)

theorem exists_commutant {k G V W I : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Nontrivial W] [Fintype I] {τ : Representation k G V}
    {ρ : I → Representation k G W} (irr : ∀ i, (ρ i).IsIrreducible) (inj : Injective fun i => (ρ i).character)
    (e : (piRep fun i : I × Fin n => ρ i.1).Equiv τ) : ∃ (Φ : (I → Matrix (Fin n) (Fin n) k) →ₐ[k] End k V)
      (e : (I × Fin n → W) ≃ₗ[k] V), Injective Φ ∧ (∀ f, (∀ σ, Commute (τ σ) f) ↔ ∃ u, Φ u = f) ∧
      (∀ u σ, LinearMap.trace _ _ (Φ u * τ σ) = ∑ ι, (u ι).trace * (ρ ι).character σ) ∧
      (∀ σ x, τ σ (e x) = e fun i => ρ i.1 σ (x i)) ∧ ∀ u x, Φ u (e x) = e fun i => ∑ b, u i.1 i.2 b • x (i.1, b) := by
  let c := e.toLinearEquiv.conjAlgEquiv k
  have hc (σ) : τ σ = c (piRep (fun i : I × Fin n => ρ i.1) σ) := (e.conj_apply_self σ).symm
  refine ⟨c.toAlgHom.comp (mix k W I n), e.toLinearEquiv, c.injective.comp mix_injective, fun f => ⟨fun h => ?_, ?_⟩,
    fun u σ => ?_, fun σ x => (e.isIntertwining _ _ σ x).symm,
    fun u x => congrArg (fun x => e.toLinearEquiv (mix k W I n u x)) (e.toLinearEquiv.symm_apply_apply x)⟩
  · obtain ⟨f, rfl⟩ := c.surjective f
    exact (exists_mix irr inj (f := f) fun σ => .of_map c.injective (hc σ ▸ h σ)).imp fun _ => congrArg c
  · rintro ⟨u, rfl⟩ σ
    exact hc σ ▸ (mix_commute u σ).map c
  · rw [← mix_trace, ← LinearMap.trace_conj' _ e.toLinearEquiv, hc]
    exact congrArg _ (map_mul c _ _).symm

theorem Compatible.Has.frame (h : S.Has X n) (d : S.Distinct) : Nonempty (Frame S X n) := by
  obtain ⟨Φ, e, a, b, c, f, g⟩ := exists_commutant (S.irreducible 2) d (h.equiv 2).some.symm
  exact ⟨⟨h, d, Φ, e, a, b, c, f, g⟩⟩

theorem baseChange_injective {V : Type} [AddCommGroup V] [Module ℚ_[2] V] {f g : End ℚ_[2] V}
    (h : f.baseChange Ω = g.baseChange Ω) : f = g := LinearMap.baseChangeHom_injective ℚ_[2] V Ω h

theorem exists_lift {R A B : Type} [Ring R] [Ring A] [Ring B] (j : A →+* B) (inj : Injective j) (D : Subring A) (r : R →+* B)
    (h : ∀ x, r x ∈ D.map j) : ∃ f : R →+* A, ∀ x, f x ∈ D := by
  choose f mem e using fun x => Subring.mem_map.1 (h x)
  exact ⟨⟨⟨⟨f, inj (by simp only [e, map_one])⟩, fun _ _ => inj (by simp only [e, map_mul])⟩,
    inj (by simp only [e, map_zero]), fun _ _ => inj (by simp only [e, map_add])⟩, mem⟩

namespace Frame
variable (F : Frame S X n) {f : End ℚ_[2] (Fin (2 * X.g) → ℚ_[2])} {u : (M →+* Ω) → Matrix (Fin n) (Fin n) Ω}

def D : Subring ((M →+* Ω) → Matrix (Fin n) (Fin n) Ω) :=
  ((X.S 2).algebra.map (End.baseChangeHom ℚ_[2] Ω _).toRingHom).comap F.Φ.toRingHom

theorem mem_D : u ∈ F.D ↔ ∃ f ∈ (X.S 2).algebra, f.baseChange Ω = F.Φ u := Iff.rfl

theorem exists_eq (h : ∀ σ, Commute (X.ρ 2 σ) f) : ∃ u, f.baseChange Ω = F.Φ u :=
  ((F.commute_iff (f.baseChange Ω)).1 fun σ => (h σ).map (End.baseChangeHom ℚ_[2] Ω _)).imp fun _ => .symm

theorem trace_mul (h : f.baseChange Ω = F.Φ u) (σ) :
    algebraMap _ Ω (LinearMap.trace _ _ (f * X.ρ 2 σ)) = ∑ ι, (u ι).trace * (S.ρ 2 ι).character σ := by
  rw [← F.trace, ← h, overClosure_apply, ← LinearMap.baseChange_mul, LinearMap.trace_baseChange]

theorem trace_eq (h : f.baseChange Ω = F.Φ u) : algebraMap _ Ω (LinearMap.trace _ _ f) = ∑ ι, (u ι).trace * 2 := by
  simpa using F.trace_mul h 1

theorem isForm : IsForm F.D where
  smul q u h := by
    obtain ⟨f, h, e⟩ := F.mem_D.1 h
    exact F.mem_D.2 ⟨_, TateModule.smul_mem q h, by
      rw [LinearMap.baseChange_smul, e, map_smul, ← algebraMap_smul Ω, map_ratCast]⟩
  span u := by
    rw [← Submodule.apply_mem_span_image_iff_mem_span (f := F.Φ.toLinearMap) F.injective]
    refine Submodule.span_le.2 ?_ (mem_span_baseChange (X.ρ 2) ((F.commute_iff _).2 ⟨u, rfl⟩))
    rintro _ ⟨f, h, rfl⟩
    replace h := X.mem_span h
    induction h using Submodule.span_induction with
    | mem f h =>
      obtain ⟨u, e⟩ := F.exists_eq (TateModule.commute_of_mem h)
      exact Submodule.subset_span ⟨u, F.mem_D.2 ⟨f, h, e⟩, e.symm⟩
    | zero => rw [LinearMap.baseChange_zero]; exact zero_mem _
    | add _ _ _ _ a b => rw [LinearMap.baseChange_add]; exact add_mem a b
    | smul c _ _ a => rw [LinearMap.baseChange_smul]; exact Submodule.smul_of_tower_mem _ c a
  trace u h := by
    obtain ⟨f, h, e⟩ := F.mem_D.1 h
    exact F.distinct.exists_coeff ((X.rational_cofiniteFrobeniusFilter₂ h).mono fun σ h => F.trace_mul e σ ▸ h.map)

include F in
theorem eq_zero (H : NumberFieldAbelianVarietyTheorems) (min : ∀ m, m ≠ 0 → (∃ Y, S.Has Y m) → n ≤ m) (h : f ∈ (X.S 2).algebra)
    (ne : f.ker ≠ ⊥) : f = 0 := by
  obtain ⟨N, hN⟩ : ∃ N : Subrepresentation (X.ρ 2), N.toSubmodule = f.ker :=
    ⟨IntertwiningMap.ker (X.ρ 2) (X.ρ 2) ⟨f, fun σ => (TateModule.commute_of_mem h σ).symm⟩, rfl⟩
  obtain ⟨Y, hY⟩ := model_of_mem H (X.ker_mem h N hN)
  obtain ⟨p, idem, comm, tr⟩ := exists_projector (X.semisimple 2) N
  obtain ⟨u, e⟩ := F.exists_eq comm
  have char (σ) := F.trace_mul e σ
  simp only [tr, ← hY] at char
  obtain ⟨x, hx⟩ := F.distinct.exists_coeff (c := fun ι => (u ι).trace) <|
    (Y.compatible 2 2).mono fun σ ⟨t, h, _⟩ => ⟨t, by rw [← char, h]; simp⟩
  obtain ⟨ι⟩ : Nonempty (M →+* Ω) := inferInstance
  have : u * u = u := F.injective (by rw [map_mul, ← e, ← LinearMap.baseChange_mul, idem])
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (u ι).trace = m := ⟨_, (Matrix.trace_toLin'_eq _).symm.trans
    (LinearMap.IsIdempotentElem.isProj_range _ (IsIdempotentElem.map (congrFun this ι) Matrix.toLinAlgEquiv')).trace⟩
  obtain rfl : x = m := ι.injective (by rw [← hx, hm, map_natCast])
  have has : S.Has Y m := fun σ => by simp only [char, hx, map_natCast, Compatible.total, Finset.mul_sum]
  have dim : 2 * Y.g = finrank ℚ_[2] f.ker := by
    rw [← hN]
    simpa only [char_one, Nat.cast_inj, finrank_fin_fun] using congrFun hY 1
  rw [has.dim] at dim
  have le := min m (by rintro rfl; exact ne (Submodule.finrank_eq_zero.1 (by omega))) ⟨Y, has⟩
  refine LinearMap.ker_eq_top.1 (Submodule.eq_top_of_finrank_eq (f.ker.finrank_le.antisymm ?_))
  rw [← dim, finrank_fin_fun, F.has.dim]
  gcongr

include F in
theorem le_two (H : NumberFieldAbelianVarietyTheorems) (min : ∀ m, m ≠ 0 → (∃ Y, S.Has Y m) → n ≤ m) : n ≤ 2 := by
  by_contra! lt
  have d : 0 < finrank ℚ M := finrank_pos
  have dim := F.has.dim
  obtain ⟨o⟩ : Nonempty (Fin (2 * X.g)) := ⟨⟨0, by rw [dim]; positivity⟩⟩
  obtain ⟨s, sub, span, ind⟩ := exists_linearIndependent Ω (F.D : Set ((M →+* Ω) → Matrix (Fin n) (Fin n) Ω))
  have := ind.finite
  let _ := Fintype.ofFinite s
  have card := finrank_eq_card_basis (Basis.mk ind fun u _ => by rw [Subtype.range_coe, span]; exact F.isForm.span u)
  have ex (u : s) : ∃ a, up ℚ_[2] a ∈ (X.S 2).algebra ∧ (up ℚ_[2] a).baseChange Ω = F.Φ u := by
    obtain ⟨f, h, e⟩ := F.mem_D.1 (sub u.2)
    obtain ⟨a, rfl, -⟩ := X.exists_matrix h
    exact ⟨a, h, e⟩
  choose a mem e using ex
  have : LinearIndependent ℚ fun u i => a u i o := Fintype.linearIndependent_iff.2 fun c hc u => by
    have z := F.eq_zero H min (f := ∑ u, (c u : ℚ_[2]) • up ℚ_[2] (a u)) (sum_mem fun u _ => TateModule.smul_mem _ (mem u)) <|
      (Submodule.ne_bot_iff _).2 ⟨Pi.single o 1, funext fun i => by
        simpa [up_apply] using congrArg (Rat.cast (K := ℚ_[2])) (congrFun hc i), by simp⟩
    refine Rat.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 ind (fun u => (c u : Ω)) (F.injective ?_) u)
    have := congrArg (End.baseChangeHom ℚ_[2] Ω _) z
    rw [map_sum, map_zero] at this ⊢
    refine (Finset.sum_congr rfl fun u _ => ?_).trans this
    rw [map_smul, map_smul, ← e, ← algebraMap_smul Ω (c u : ℚ_[2]), map_ratCast]
    rfl
  have le := card ▸ this.fintype_card_le_finrank
  simp only [finrank_pi_fintype, finrank_matrix, Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card,
    Fintype.card_fin, finrank_self, smul_eq_mul] at le
  nlinarith [mul_pos d (show 0 < n by omega)]

theorem hasAction {R : Type} [Ring R] (r : R →+* (M →+* Ω) → Matrix (Fin n) (Fin n) Ω) (h : ∀ x, r x ∈ F.D) :
    X.A.HasAction R := by
  obtain ⟨f, mem⟩ := exists_lift (A := End ℚ_[2] (Fin (2 * X.g) → ℚ_[2])) (B := End Ω (Ω ⊗[ℚ_[2]] (Fin (2 * X.g) → ℚ_[2])))
    (End.baseChangeHom ℚ_[2] Ω (Fin (2 * X.g) → ℚ_[2])).toRingHom (fun _ _ => baseChange_injective) (X.S 2).algebra
    (F.Φ.toRingHom.comp r) fun x => F.mem_D.1 (h x)
  refine ⟨2 * X.g, X.ρ 2, X.S 2, f, fun x => ?_⟩
  obtain ⟨m, hm, φ, h⟩ := mem x
  exact ⟨m, φ, hm, h⟩

theorem hasQuaternion {a b : M} {i j} (hi : i ∈ F.D) (hj : j ∈ F.D) (ii : i * i = scalars Ω n a)
    (jj : j * j = scalars Ω n b) (ji : j * i = -(i * j)) : X.A.HasAction ℍ[M, a, b] := by
  let _ := (scalars (M := M) Ω n).toAlgebra' fun _ _ => funext fun _ => by simp [scalars_apply]
  obtain ⟨r, h⟩ := exists_quaternion (M := M) F.D F.isForm.scalars_mem hi hj ii jj ji
  exact F.hasAction r.toRingHom h

end Frame

theorem Compatible.Distinct.exists_frame (d : S.Distinct) (H : NumberFieldAbelianVarietyTheorems) (B : TheoremB 2) :
    ∃ X, Nonempty (Frame S X 2) := by
  obtain ⟨n, ⟨hn, X, h⟩, min⟩ := wellFounded_lt.has_min {n | n ≠ 0 ∧ ∃ X, S.Has X n} (S.exists_has H B)
  have := (h.frame d).some.le_two H fun m a b => not_lt.1 (min m ⟨a, b⟩)
  obtain ⟨k, hk⟩ : n ∣ 2 := by interval_cases n <;> simp_all
  have mem : (X.ρ 2).character ∈ tateChars 2 K := ⟨_, _, _, inferInstance, X.ρ 2, ⟨_, ⟨X.S 2⟩⟩, rfl⟩
  refine (S.has_of_mem H (n := 2) (nsmul_mem mem k) fun σ => ?_).imp fun Y h => h.frame d
  have : ((2 : ℕ) : Ω) = n * k := by exact_mod_cast hk
  rw [Pi.smul_apply, map_nsmul, h σ, this, nsmul_eq_mul]
  ring

end ShtukaTheory.Abelian.TateModuleRepresentations
