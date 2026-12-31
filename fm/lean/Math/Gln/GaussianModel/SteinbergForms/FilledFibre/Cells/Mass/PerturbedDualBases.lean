import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.TateAlgebra

noncomputable section
namespace SteinbergForms.Filling.Cells.Mass
open SteinbergRankThree.Half Set MvPolynomial SteinbergForms.Local
open Filter hiding map
open SteinbergForms.Leaf (toC norm_toC)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local.Residue (Dual monic ValuationIntegers)
open Fintype (card)

variable [SteinbergRankThree.Datum] {S α μ κ ν : Type} [Fintype μ] [Fintype κ] [Fintype ν] {Y : Set S} {u : α → S → Cl} {D c : ℕ}

structure IsDual (U : Set (μ → Cl)) (E : κ → MvPolynomial μ Cl) (K η : ℝ) (q : ν → MvPolynomial μ Cl →ₗ[Cl] Cl) (β : ν → MvPolynomial μ Cl) : Prop where
  int (i) : Small (cube μ) 1 (β i)
  le {f N B} : Small (cube μ) N f → Small U B f → N * η ≤ B → ∀ i, ‖q i f‖ ≤ K * B
  kill {f N} : Small (cube μ) N f → ∀ i j, ‖q i (E j * f)‖ ≤ K * (N * η)
  dual {f N} : Small (cube μ) N f → ∃ G : κ → MvPolynomial μ Cl, (∀ j, Small (cube μ) (K * N) (G j)) ∧
    Small (cube μ) (K * (N * η)) (f - ∑ i, q i f • β i - ∑ j, E j * G j)

section
variable {R : Type} [CommRing R] {χ : R →+* Cl} (b : ∀ r, ‖χ r‖ ≤ 1) {eq : μ → MvPolynomial μ R} (d : Dual ν ℓ D eq c) {n : ℕ} (n₀ : n ≠ 0)
  {E : κ → MvPolynomial μ Cl} (σ : μ ≃ κ) (h : ∀ j, map χ (eq j) = (n : Cl) • E (σ j))
include b

omit [Fintype μ] in
theorem small_map (g : MvPolynomial μ R) : Small (cube μ) 1 (map χ g) := fun _ m => norm_eval_le (fun _ => coeff_map χ g _ ▸ b _) m

include n₀ h

theorem coord_le {g B M} (k : Small (zone fun j x => eval x (E j)) B (map χ g)) (l : (ℓ : ℝ)⁻¹ ^ M ≤ B) (i) :
    ‖(n : Cl)‖ ^ (card μ * (D + 1) ^ card μ + 1) * ‖χ (d.coord M i g)‖ ≤ B := by
  rw [← norm_pow, ← norm_mul, ← map_natCast χ, ← map_pow, ← map_mul]
  refine le_of_not_gt fun o => ?_
  obtain ⟨s, s₀, s₁⟩ := Residue.exists_norm_between ((pow_pos inv_p_pos _).trans_le l) o
  obtain ⟨t, T⟩ := ValuationIntegers.exists_eq ((norm_toC s).trans_le (s₁.le.trans (b _)))
  obtain ⟨ψ, e⟩ := ValuationIntegers.exists_hom χ b
  have := (d.map ψ fun _ => rfl).dvd_coord (δ := (n : ValuationIntegers)) (t := t) (M := M) (f := map ψ g) ValuationIntegers.gauss ValuationIntegers.splits
    (by rw [ValuationIntegers.dvd_iff, T, norm_toC]; simpa [Leaf.Roots.norm_ell] using l.trans s₀.le) (fun x H => by
      rw [ValuationIntegers.dvd_iff, T, norm_toC, eval_map_integers_eq_aeval e]
      refine (k.dense (fun _ => ValuationIntegers.norm_le _) (σ.surjective.forall.2 fun j => ?_)).trans s₀.le
      have := ValuationIntegers.dvd_iff.1 (H j)
      rw [eval_map_integers_eq_aeval e, h, map_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, map_natCast, norm_mul] at this
      exact (mul_le_iff_le_one_right (by simpa)).1 this) i
  rw [Dual.coord_map, ← map_natCast ψ, ← map_pow, ← map_mul, ValuationIntegers.dvd_iff, e, T, norm_toC, norm_algebraMap'] at this
  exact s₁.not_ge this

theorem isDual (s : ∀ c, ‖c‖ ≤ 1 → ∃ r, χ r = c) {n' : ℕ} (n'₀ : n' ≠ 0) {U} (sub : zone (fun j x => eval x ((n' : Cl)⁻¹ • E j)) ⊆ U) (M) :
    IsDual U E (ℓ ^ c / ‖((n * n' : ℕ) : Cl)‖ ^ (card μ * (D + 1) ^ card μ + 1))
    ((ℓ : ℝ)⁻¹ ^ M) (fun i => ((ℓ : Cl) ^ c)⁻¹ • (d.map χ fun _ => rfl).coord M i) fun i => map χ (d.β i) := by
  have p := p_pos
  have n₁ : ‖(n : Cl)‖ ≤ 1 := by simpa using b n
  have n₂ : 0 < ‖((n * n' : ℕ) : Cl)‖ := norm_pos_iff.2 (mod_cast mul_ne_zero n₀ n'₀)
  have n₃ : ‖((n * n' : ℕ) : Cl)‖ ≤ ‖(n : Cl)‖ := by grw [Nat.cast_mul, norm_mul, IsUltrametricDist.norm_natCast_le_one Cl n', mul_one]
  have K := le_div_self (pow_pos p c).le (pow_pos n₂ _) (pow_le_one₀ (n := card μ * (D + 1) ^ card μ + 1) n₂.le (n₃.trans n₁))
  have L : ‖((ℓ : Cl) ^ c)⁻¹‖ = ℓ ^ c := by simp
  have Q (i) (t : Cl) (g) : (((ℓ : Cl) ^ c)⁻¹ • (d.map χ fun _ => rfl).coord M i) (t • map χ g) = ((ℓ : Cl) ^ c)⁻¹ * (t * χ (d.coord M i g)) := by
    rw [LinearMap.smul_apply, map_smul, Dual.coord_map]; rfl
  refine ⟨fun _ => small_map b _, fun {f N B} k u l i => ?_, fun {f N} k i j => ?_, fun {f N} k => ?_⟩ <;> have N₀ := k.nonneg <;>
    obtain ⟨t, g, o, rfl⟩ := k.exists_smul b s
  · have B₀ : 0 ≤ B := le_trans (by positivity) l
    obtain rfl | z := eq_or_ne t 0; · simp only [zero_smul, map_zero, norm_zero]; positivity
    have z := norm_pos_iff.2 z
    have := coord_le b d (mul_ne_zero n₀ n'₀) (E := fun j => (n' : Cl)⁻¹ • E j) σ (by simp [h, smul_smul, n'₀]) (g := g) (B := B / ‖t‖) (M := M) (fun x m => (le_div_iff₀' z).2 (by rw [← norm_mul, ← smul_eval]; exact u x (sub m)))
      ((le_div_iff₀' z).2 (by grw [o, l])) i
    grw [Q, norm_mul, norm_mul, L, (le_div_iff₀' (pow_pos n₂ _)).2 this]
    apply le_of_eq; field_simp
  · obtain ⟨j, rfl⟩ := σ.surjective j
    obtain ⟨r, e⟩ := Ideal.mem_span_singleton.1 (d.coord_mem (M := M) (f := eq j * g) (Ideal.mem_span_singleton_self _)
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (.inl (.inl ⟨j, rfl⟩)))) i)
    rw [show E (σ j) * t • map χ g = (t / n) • map χ (eq j * g) by simp [h, smul_smul, n₀], Q, e, norm_mul, L]
    grw [norm_mul, map_mul, norm_mul, b r, norm_div, o, (pow_le_of_le_one n₂.le (n₃.trans n₁) (Nat.succ_ne_zero _)).trans n₃]
    apply le_of_eq; simp; ring
  · obtain ⟨a, _, m, e⟩ := Ideal.mem_span_insert.1 (d.sub_mem M g)
    obtain ⟨G, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
    refine ⟨fun j => (((ℓ : Cl) ^ c)⁻¹ * t * n) • map χ (G (σ.symm j)), fun j x m => ?_, fun x m => ?_⟩
    · grw [smul_eval, norm_mul, norm_mul, norm_mul, small_map b _ x m, L, ← K, n₁, o]; simp
    refine le_trans (le_of_eq (congrArg _ ?_)) (show ‖((ℓ : Cl) ^ c)⁻¹ * (t * (eval x (map χ a) * ℓ ^ M))‖ ≤ _ by
      grw [norm_mul, norm_mul, norm_mul, small_map b _ x m, L, o, ← K]; simp)
    have e := congr(eval x (map χ $e))
    simp only [Q, ← σ.sum_comp, σ.symm_apply_apply]
    simp only [map_sub, map_add, map_mul, map_sum, map_pow, map_natCast, h, smul_eval, map_C, eval_C, ← Dual.coord_apply] at e ⊢
    rw [eq_sub_of_add_eq e.symm]
    simp only [mul_sub, Finset.mul_sum]
    refine congrArg₂ _ (congrArg₂ _ ?_ (Finset.sum_congr rfl fun _ _ => by ring)) (Finset.sum_congr rfl fun _ _ => by ring)
    have := NeZero.ne (ℓ : Cl)
    field_simp

end

omit [SteinbergRankThree.Datum] in
theorem perturb {Λ : Type} [CommRing Λ] {p n : ℕ} {Φ : μ ⊕ Empty → MvPolynomial μ Λ} (d : Dual ν p D (Residue.eqs n Φ) c) (h : μ → MvPolynomial μ Λ) :
    ∃ s : Finset (μ →₀ ℕ), Nonempty (Dual s p D (fun j => Φ (.inl j) - (n : MvPolynomial μ Λ) * h j) (c * card μ)) := by
  let σ : Residue.Tot Λ μ Empty →ₐ[Λ] MvPolynomial μ Λ := Residue.value X (Sum.elim h Empty.elim)
  let I := Ideal.span (range fun j => Φ (.inl j) - (n : MvPolynomial μ Λ) * h j)
  suffices ∀ j : μ, ∃ g : MvPolynomial μ Λ, (p : MvPolynomial μ Λ) ^ c * (X j ^ (D + 1) - (p : MvPolynomial μ Λ) * g) ∈ I by
    choose g k using this; exact Residue.exists_dual (g := g) k
  intro j
  have := (Submodule.sub_mem_iff_left _ (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (map_dvd C (Residue.dvd_res
    (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨.inl j, rfl⟩)))) (Ideal.subset_span (.inl (by simp)))))).1 (d.sub_mem (c + 1) (monic p D d.g (.inl j)))
  obtain ⟨a, z, m, e⟩ := Ideal.mem_span_insert.1 this
  refine ⟨σ (d.g (.inl j) + a), ?_⟩
  convert Residue.map_mem_of_span σ.toRingHom (I := I) m (forall_mem_range.2 <| Sum.rec (fun j =>
    neg_mem_iff.1 (Ideal.subset_span ⟨j, by simp [σ, Residue.eqs]⟩)) nofun) using 1
  rw [eq_sub_of_add_eq' e.symm]
  simp [monic, show σ (X (.inl j)) = X j by simp [σ, Residue.value]]; ring

omit [Fintype μ] [Fintype κ] in
theorem zone_congr {e e' : κ → (μ → Cl) → Cl} (h : ∀ j, ∀ x ∈ cube μ, ‖e j x - e' j x‖ ≤ 1) : zone e = zone e' :=
  sep_ext_iff.2 fun x m => forall_congr' fun j => ⟨le_of_near' (h j x m), le_of_near (h j x m)⟩

structure Proper (Y : Set S) (u : α → S → Cl) (e : S → κ → (μ → Cl) → Cl) : Prop where
  sat : Saturated Y u
  card : card μ = card κ
  mem (j) : (fun p => e p.1 j p.2) ∈ fam μ Y u
  lt : ∀ y ∈ Y, ∀ x ∈ zone (e y), ∀ j, ‖x j‖ < 1

variable {T R : Type} [CommRing R]

def IsPoly (ev : T → R →+* Cl) (q : T → ν → MvPolynomial μ Cl →ₗ[Cl] Cl) : Prop := ∀ i F, ∃ g, ∀ y, ev y g = q y i (map (ev y) F)

omit [Fintype μ] in
theorem aeval_spec (y) (x : μ → ℂ_[ℓ]) (P) : aeval (Sum.elim x fun a => (u a y : ℂ_[ℓ])) P = aeval x (spec u y (sumAlgEquiv Cl μ α P)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ a b => simp only [map_add, a, b]
  | mul_X _ j a => simp only [map_mul, a]; cases j <;> simp [PadicComplex.coe_eq]

theorem exists_family (sat : Saturated Y u) (P : μ → MvPolynomial (μ ⊕ α) Cl)
    (lt : ∀ y ∈ Y, ∀ x ∈ zone fun j x => eval x (spec u y (sumAlgEquiv Cl μ α (P j))), ∀ j, ‖x j‖ < 1) :
    ∃ (Λ : Type) (_ : CommRing Λ) (v : S → Λ →+* Cl) (s : _) (n : ℕ) (Φ : μ ⊕ Empty → MvPolynomial μ Λ) (_ : Residue.Family ℓ n {q | ∀ y ∈ Y, v y q = 0} Φ), n ≠ 0 ∧
      (∀ r, (v · r) ∈ polysIn u s) ∧ (∀ y ∈ Y, ∀ r, ‖v y r‖ ≤ 1) ∧ ∀ y j, map (v y) (Φ (.inl j)) = (n : Cl) • spec u y (sumAlgEquiv Cl μ α (P j)) := by
  have H (y) (m : y ∈ Y) (x : μ → ℂ_[ℓ]) (a : ∀ j, ‖x j‖ ≤ 1) (b : ∀ j, ‖aeval (Sum.elim x fun a => (u a y : ℂ_[ℓ])) (P j)‖ ≤ 1) (j) : ‖x j‖ < 1 := by
    simp only [aeval_spec] at b
    have := dense_zone _ ((IsUltrametricDist.isClosed_ball (0 : ℂ_[ℓ]) 1).preimage (continuous_apply j)) (fun x k => by simpa using lt y m x k j) a b
    simpa using this
  obtain ⟨t, k⟩ := (Residue.eventually_family sat (φ := Empty) (Sum.elim P Empty.elim) fun y m x a b => ⟨H y m x a fun j => b (.inl j), fun j => j.elim⟩).exists
  obtain ⟨𝕜, n, n₀, Φ, ⟨F⟩, same⟩ := k.exists
  refine ⟨MvPolynomial t 𝕜.int, inferInstance, fun y => (aeval fun a : t => u a y).toRingHom, (𝕜, t), n, Φ, F, n₀, fun r => ?_,
    fun y m r => Residue.aeval_le (fun a : t => sat.le a y m) r, fun y j => MvPolynomial.funext fun x => (algebraMap Cl ℂ_[ℓ]).injective ?_⟩
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    induction r using MvPolynomial.induction_on with
    | C c => simp only [aeval_C]; exact algebraMap_mem (polysIn u (𝕜, t)) (⟨c, c.2.1⟩ : 𝕜.field)
    | add _ _ a b => simp only [map_add]; exact add_mem a b
    | mul_X _ j a => simp only [map_mul, aeval_X]; exact mul_mem a (Algebra.subset_adjoin ⟨j, j.2, rfl⟩)
  have := same (.inl j) (u · y) (algebraMap Cl _ ∘ x)
  rw [Sum.elim_inl, aeval_spec, aeval_algebraMap_apply, aeval_algebraMap_apply, div_eq_iff (Nat.cast_ne_zero.2 n₀)] at this
  rw [smul_eval, map_mul, map_natCast, mul_comm]
  exact this

theorem exists_ball (ev : T → R →+* Cl) {Λ₀ : Type} [CommRing Λ₀] (v : T → Λ₀ →+* Cl) (a : ∀ r, ∃ g, ∀ y, ev y g = v y r) (b : ∀ r y, ‖v y r‖ ≤ 1) :
    ∃ (Λ : Type) (_ : CommRing Λ) (χ : T → Λ →+* Cl) (ψ : Λ₀ →+* Λ), (∀ y r, χ y (ψ r) = v y r) ∧ (∀ y r, ‖χ y r‖ ≤ 1) ∧ (∀ r, (∀ y, χ y r = 0) → r = 0) ∧
      (∀ r, ∃ g, ∀ y, ev y g = χ y r) ∧ ∀ g, (∀ y, ‖ev y g‖ ≤ 1) → ∃ r, ∀ y, χ y r = ev y g := by
  let Λ : Subring (T → Cl) := (RingHom.pi ev).range ⊓ Residue.under (Pi.evalRingHom _)
  exact ⟨Λ, inferInstance, fun y => (Pi.evalRingHom _ y).comp Λ.subtype, (RingHom.pi v).codRestrict Λ fun r => ⟨(a r).imp fun _ => _root_.funext, b r⟩, fun _ _ => rfl,
    fun y r => r.2.2 y, fun _ e => Subtype.ext (_root_.funext e), fun r => Exists.imp (fun _ => congrFun) r.2.1, fun g l => ⟨⟨RingHom.pi ev g, ⟨g, rfl⟩, l⟩, fun _ => rfl⟩⟩

omit [Fintype μ] in
theorem exists_lift {Λ : Type} [CommRing Λ] (χ : T → Λ →+* Cl) (ev : T → R →+* Cl) (f : MvPolynomial μ Λ) (h : ∀ d, ∃ g, ∀ y, ev y g = χ y (f.coeff d)) :
    ∃ g, ∀ y, map (ev y) g = map (χ y) f := by
  choose r k using h
  refine ⟨∑ d ∈ f.support, monomial d (r d), fun y => ?_⟩
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, map_monomial, k]

theorem Proper.exists_dual {e : S → κ → (μ → Cl) → Cl} (h : Proper Y u e) : ∃ s, ∀ δ > 0, ∃ K ≥ 1, ∀ (T R : Type) [CommRing R] (ev : T → R →+* Cl) (π : T → Y),
    (∀ f ∈ polysIn u s, ∃ g, ∀ y, ev y g = f (π y)) → ∀ E : κ → MvPolynomial μ R, (∀ j y, ∀ x ∈ cube μ, ‖eval x (map (ev y) (E j)) - e (π y) j x‖ ≤ 1) →
      ∀ M : ℕ, ∃ (ν : Type) (_ : Fintype ν) (q : T → ν → _) (β : ν → _), IsPoly ev q ∧ ∀ y U, (∀ x ∈ cube μ, (∀ j, ‖eval x (map (ev y) (E j))‖ ≤ δ) → x ∈ U) →
        IsDual U (fun j => map (ev y) (E j)) K ((ℓ : ℝ)⁻¹ ^ M) (q y) fun i => map (ev y) (β i) := by
  have σ := Fintype.equivOfCardEq h.card
  choose P near using fun j => fam_near (h.mem j) one_pos
  obtain ⟨Λ₀, _, v, s, n, Φ, F, n₀, mem, le, same⟩ := exists_family h.sat (fun j => (sumAlgEquiv Cl μ α).symm (P (σ j))) fun y m x k =>
    h.lt y m x ⟨k.1, σ.surjective.forall.2 fun j => le_of_near' (near _ y m x k.1) (by simpa only [AlgEquiv.apply_symm_apply] using k.2 j)⟩
  simp only [AlgEquiv.apply_symm_apply] at same
  refine ⟨s, fun δ p => ?_⟩
  obtain ⟨a, l⟩ := exists_pow_lt_of_lt_one p inv_p_lt
  have n₂ : 0 < ‖((n * ℓ ^ a : ℕ) : Cl)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (mul_ne_zero n₀ (NeZero.ne _)))
  refine ⟨ℓ ^ (F.c * Fintype.card μ) / ‖((n * ℓ ^ a : ℕ) : Cl)‖ ^ (Fintype.card μ * (F.D + 1) ^ Fintype.card μ + 1),
    (one_le_div (pow_pos n₂ _)).2 ((pow_le_one₀ n₂.le (IsUltrametricDist.norm_natCast_le_one ..)).trans (one_le_pow₀ one_lt_p.le)), fun T R _ ev π big E close M => ?_⟩
  obtain ⟨Λ, _, χ, ψ, hψ, b, inj, rg, onto⟩ := exists_ball ev (fun y => v (π y)) (fun r => big _ (mem r)) fun r y => le _ (π y).2 r
  have inv (m : ℕ) : ∃ g, ∀ y, ev y g = (m : Cl)⁻¹ := big _ (algebraMap_mem (polysIn u s) (⟨(m : Cl)⁻¹, inv_mem (natCast_mem _ m)⟩ : s.1.field))
  choose inv hi using inv
  choose lift hl using fun f : MvPolynomial μ Λ => exists_lift χ ev f fun _ => rg _
  replace same (y j) : map (χ y) (map ψ (Φ (.inl j))) = (n : Cl) • spec u (π y) (P (σ j)) := by
    rw [MvPolynomial.map_map, ← same, show (χ y).comp ψ = v (π y) from RingHom.ext (hψ y)]
  have (j : μ) : ∃ g, ∀ y, map (χ y) g = spec u (π y) (P (σ j)) - map (ev y) (E (σ j)) := by
    have k (y) : map (ev y) (C (inv n) * lift (map ψ (Φ (.inl j))) - E (σ j)) = spec u (π y) (P (σ j)) - map (ev y) (E (σ j)) := by
      rw [map_sub, map_mul, hl, same, map_C, hi, ← smul_eq_C_mul, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀)]
    simp only [← k]
    refine exists_lift ev χ _ fun d => onto _ fun y => ?_
    rw [← coeff_map, k]
    exact Small.coeff (fun x m => by simpa only [map_sub, sub_sub_sub_cancel_right] using sub_le (near (σ j) _ (π y).2 x m) (close (σ j) y x m)) d
  choose g hg using this
  obtain ⟨d, -⟩ := F.dual ψ fun q m => inj (ψ q) (fun y => by rw [hψ, m _ (π y).2]) ▸ dvd_zero _
  let _ := F.fintype
  obtain ⟨t, ⟨d⟩⟩ := perturb d g
  refine ⟨t, inferInstance, fun y i => ((ℓ : Cl) ^ (F.c * Fintype.card μ))⁻¹ • (d.map (χ y) fun _ => rfl).coord M i, fun i => lift (d.β i), fun i G => ?_, fun y U sub => ?_⟩
  · refine ⟨inv (ℓ ^ (F.c * Fintype.card μ)) * Residue.res ℓ F.D (fun j => lift (d.g j)) M (G * lift (d.p i)), fun y => ?_⟩
    rw [map_mul, hi, Residue.map_res, map_mul (map _), Nat.cast_pow]; simp only [hl]; rfl
  let O := Residue.under fun _ : Unit => .id Cl
  let τ : Λ →+* O := (χ y).codRestrict O fun r _ => b y r
  have k (f : MvPolynomial μ Λ) : map O.subtype (map τ f) = map (χ y) f := MvPolynomial.map_map ..
  have := isDual (χ := O.subtype) (·.2 ()) (d.map τ fun _ => rfl) n₀ (E := fun j => map (ev y) (E j)) σ (fun j => by
    rw [k, map_sub, same, map_mul, hg]; simp [smul_eq_C_mul, mul_sub]) (fun c l => ⟨⟨c, fun _ => l⟩, rfl⟩) (NeZero.ne (ℓ ^ a)) (U := U) (fun x m => sub x m.1 fun j => by
      have := m.2 j
      simp only [smul_eval, norm_mul, norm_inv] at this
      exact ((inv_mul_le_one₀ (norm_pos_iff.2 (NeZero.ne _))).1 this).trans (by simpa using l.le)) M
  simpa only [Dual.coord, Dual.map, k, hl] using this

end SteinbergForms.Filling.Cells.Mass
