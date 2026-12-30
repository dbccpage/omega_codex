import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.ClassCount.KernelInvariance

noncomputable section
namespace SteinbergForms.Definite.Wang.Twisted
open Minors SteinbergForms.Unitary Building Finset Function Module Definite.Count MeasureTheory
set_option maxSynthPendingDepth 3
variable [Datum] {ι J : Type} [DecidableEq ι] [Fintype J] {e : LeafGroup → ℝ} {f : ℕ → LeafGroup → ℝ} {K : LeafGroup × LeafGroup → ℝ} {φ : Building.Form ι} {a b : ι}
  {col : ι → Submodule ℝ (LeafGroup → ℝ)} {t : J → Move}

def pull (t : ι → Move) : End ℝ (Building.Form ι) := ⟨⟨fun φ x g => φ ((room t)⁻¹ * x) (moves t g), fun _ _ => rfl⟩, fun _ _ => rfl⟩

omit [DecidableEq ι] in
theorem pull_one (p : Building.IsForm φ) (t g) : pull t φ 1 g = φ 1 (moves t g) := by simpa [pull] using congrFun (p.level (inv_mem (room_mem t _)) 1) (moves t g)

omit [DecidableEq ι] in
theorem isForm_pull (p : Building.IsForm φ) (t) : Building.IsForm (pull t φ) where
  level _ k x := funext fun g => by simpa [pull, mul_assoc] using congrFun (p.level k ((room t)⁻¹ * x)) (moves t g)
  smul δ x g := .trans (congrArg₂ φ (funext fun _ => by simp [mats_apply, Move.toSL_conj, room, mul_assoc]) (funext fun _ => Move.move_smul ..))
    (p.smul (fun c => (t c).conj (δ c)) ((room t)⁻¹ * x) (moves t g))
  continuous := funext (pull_one p t) ▸ p.continuous.comp (.piMap fun c => (t c).continuous_move)

theorem mean_pull (s t) (φ : Building.Form ι) : mean s (pull t φ) = pull t (mean s φ) := by ext; simp [pull, mean_apply, mul_assoc, -Fintype.sum_option]

def only (a : ι) (t : Move) : ι → Move := update (fun _ => .one) a t

theorem moves_only (a : ι) (t g) : moves (only a t) g = update g a (t.move (g a)) := funext fun c => by by_cases e : c = a <;> simp [moves, only, e]

def twisted (K : LeafGroup × LeafGroup → ℝ) (t : J → Move) (g : LeafGroup × LeafGroup) : ℝ := ∑ j, K ((t j).move g.1, g.2)

theorem sum_mem_columns {ψ} (p : ψ ∈ columns K) : (fun x => ∑ j, ψ ((t j).move x)) ∈ columns (twisted K t) := by
  simpa [sum_fn] using (Submodule.span_le (p := (columns (twisted K t)).comap (∑ j, .funLeft ℝ ℝ (t j).move))).2
    (Set.range_subset_iff.2 fun y => Submodule.subset_span ⟨y, by ext; simp [twisted]⟩) p

theorem columns_le (k : ∀ j, (t j).Fixes K) : columns (twisted K t) ≤ columns K := Submodule.span_le.2 <| Set.range_subset_iff.2 fun y => by
  simp only [twisted, (k _).eq, ← sum_fn]; exact sum_mem fun _ _ => (column K _).2

theorem series_twisted (ne : a ≠ b) (g) : series a b (twisted K t).curry g = ∑ j, series a b K.curry (moves (only a (t j)) g) := by
  simp only [series, curry, twisted, sum_smul, moves_only, update_self, update_of_ne ne.symm]; exact sum_comm

theorem isClass_twisted {M : Mesh (ι × Fin 2) (Fin (m + 1))} (h : IsKernel f K) (ne : a ≠ b) (fits : ∀ e, M.Fits e) (g) :
    IsClass M mats (2 * m) fun δ => series a b (twisted K t).curry (δ • g) := by
  have k (j) := isClass_moves (only a (t j)) (isClass_series (K := K.curry) ne fits (h.bump · |>.2) fun g g' => h.lim.tendsto_at (g, g')) g
  refine ⟨fun δ l => ?_, fun δ p => ?_, fun p l => ?_⟩ <;> simp only [series_twisted ne, Finset.sum_apply, ← sum_fn] <;> refine sum_mem fun j _ => ?_
  exacts [(k j).poly δ l, (k j).closed δ p, (k j).glued p l]

variable [Fintype ι]

theorem sum_mem_core {old} (ne : a ≠ b) (x : ∀ ψ ∈ old a, (fun x => ∑ j, ψ ((t j).move x)) ∈ col a) (y : ∀ ψ ∈ old b, (fun x => ∑ j, ψ ((t j).inv.move x)) ∈ col b)
    (p : φ ∈ core old {a, b}) (inv : ∀ j g g', g' a = (t j).move (g a) → g' b = (t j).move (g b) → φ 1 g' = φ 1 g) : ∑ j, pull (only a (t j)) φ ∈ core col {a, b} := by
  obtain ⟨N, iff⟩ : ∃ N : Submodule ℝ _, ∀ {φ}, φ ∈ N ↔ φ ∈ core old {a, b} ∧ ∀ j, pull (update (only a (t j)) b (t j)) φ = φ :=
    ⟨core old {a, b} ⊓ ⨅ j, (pull (update (only a (t j)) b (t j))).eqLocus .id, by simp⟩
  refine le_core (N := N.map (∑ j, pull (only a (t j)))) ?_ ?_ ⟨φ, iff.2 ⟨p, fun j => funext₂ fun x g => ?_⟩, LinearMap.sum_apply ..⟩
  · rintro _ ⟨φ, q, rfl⟩
    clear p inv
    obtain ⟨⟨p, ⟨C, le⟩, mem, const, fixed⟩, inv⟩ := (iff.1 q).imp_left isSliced
    have k (j) := isForm_pull p (only a (t j))
    have one : (∑ j, pull (only a (t j))) φ 1 = fun g => ∑ j, φ 1 (update g a ((t j).move (g a))) := by ext; simp [pull_one p, moves_only]
    refine ⟨⟨fun _ z x => by simp [(k _).level z x], by simp [(k _).smul], by have := p.continuous; rw [one]; fun_prop⟩,
      ⟨_, fun g => by rw [one]; exact norm_sum_le_of_le _ fun _ _ => le _⟩, fun c z g => ?_, fun c z g y => ?_, fun s z u x => funext fun g => ?_⟩
    · rw [one]
      obtain rfl | rfl : c = a ∨ c = b := by simpa using z
      · simpa using x _ (mem c z g)
      convert y _ (mem c z g) using 3 with u j
      conv_rhs => rw [← inv j, pull_one p]
      exact congrArg _ (funext fun d => by by_cases d = a <;> by_cases d = c <;> simp_all [moves, only, ne.symm])
    · have o : a ≠ c := fun e => z (by simp [e])
      simp only [one, update_of_ne o, ← update_comm o, const c z]
    · simp [pull, ← mul_assoc, fixed s z]
  · rintro s _ ⟨φ, p, rfl⟩
    exact ⟨mean s φ, iff.2 ⟨isModule_core.stable s φ (iff.1 p).1, fun j => by rw [← mean_pull, (iff.1 p).2]⟩, by simp [mean_pull]⟩
  obtain ⟨δ, k⟩ := exists_mats x
  replace p := (isSliced p).form
  rw [(isForm_pull p _).eq k, p.eq k, pull_one p]
  exact inv j _ _ (by simp [moves, only, ne]) (by simp [moves])

theorem twisted_mem (h : IsKernel f K) (k : ∀ j, (t j).Fixes K) (ne : a ≠ b) (x : col a = columns (twisted K t))
    (y : col b = columns (twisted (K ∘ Prod.swap) (t · |>.inv))) (p l) : (series a b (twisted K t).curry · p l) ∈ coreForms col {a, b} := by
  have B := finBasis ℝ (Minors.Forms m (ι × Fin 2))
  suffices ∀ i, (fun g => B.coord i (series a b (twisted K t).curry g p l) • B i) ∈ coreForms col {a, b} by simpa [sum_fn] using sum_mem (t := univ) fun i _ => this i
  intro i
  generalize B.coord i = μ
  let old (c) := if c = a then columns K else columns (K ∘ Prod.swap)
  obtain ⟨φ, mem, (e : φ 1 = fun g => μ (series a b K.curry g p l))⟩ := (Submodule.span_le (p := ((core old {a, b}).map (.proj 1)).comap (μ.compLeft (ι → LeafGroup)))).2
    (by rintro _ ⟨φ, p, α, rfl⟩; exact ⟨_, Submodule.smul_mem _ (μ α) p, by ext; simp [mul_comm]⟩)
    (series_mem (col := old) ⟨h, by simp, by simp⟩ ne (by simp [old]) (by simp [old, ne.symm]) p l)
  refine Submodule.subset_span ⟨_, sum_mem_core (t := t) ne (fun _ p => x ▸ sum_mem_columns (by simpa [old] using p))
    (fun _ p => y ▸ sum_mem_columns (by simpa [old, ne.symm] using p)) mem fun j _ _ u v => by simp only [e, (k j).series_eq h u v], B i, funext fun g => ?_⟩
  simp only [Finset.sum_apply, pull_one (isSliced mem).form, e, series_twisted ne, map_sum]

def HarmonicSeparatedByPoints (V : Submodule ℝ (LeafGroup → ℝ)) (μ : ℕ) : Prop :=
  ∃ s : Finset LeafGroup, #s ≤ μ ∧ ∀ ψ ∈ V, ∀ φ, IsHarmonic φ → (∀ g, φ (g, 1) = ψ (G.toGc g)) → (∀ x ∈ s, ψ x = 0) → ∀ x, ψ x = 0

open Definite.Traces (forms dot dot_comm eq_zero_of_dot) in
theorem classBound_columns_twisted {U} (Q : Turns U) (h : Approx e f K) (k : ∀ j, (t j).Fixes K) (σ : Q.ι ≃ J) (eq : ∀ i, (t (σ i)).inv.h = Full.toAddr (Q.h i)) :
    Twisted.HarmonicSeparatedByPoints (columns (twisted K t)) (finrank ℝ (Q.steinberg e)) := by
  have := h.finite; have := h.finite_steinberg; have := Submodule.finiteDimensional_of_le (columns_le k)
  have : FiniteDimensional ℝ (Q.steinberg e) := Module.Finite.map ..
  let j : columns (twisted K t) →ₗ[ℝ] forms deepToG := ⟨⟨fun ψ => ⟨_, of_columns h.1 (columns_le k ψ.2)⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let T := LinearMap.pi fun y => dot _ (j (column _ (G.toGc y))) ∘ₗ j
  have inj : Injective T := (injective_iff_map_eq_zero _).2 fun ψ z => by
    have e : dot _ (j ψ) ∘ₗ j = 0 := LinearMap.ext_on Submodule.span_span_coe_preimage <| by
      rintro ⟨_, _⟩ ⟨y, rfl⟩
      obtain ⟨y, rfl⟩ := G.toGc_surjective y
      exact (dot_comm ..).trans (congrFun z y)
    exact Subtype.ext (G.toGc_surjective.injective_comp_right (congrArg Subtype.val (eq_zero_of_dot (φ := j ψ) congr($e ψ))))
  let A := Submodule.span ℝ {ψ : columns (twisted K t) | ∃ φ, IsHarmonic φ ∧ ∀ g, φ (g, 1) = ψ.1 (G.toGc g)}
  obtain ⟨s, le, sep⟩ := exists_separating A fun x => .proj x ∘ₗ Submodule.subtype _
  refine ⟨s, (le.trans_eq (A.equivMapOfInjective T inj).finrank_eq).trans <| (Submodule.finrank_mono ?_).trans
    ((Q.steinberg e).finrank_map_le (.funLeft ℝ ℝ fun g : G => (g, 1))), fun ψ m φ p e => sep ⟨ψ, m⟩ (Submodule.subset_span ⟨φ, p, e⟩)⟩
  refine (Submodule.map_span_le ..).2 fun ψ ⟨φ, p, val⟩ => ⟨_, ⟨_, Submodule.subset_span ⟨φ, p, rfl⟩, rfl⟩, funext fun y => ?_⟩
  have split : j (column _ (G.toGc y)) = ∑ i, ⟨_, of_columns h.1 (column K (G.toGc (Twisted.shift (t i).inv.eq y))).2⟩ := by
    ext x; rw [Submodule.coe_sum, Finset.sum_apply]; exact sum_congr rfl fun i _ => by rw [← Move.move_toGc]; exact (k i).eq ..
  change _ = dot _ (j _) (j ψ)
  simp only [split, map_sum, LinearMap.sum_apply, LinearMap.funLeft_apply, Finset.sum_apply]
  refine Fintype.sum_equiv σ _ _ fun i => .trans ?_ (h.integral_eq (j ψ).2.1 (j ψ).2.2 _).symm
  replace eq := eq i
  generalize (t (σ i)).inv = u at eq
  have r : Turned' (Q.h i) (y, 1) (Twisted.shift u.eq y, u.s⁻¹) := ⟨u.d, eq ▸ (congrArg _ (mul_assoc ..)).trans (mul_inv_cancel_left ..), fun i =>
    (u.near i).imp fun c e => by rw [e, smul_mul_assoc]; exact congr(c • ($(mul_inv_cancel (u.s i))).1)⟩
  refine (r.eq (φ := fun x => ∫ g : G, e (G.toGc g) * φ (x * (g, 1))) (Classical.epsilon_spec ⟨_, r⟩) (fun γ x => by simp only [mul_assoc, p.periodic γ])
    fun g _ z x => by simp [p.level _ z x]).symm.trans ?_
  have this (g) := p.level g (mem_faceStabiliser.2 fun j k _ => Hs.normStabiliser_le_stab k (inv_mem u.mem j trivial) : u.s⁻¹ ∈ _) 1
  simp only [one_mul] at this
  simp [this, val, j]

theorem exists_coeffs {f : ι → _} {K : ι → _} {μ} (h : ∀ c, Building.IsKernel (f c) (K c)) (sub : ∀ c, col c ≤ columns (K c)) (few : ∀ c, Twisted.HarmonicSeparatedByPoints (col c) μ) :
    ∃ A : Coeffs ι, IsFaithful A ∧ FiniteDimensional ℝ A.N ∧ (∀ φ ∈ core col univ, ∃ x, A.val x = φ 1) ∧
      ∀ P : Submodule ℝ A.N, (∀ x ∈ P, ∀ j k, A.e j k x = 0) → finrank ℝ P ≤ μ ^ Fintype.card ι := by
  have mod := isModule_core (col := col) (S := univ)
  have p (φ : core col univ) := isSliced φ.2
  generalize core col univ = N at mod p ⊢
  let L (s : ι → Finset LeafGroup) : N →ₗ[ℝ] Fintype.piFinset s → ℝ := LinearMap.funLeft ℝ ℝ Subtype.val ∘ₗ .proj 1 ∘ₗ N.subtype
  have fin : FiniteDimensional ℝ N := by
    choose s e using fun c => have := (h c).finite; have := Submodule.finiteDimensional_of_le (sub c); Building.exists_points (col c)
    exact .of_injective (L s) ((injective_iff_map_eq_zero _).2 fun φ z => Subtype.ext <|
      (p φ).form.eq_zero (eq_zero_of_points (fun c g => e c _ ((p φ).mem c (mem_univ _) g)) (congrFun z)))
  refine ⟨coeffs mod p fun j => mod.isHecke (mod.exists_inner (p · |>.form) j.1 j.2) fun φ e => Subtype.ext ((p φ).form.eq_zero fun g => ?_),
    ⟨(injective_iff_map_eq_zero _).2 fun φ z => Subtype.ext ((p φ).form.eq_zero (congrFun z)), fun φ g k => ?_⟩, fin, fun φ m => ⟨⟨φ, m⟩, rfl⟩, fun P harm => ?_⟩
  · have c := (p φ).form.const j.1 g (i := j.2) fun k => congrArg Subtype.val (e k)
    rw [← update_eq_self j.1 g, c]; simpa [c] using ((h _).mean_eq (sub _ ((p φ).mem j.1 (mem_univ _) g))).2
  · simp [mean_apply, -Fintype.sum_option, (p φ).form.eq (k _)]
  choose s le sep using few
  refine (LinearMap.finrank_le_finrank_of_injective (f := L s ∘ₗ P.subtype) ((injective_iff_map_eq_zero _).2 fun ⟨φ, m⟩ z => Subtype.ext <| Subtype.ext <|
    (p φ).form.eq_zero (eq_zero_of_points (fun c g => sep c _ ((p φ).mem c (mem_univ _) g) (Building.slice c g φ.1) ?_ (slice_base c g _)) (congrFun z)))).trans
      (by simpa [-Fintype.mem_piFinset] using prod_le_pow_card univ _ _ fun c _ => le c)
  refine ⟨(p φ).form.continuous_slice c g, (p φ).form.periodic c g, fun y u k x => ?_, fun y (i, k) => funext fun x => ?_⟩
  · refine .trans (congrArg (φ.1 · _) (funext fun j => ?_)) (congrFun ((p φ).form.level (x := fun j => if j.1 = c then u j.2 else 1)
      (mem_faceStabiliser.2 fun j l _ => by split; exacts [mem_faceStabiliser.1 k _ _ trivial, one_mem _]) _) _)
    by_cases e : j.1 = c <;> simp [e]
  have e (t) := slice_mul c g φ.1 (y, x) i (wallChamber k t)
  have z := congr(Building.slice c g ($(harm φ m (c, i) (k + 1))).1 (y, x))
  simp only [Prod.mk_mul_mk, mul_one] at e
  simp only [mean_apply, step, e]
  simpa [Building.slice, mean_apply, step, -Fintype.sum_option] using z

end SteinbergForms.Definite.Wang.Twisted
