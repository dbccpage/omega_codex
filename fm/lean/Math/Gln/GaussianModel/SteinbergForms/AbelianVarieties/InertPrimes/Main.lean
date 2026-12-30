import Gln.GaussianModel.SteinbergForms.AbelianVarieties.InertPrimes.Isogeny
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Points.IsogenyAction
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Main

noncomputable section
namespace SteinbergForms.Abelian
open Module Function Filter Scheme Scheme.Hom NumberField MvPowerSeries
open scoped ComplexOrder
set_option linter.unusedSectionVars false

section
variable {V W ι K : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Field K] {A : Torus V ι} {B : Torus W ι} [A.Algebraic]
  [B.Algebraic] {Λ : Submodule ℤ V} {Λ' : Submodule ℤ W} [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] {P : QPlace} {X : Model A Λ P} {Y : Model B Λ' P} {s : ℕ}

theorem Germ.length_of_associated {ψ : Germ ι ι K} {a : ι → ℕ} (h : ∀ i, Associated (.X i ^ a i) (ψ i)) : ψ.length = ∏ i, a i := by
  classical
  let e (d : ∀ i, Fin (a i)) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => d i
  let f : MvPowerSeries ι K →ₗ[K] _ := .pi fun d => coeff (e d)
  have k : f.ker = ψ.ideal.restrictScalars K := le_antisymm (fun g m => by
    suffices ∀ (s : Finset ι) (g : MvPowerSeries ι K), (∀ d : ι →₀ ℕ, (∀ i ∈ s, d i < a i) → coeff d g = 0) → g ∈ ψ.ideal from
      this .univ g fun d l => by simpa [f, e] using congrFun m fun i => ⟨d i, l i (by simp)⟩
    intro s
    induction s using Finset.induction with
    | empty => exact fun g z => (MvPowerSeries.ext (ψ := 0) fun d => z d (by simp)) ▸ zero_mem _
    | insert i s _ ih =>
      intro g z
      obtain ⟨u, c⟩ : ∃ u : MvPowerSeries ι K, ∀ d, coeff d u = if d i < a i then coeff d g else 0 := ⟨fun _ => _, fun _ => rfl⟩
      exact sub_add_cancel g u ▸ add_mem (Ideal.mem_of_dvd _ ((h i).symm.dvd.trans (X_pow_dvd_iff.2 fun d l => by simp [c, l])) (Ideal.subset_span ⟨i, rfl⟩))
        (ih u fun d l => by rw [c, ite_eq_right_iff]; exact fun k => z d ((Finset.forall_mem_insert ..).2 ⟨k, l⟩))) fun g m => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
    exact sum_mem fun i _ => funext fun d => X_pow_dvd_iff.1 ((h i).dvd.mul_left _) _ (d i).2
  have := (f.quotKerEquivOfSurjective (LinearMap.funLeft_surjective_of_injective K K e fun _ _ h => funext fun i => Fin.ext congr($h i))).finrank_eq
  rw [k] at this; exact this.trans (by simp)

theorem Model.Extends.eq_of_lifts {u : A.Hom B} {ψ χ} (e : X.Extends Y u ψ) (l : X.Lifts Y u.mat χ) : ψ.germ = χ := by
  classical exact Germ.map_injective P.ring.subtype_injective (Germ.comp_cancel Y.isUnit_jacobian (e.log.trans l.symm))

theorem Model.Scalar.divide (h : X.Scalar s) (χ : X.fibre.Hom Y.fibre) {k : ℕ} {ψ : Germ ι ι P.Res} (e : χ.germ = ψ.comp (X.fibre.law.mul (P.p ^ k))) :
    ∃ φ : X.fibre.Hom Y.fibre, P.p ^ k • φ = χ ∧ φ.germ = ψ := by
  obtain ⟨j, z, σ, f, x⟩ := P.exists_fixing X.eventually_frobenius (2 * (s * (k + 1)))
  rw [mul_assoc] at f
  obtain ⟨-, π, -, -, g, fr, -⟩ := x _ f
  obtain rfl := ext_germ (g.trans ((h.mul k.add_one_pos).mul z).2.symm)
  obtain ⟨i, q⟩ := exists_add_of_le (show k ≤ s * (k + 1) * j by nlinarith [mul_pos h.1 z])
  have t (φ : X.fibre.Hom Y.fibre) (a : ℕ) : φ.comp (a • .id _) = a • φ := ext_addr (by simp)
  have e : (P.p ^ i • χ).germ = ψ.comp (.pow (P.p ^ (2 * (s * (k + 1) * j)))) := by
    rw [← g, q, pow_add, mul_nsmul', nsmul_germ _ (P.p ^ k), ← t χ, comp_germ, e, Germ.comp_assoc, Nat.cast_pow]
  obtain ⟨l, ω, c, y⟩ := fr.divide _ _ e
  rw [t] at y
  obtain ⟨a, b, c⟩ := (c.pow_right (s * (k + 1) * j)).isCoprime
  obtain ⟨φ, w⟩ : ∃ φ, P.p ^ (s * (k + 1) * j) • φ = P.p ^ i • χ := ⟨a • ω + b • P.p ^ i • χ, by linear_combination (norm := module) a • y + c • P.p ^ i • χ⟩
  refine ⟨φ, nsmul_right_injective (NeZero.ne (P.p ^ i)) (by simp only [← w, q, pow_add, mul_nsmul]), ?_⟩
  rw [← w, ← t, comp_germ, g] at e
  exact Germ.ext fun i => Germ.pow_injective _ congr($e i)

theorem Model.Scalar.vol_eq (h : X.Scalar s) {φ : X.fibre.Hom Y.fibre} {ψ : Y.fibre.Hom X.fibre} {N : ℕ} (z : 0 < N) (l : ψ.comp φ = N • .id _)
    (r : φ.comp ψ = N • .id _) {H H'} (a : A.Ample Λ H) (b : B.Ample Λ' H') (e : ∀ d : X.fibre.State, d (φ.sys H') = d (X.fibre.Θ H)) :
    A.vol Λ H = φ.deg * B.vol Λ' H' := by
  have i : φ.Isogeny := .of_comp (l ▸ isogeny_nsmul _ z) (r ▸ isogeny_nsmul _ z)
  have j : ψ.Isogeny := .of_comp (r ▸ isogeny_nsmul _ z) (l ▸ isogeny_nsmul _ z)
  have mul (a b : ℕ) (z : 0 < b) : ((a * b) • Hom.id X.fibre).deg = (a • Hom.id X.fibre).deg * (b • Hom.id X.fibre).deg := by
    rw [← (isogeny_nsmul _ z).deg_comp rfl]; congr 1; exact ext_addr fun x => by simp only [comp_addr, nsmul_addr]; exact mul_nsmul' ..
  have cop {k : ℕ} (c : k.Coprime P.p) : (k • Hom.id X.fibre).deg = k ^ (2 * Fintype.card ι) := by
    classical
    rw [deg, nsmul_germ, id_germ, Germ.comp_id, Germ.length_of_isUnit (Law.isUnit_mul_nat _ c), mul_one, ← A.finrank_eq, ← Tame.card_ker (Λ := Λ) c, nsmul_addr]; rfl
  have pow (k : ℕ) : (P.p ^ k • Hom.id X.fibre).deg = (P.p • Hom.id X.fibre).deg ^ k := by
    induction k with
    | zero => rw [pow_zero, cop (by simp)]; simp
    | succ k ih => rw [pow_succ, mul _ _ P.prime.pos, ih, pow_succ]
  have one : (P.p • Hom.id X.fibre).deg = P.p ^ (2 * Fintype.card ι) := Nat.pow_left_injective h.1.ne' <| by
    beta_reduce
    rw [← pow, deg, h.2, Germ.length_pow, nsmul_addr, (AddMonoidHom.ker_eq_bot_iff _).2 (Tame.pow_injective s), AddSubgroup.card_bot]; ring
  have all : ψ.deg * φ.deg = (N ^ 2) ^ Fintype.card ι := by
    obtain ⟨j, k, d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.ne' P.p P.prime.ne_one
    have c := (P.prime.coprime_iff_not_dvd.2 d).symm
    rw [← i.deg_comp rfl, l, mul _ _ (Tame.pos_of_coprime c), cop c, pow, one]; ring
  have := (j.degree rfl).mul_vol_le rfl (b.nsmul (pow_pos z 2)) a fun d => ((e (d.push ψ)).symm.trans <| by
    rw [← d.comp_sys, r, d.pulls (Y.fibre.pulls_nsmul b z) b, d.Θ_eq (b.nsmul (pow_pos z 2))]).le
  rw [Torus.vol_nsmul, ← Nat.cast_pow, ← all, Nat.cast_mul, mul_assoc] at this
  exact (le_of_mul_le_mul_left this (Nat.cast_pos.2 (j.degree rfl).1)).antisymm ((i.degree rfl).mul_vol_le rfl a b fun d => (e d).le)

end

variable [Datum] {s s' : Set Col} {P : QPlace} {fr : Qbar →+* Qbar}

theorem Scales.exists_real {Λ Λ' : Submodule ℤ D} [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] {X : Model (point s) Λ P} {Y : Model (point s') Λ' P} {φ : X.fibre.Hom Y.fibre} {r}
    (h : Scales φ r) : ∃ z : Col → ℂ, (∀ c, z c ≠ 0) ∧ RealPull φ (· * diagOf z) :=
  ⟨fun c => √(r c), fun c => by simp [Real.sqrt_ne_zero'.2 (h.pos c)], h.realPull fun c => by simp [(h.pos c).le]⟩

variable {X : Model (point s) order P} {Y : Model (point s') order P}

theorem Scales.exists_comp {φ : X.fibre.Hom Y.fibre} {ψ : Y.fibre.Hom X.fibre} {r r'} (a : Scales φ r) (b : Scales ψ r') :
    ∃ y ≠ 0, (ψ.comp φ).Is ((action s).act y) := by
  obtain ⟨y, -, i⟩ := X.exists_is_ofM (ψ.comp φ) fun e m => (a.linear e m).comp (b.linear e m)
  refine ⟨y, fun z => ?_, i⟩
  obtain ⟨H, dg, h⟩ := exists_ample_diag s order
  have c : Columns H := fun _ _ z => dg fun e => z (e ▸ rfl)
  obtain ⟨d, l⟩ := X.fibre.exists_state_pos (a.rational c.transfer (b.rational c h.rational)) (c.transfer.posDef (c.posDef h.1 b.pos) a.pos)
  rw [← a.pull c.transfer (b.rational c h.rational), ← b.pull c h.rational, ← d.push_comp, Is.cls (u := (action s).toHom y) i h.rational] at l
  simp [z, Torus.Hom.cls] at l

variable (f : P.Frobenius 1 fr) (cj : ∀ σ : M →+* Qbar, fr.comp σ = σ.comp (IsCMField.complexConj M : M →+* M))

include cj in
theorem normal_support {b c} (h : (power s).Normal fr X b c) (i d) (z : coeff d (X.log i) ≠ 0) : ∀ j ∈ d.support, j.1 = i.1 := by
  classical
  rw [h i, map_sum] at z
  obtain ⟨k, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  rw [map_smul, Torus.Power.series, map_sum] at z
  obtain ⟨l, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul z)
  rw [coeff_apply, typical, extend_def] at z
  split_ifs at z with a b <;> try exact (z rfl).elim
  have t (j) : turn fr j (type s l.1) = type s l.1 ∨ turn fr j (type s l.1) = (type s l.1).comp (IsCMField.complexConj M : M →+* M) := by
    induction j with
    | zero => exact .inl rfl
    | succ j ih => rw [turn, iterate_succ_apply', cj, ← turn]; exact ih.symm.imp (fun h => by ext; simp [h]) fun h => by rw [h]
  intro j m
  obtain ⟨_, rfl⟩ := id a
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset m)
  obtain e | e := t _ <;> have e := e.symm.trans b.2
  exacts [type_injective s e, (Sum.inr_ne_inl (b := j.1) (a := i.1) ((type_bijective s).1 e)).elim]

set_option maxHeartbeats 800000 in
open Classical in
include f cj in
theorem exists_basic (sep : P.Separates M) {c c'} (nx : (power s).Normal fr X (Cyclic.gen ^ ·.1) c) (ny : (power s').Normal fr Y (Cyclic.gen ^ ·.1) c')
    {φ : X.fibre.Hom Y.fibre} {ψ : Y.fibre.Hom X.fibre} {r r'} (a : Scales φ r) (b : Scales ψ r') :
    ∃ (t : (Full D)ˣ) (φ : X.fibre.Hom Y.fibre) (ψ : Y.fibre.Hom X.fibre) (N : ℕ), 0 < N ∧ (∀ x : M, Commute t.1 (Alg.of _ (ofM x))) ∧ Multiplies t.1 φ.addr ∧
      Multiplies (N • t⁻¹.1) ψ.addr ∧ RealPull φ (· * realMat t.1) ∧ ∀ i : Ix, Associated (.X i ^ if i.1 ∈ symmDiff s s' then P.p else 1) (φ.germ i) := by
  have o : Omits (∅ : Finset (GaussianFoundations.Ideles.Place F)) P.p := omits_empty
  obtain ⟨y, ny', iy⟩ := a.exists_comp b
  obtain ⟨e, basis⟩ := (Is.isogeny (u := (action s).toHom y) iy ((action s).toHom y⁻¹) (fun _ => by simp [ny']) fun _ => by simp [ny']).germ.of_comp.exists_basis rfl
  have ty (c) : type s' c = if c ∈ symmDiff s s' then (type s c).comp (IsCMField.complexConj M : M →+* M) else type s c := by
    by_cases m : c ∈ s <;> by_cases m' : c ∈ s' <;> ext <;> simp [type, Set.mem_symmDiff, m, m']
  obtain ⟨x, k, χ, g, nz, st, lift, eq, shape⟩ := (power s).exists_inert (power s') rfl rfl sep f cj
    (fun i => by show type s' i.1 = type s i.1 ∨ type s' i.1 = fr.comp (type s i.1); rw [cj, ty]; split <;> simp)
    (order_frame s P.prime) (order_frame s' P.prime) nx ny φ.isHom
    (fun i z => by
      obtain ⟨c, h⟩ := basis.2 1
      have := basis.1 (a₁ := fun k => .X i * c k) (a₂ := 0) (by simp [z])
      simp [show ∀ k, c k = 0 from fun k => (mul_eq_zero.1 (congrFun this k)).resolve_left fun h => by simpa using congrArg (coeff (.single i 1)) h] at h)
    fun u w same c l l' χ χ' p q => by
      obtain ⟨α, i⟩ := X.exists_extends X u l; obtain ⟨β, j⟩ := Y.exists_extends Y w (same ▸ l')
      obtain rfl := i.eq_of_lifts p
      obtain rfl := j.eq_of_lifts q
      exact congrArg germ ((a.linear _ (mem_linears.2 fun x a => congr($((c x).eq) a).symm)).comm i.is (same ▸ j.is))
  obtain ⟨α, ext⟩ := X.exists_extends X ((action s).toHom x) st
  obtain rfl := ext.eq_of_lifts lift
  obtain ⟨ω, div, rfl⟩ := (X.exists_scalar _ (action_pure s) f cj).choose_spec.divide (φ.comp (α.map P.res)) eq
  have lin (e) (m : e ∈ commutingEndomorphisms) : Intertwines ω.addr e e := by
    obtain ⟨j, z, h⟩ := (Is.intertwines (e := e) ext.is fun a => (mem_linears.1 m x a).symm).comp (a.linear e m)
    rw [← comp_addr, ← div, nsmul_addr] at h
    exact ⟨P.p ^ k * j, mul_pos (NeZero.pos _) z, fun a b l => by
      simpa only [map_nsmul, mul_nsmul, AddMonoidHom.nsmul_apply] using h a (P.p ^ k • b) (by rw [map_nsmul, ← l]; rfl)⟩
  obtain ⟨t₁, m₁⟩ := o.exists_multiplies fun d => lin _ (mulLeft_mem d)
  obtain ⟨t₂, m₂⟩ := o.exists_multiplies fun d => b.linear _ (mulLeft_mem d)
  obtain ⟨w, nw, prod⟩ : ∃ w : M, w ≠ 0 ∧ Agree P.p (t₁ * t₂) (Alg.of _ (ofM w)) := ⟨((P.p ^ k : ℕ) : ℚ)⁻¹ • (x * y), by simp [nz, ny', NeZero.ne],
    ((m₁.comp o m₂).agree_iff o).1 <| (Multiplies.of_iff o).2 fun a => by
      rw [map_rat_smul, mul_smul_comm, ← smul_mul_assoc, map_mul ofM, ← mul_assoc]
      refine .trans ?_ ((iy.comp ext.is) _)
      conv_lhs => rw [← Tame.nsmul_div (NeZero.pos (P.p ^ k)) a, map_nsmul, AddMonoidHom.comp_apply, map_nsmul, ← AddMonoidHom.nsmul_apply, ← nsmul_addr, div]
      rfl⟩
  obtain ⟨z, nz, real⟩ : ∃ z : Col → ℂ, (∀ c, z c ≠ 0) ∧ RealPull ω (· * diagOf z) := by
    obtain ⟨z, n, h⟩ := a.exists_real
    refine ⟨fun c => ((P.p ^ k : ℕ) : ℝ)⁻¹ • (toC (type ∅ c x) * z c), by simp [n, nz, NeZero.ne], ?_⟩
    convert (div ▸ h.comp (ext.is.realPull (d := 1) (g := ofM x) (by simp) (.id M) fun _ => (Commute.all _ x).map ofM)).of_nsmul (NeZero.pos _) using 2
    ext; simp [mats_ofM_eq ∅, diagOf]; ring
  obtain ⟨t, rt, ft⟩ := exists_patch P.p t₁ (diagOf z)
  obtain ⟨u, ru, fu⟩ := exists_patch P.p (t₂ * Alg.of _ (ofM w⁻¹)) (diagOf z⁻¹)
  have one : t * u = 1 := Addr.ext_real (by ext1; simp [rt, ru, diagOf, nz]) fun v h => by
    rw [map_mul, ft, fu]; split
    · simp
    · rw [map_mul, ← mul_assoc, ← map_mul, prod v h ‹_›]; simp only [← map_mul, mul_inv_cancel₀ nw, map_one]
  obtain ⟨t, rfl⟩ := isUnit_reducedNorm₂.1 (.of_mul_eq_one (reducedNorm₂ u) (by rw [← map_mul, one, map_one]) : IsUnit (reducedNorm₂ t))
  obtain ⟨N, ε, pos, is⟩ := X.exists_nsmul_is X ((action s).toHom w⁻¹)
  refine ⟨t, ω, ε.comp ψ, N, pos, fun x => Addr.ext_real (by ext1; simp [rt, mats_ofM_eq ∅, diagOf, mul_comm]) fun v h => ?_,
    (m₁.agree_iff o).2 fun v h n => by simp [ft, n], ((m₂.comp o ((Multiplies.of_iff (f := ε.addr) (d := N • ofM w⁻¹) o).2 fun a => by
      rw [mul_smul_comm]; exact is a)).agree_iff o).2 fun v h n => ?_, rt ▸ real, fun i => ?_⟩
  · rw [map_mul, map_mul, ft]; split
    · simp
    · simpa only [map_mul] using (m₁.agree o (lin _ (act_mem (s := s) x)) v h ‹_›).symm
  · rw [t.inv_eq_of_mul_eq_one_right one, map_nsmul, mul_smul_comm, map_nsmul, map_nsmul, fu, ite_eq_right n]
  · convert shape i using 2
    rw [← ite_not]
    refine if_congr (show _ ↔ type s' i.1 = type s i.1 from ?_) rfl rfl
    rw [ty, ite_eq_right_iff]
    exact imp_congr_right fun _ => (iff_false_intro fun e => Sum.inr_ne_inl (b := i.1) (a := i.1) ((type_bijective s).1 e)).symm

set_option maxHeartbeats 800000 in
theorem exists_inert : ∃ K, ∀ (P : QPlace) (φ), K ⊆ P.K → P.p ≠ 2 → P.Separates M → P.Frobenius 1 φ →
    (∀ σ : M →+* Qbar, φ.comp σ = σ.comp (IsCMField.complexConj M : M →+* M)) → ∀ s s', Nonempty (Inert s s' P) := by
  classical
  choose K one using fun s => (point s).exists_model order
  choose K' two using fun s s' => ((point s).prod (point s')).exists_model (order.prod order)
  refine ⟨Finset.univ.biUnion fun s : Set Col × Set Col => K s.1 ∪ K' s.1 s.2, fun P fr l odd sep f cj s s' => ?_⟩
  have l (s s') := Finset.union_subset_iff.1 (Finset.biUnion_subset.1 l (s, s') (Finset.mem_univ _))
  have o : Omits (∅ : Finset (GaussianFoundations.Ideles.Place F)) P.p := omits_empty
  choose X₀ normal using fun s => ((power s).exists_curves sep f).choose_spec.exists_model (order_frame s P.prime) (one s P (l s s).1 order leAt_refl leAt_refl)
  choose _ _ sc using fun s s' => exists_scales (X₀ s) (X₀ s') odd f cj (two s s' P (l s s').2)
  obtain ⟨t, φ₀, ψ₀, N, pos, comm, m₀, n₀, real, shape⟩ := exists_basic f cj sep (normal s) (normal s') (sc s s') (sc s' s)
  refine ⟨t, comm, fun {Λ Λ'} _ _ X Y a b c c' => ?_⟩
  obtain ⟨φ, m⟩ := Multiplies.exists_level (ψ := φ₀) (k := 1) o (by rwa [one_smul]) (by simp) X Y a b c
  have scal {s} {Λ Λ' : Submodule ℤ D} [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] {X : Model (point s) Λ P} {Y : Model (point s) Λ' P} {φ : X.fibre.Hom Y.fibre} {k : ℕ}
      (h : φ.Is (k • ·)) (y) : φ.addr (o.point Λ y) = k • o.point Λ' y := by
    rw [((Multiplies.of_iff (f := φ.addr) (d := k) o).2 fun a => (h a).trans (congrArg _ (nsmul_eq_mul' a k))).point o, map_natCast, ← nsmul_eq_mul', map_nsmul]
  have bij : Bijective φ.addr := by
    obtain ⟨g, e⟩ := Tame.exists_lift (Λ := Λ') ((o.point Λ).comp ((AddMonoidHom.mulRight t⁻¹.1).comp (Alg.of _).toAddMonoidHom)) (o.carries_iff.1 c')
    have e : Multiplies t⁻¹.1 g := o.multiplies_iff.2 e
    exact bijective_iff_has_inverse.2 ⟨g, toTame_surjective.forall.2 fun a => by rw [← o.point_of, m.point, e.point, t.mul_inv_cancel_right],
      toTame_surjective.forall.2 fun a => by rw [← o.point_of, e.point, m.point, t.inv_mul_cancel_right]⟩
  obtain ⟨k, co, u, v⟩ : ∃ k : ℕ, k.Coprime P.p ∧ (∀ a ∈ order, k • a ∈ Λ) ∧ ∀ a ∈ order, k • a ∈ Λ' :=
    let ⟨_, c, u⟩ := a.1.exists_coprime; let ⟨_, d, v⟩ := b.1.exists_coprime
    ⟨_, c.mul_left d, fun a m => mul_nsmul a .. ▸ nsmul_mem (u a m) _, fun a m => mul_nsmul' a .. ▸ nsmul_mem (v a m) _⟩
  have chart {s} {Λ : Submodule ℤ D} [Λ.IsLattice ℚ] (X : Model (point s) Λ P) (a : Standard P.p Λ) (u : ∀ a ∈ order, k • a ∈ Λ) :
      ∃ η : (X₀ s).Hom X.toScheme, (η.map P.res).Is (k • ·) ∧ X.Splits η.germ := by
    obtain ⟨η, e⟩ := (X₀ s).exists_extends X (.scalar _ k) fun a m => (Nat.cast_smul_eq_nsmul ℚ k a).symm.subst (u a m)
    have is : (η.map P.res).Is (k • ·) := fun a => (e.is a).trans (congrArg _ (Nat.cast_smul_eq_nsmul ℚ k a))
    obtain ⟨j, ι, c, i, -⟩ := X.exists_frob_zero (X₀ s) a.2 a.1
    refine ⟨η, is, by convert Model.isUnit_of_comp (ψ := ι) (co.mul_left c) (ext_tame fun a => by rw [i.comp is, nsmul_addr]; simp only [← mul_nsmul]; exact map_nsmul ..),
      fun i d z => normal_support cj (normal s) i d fun h => z ?_⟩
    rw [e.log, Germ.ofMatrix_comp_apply]; simp [Matrix.one_apply, h]
  obtain ⟨η, iη, sη⟩ := chart X a u; obtain ⟨η', iη', sη'⟩ := chart Y b v
  have sq := congrArg germ (ext_tame (φ := φ.comp (η.map P.res)) (φ' := (η'.map P.res).comp φ₀) fun a => by
    simp only [comp_addr, AddMonoidHom.comp_apply, ← o.point_of, scal iη, scal iη', map_nsmul, m.point, m₀.point])
  obtain ⟨j, κ, zj, iκ⟩ := Y.exists_nsmul_is (X₀ s') (.id _)
  have z := mul_pos (mul_pos (Tame.pos_of_coprime co) pos) zj
  obtain ⟨ψ, left, right⟩ : ∃ ψ : Y.fibre.Hom X.fibre, ψ.comp φ = (k * N * j) • .id _ ∧ φ.comp ψ = (k * N * j) • .id _ := by
    refine ⟨(η.map P.res).comp (ψ₀.comp κ), ?_, ?_⟩ <;> refine ext_tame fun a => ?_ <;>
      simp only [comp_addr, nsmul_addr, id_addr, AddMonoidHom.comp_apply, AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, ← o.point_of, scal iη, scal iκ, map_nsmul,
        m.point, n₀.point, mul_smul_comm, t.mul_inv_cancel_right, t.inv_mul_cancel_right] <;> module
  have fin := (Isogeny.of_comp (φ := φ) (left ▸ isogeny_nsmul _ z) (right ▸ isogeny_nsmul _ z)).germ
  refine ⟨φ, m, bij, fin, ?_, fun H' h col => ?_, _, _, _, sη, sη', sq, shape⟩
  · have un {η : Germ Ix Ix P.ring} (h : IsUnit (jacobian η)) : IsUnit (jacobian (η.map P.res)) := by rw [Germ.jacobian_map]; exact h.map P.res.mapMatrix
    have g := fin.comp ⟨1, (Germ.ideal_of_isUnit (un sη.1)).ge⟩
    have := congrArg Germ.length sq
    simp only [comp_germ, map_germ] at this sq
    rw [Germ.IsFinite.length_comp ⟨1, (Germ.ideal_of_isUnit (un sη.1)).ge⟩ rfl, (Germ.IsFinite.of_comp (sq.subst g)).length_comp rfl, Germ.length_of_isUnit (un sη.1),
      Germ.length_of_isUnit (un sη'.1), Germ.length_of_associated shape, mul_one, one_mul] at this
    rw [this, Fintype.prod_prod_type_right, pow_mul']
    simp only [← Set.mem_toFinset (s := symmDiff s s'), Finset.prod_ite_mem_eq, Finset.prod_const, Finset.card_fin, Set.ncard_eq_toFinset_card']
  obtain ⟨H, col, rat, pull, e⟩ := real H' col h.rational
  obtain ⟨q, w, dv⟩ := rat.exists_divisible Λ 24 (by simp)
  have e (a) : quad s (q • H) a = quad s' (q • H') (a * realMat t.1) := by simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_quad, e]
  have amp : (point s).Ample Λ (q • H) := ⟨posDef_of_quad (rat.nsmul q).1 (h.nsmul w).1 (t.isUnit.map _) e, dv⟩
  have st (d : X.fibre.State) : d (φ.sys (q • H')) = d (X.fibre.Θ (q • H)) := by
    obtain ⟨i, ι, z, is⟩ := X.exists_nsmul_is (X₀ s) (.id _)
    have := push_eq (ψ := φ₀) (k := 1) o m (by rwa [one_smul]) is h.rational d
    rw [pull, is.nsmul_cls rat] at this
    rw [d.sys_eq _ (h.nsmul w), d.Θ_eq amp, map_nsmul, map_nsmul]
    exact congrArg _ (by simpa [Torus.Hom.cls, z.ne'] using this.symm)
  refine ⟨_, q, w, amp, fun _ _ z => by rw [Matrix.smul_apply, col _ _ z, smul_zero], e, ?_, st⟩
  rw [(X.exists_scalar _ (action_pure s) f cj).choose_spec.vol_eq z left right amp (h.nsmul w) st, deg, (AddMonoidHom.ker_eq_bot_iff _).2 bij.1, AddSubgroup.card_bot, one_mul]

end SteinbergForms.Abelian
