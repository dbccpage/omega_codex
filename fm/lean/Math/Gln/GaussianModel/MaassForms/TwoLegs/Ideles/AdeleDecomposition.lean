import Gln.GaussianModel.MaassForms.TwoLegs.Ideles.InertPrime
import Gln.GaussianModel.MaassForms.Adelic.Arithmetic

noncomputable section
namespace Maass.Legs.AutomorphicFormDictionary
open GaussianFoundations Line Adelic NumberField NumberField.mixedEmbedding Matrix Filter Topology
open GaussianFoundations.Ideles (Place Idele Adele arch withArch pnorm inorm)
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] {Q : Quadratic ℓ E} {F : Type} [Field F] [NumberField F] (D : AutomorphicFormDictionary Q F)
open scoped Classical
variable {v : Place F} {d : ℕ} {x y : Adele F}

theorem exists_extend {G A B : Type} [AddCommGroup G] [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [T2Space B] [LocallyCompactSpace B] (i : G →+ A) (f : G →+ B) (d : DenseRange i) (h : Tendsto f (comap i (𝓝 0)) (𝓝 0)) :
    ∃ g : A →+ B, Continuous g ∧ ∀ x, g (i x) = f x := by
  let a := IsTopologicalAddGroup.rightUniformSpace A
  let := IsTopologicalAddGroup.rightUniformSpace B
  have : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace B := IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace B
  let := a.comap i
  have : IsUniformAddGroup G := .comap i
  have u : IsUniformInducing i := ⟨rfl⟩
  have c : UniformContinuous f := uniformContinuous_of_tendsto_zero (by rwa [u.isInducing.nhds_eq_comap, map_zero])
  obtain ⟨g, k, e⟩ : ∃ g : A → B, Continuous g ∧ ∀ x, g (i x) = f x :=
    ⟨_, (uniformContinuous_uniformly_extend u d c).continuous, uniformly_extend_of_ind u d c⟩
  exact ⟨.mk' g fun x y => d.induction_on₂ (p := fun x y => g (x + y) = g x + g y) (isClosed_eq (k.comp continuous_add) (k.fst'.add k.snd'))
    (fun x y => by simp only [← map_add, e]) x y, k, e⟩

structure Clears (d : ℕ) : Prop where
  ne_zero : d ≠ 0
  out {a} : IsIntegral ℤ (D.num a) → ∀ i, IsIntegral ℤ (d * a i)

theorem isIntegral_trace {a} (h : IsIntegral ℤ (D.num a)) : IsIntegral ℤ (2 * a 0 - Q.tr * a 1) ∧ IsIntegral ℤ (times Q a).det := by
  let f (x : F) := D.num ![D.num.symm x 0 - Q.tr * D.num.symm x 1, -D.num.symm x 1]
  have e (a) : f (D.num a) = combine ℚ (Q.tr - D.z) a := by simp only [f, LinearEquiv.symm_apply_apply]; simp [num_apply, combine]; ring
  let σ : F →+* F := .mk' ⟨⟨f, by simpa [combine] using e ![1, 0]⟩, D.num.surjective.forall₂.2 fun a b => by
    simp only [← num_mul, e]; exact combine_mul (by linear_combination D.root) a b⟩
    (D.num.surjective.forall₂.2 fun a b => by change f _ = f _ + f _; simp only [← map_add, e])
  have k : IsIntegral ℤ (f (D.num a)) := h.map σ.toIntAlgHom
  simp only [← isIntegral_algebraMap_iff (A := ℚ) (B := F), eq_ratCast]
  exact ⟨by convert h.add k using 1; rw [e]; simp [num_apply, combine]; ring, by simpa only [f, LinearEquiv.symm_apply_apply, num_conj] using h.mul k⟩

theorem exists_clears : ∃ d, D.Clears d := by
  obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le (sub_pos.2 D.imaginary).le
  refine ⟨2 * n, by have := D.imaginary; omega, fun {a} h => ?_⟩
  obtain ⟨s, t⟩ := D.isIntegral_trace h
  have e : (n : ℚ) = 4 * Q.nm - Q.tr ^ 2 := mod_cast e.symm
  have b : IsIntegral ℤ (n * a 1) := .of_pow two_pos <| by
    convert ((t.nsmul 4).sub (s.pow 2)).nsmul n using 1; simp only [det_times, nsmul_eq_mul, e]; ring
  exact Fin.forall_fin_two.2 ⟨by convert (s.nsmul n).add (b.zsmul Q.tr) using 1; simp; ring, by convert b.nsmul 2 using 1; simp; ring⟩

theorem clears_one (g : Generates Q) : D.Clears 1 := ⟨one_ne_zero, fun {a} h => by
  obtain ⟨⟨m, s⟩, n, t⟩ := (D.isIntegral_trace h).imp IsIntegrallyClosed.isIntegral_iff.1 IsIntegrallyClosed.isIntegral_iff.1
  obtain ⟨i, j, b, c⟩ := g (a 0) (a 1) m n s.symm (det_times Q a ▸ t.symm)
  simpa [Fin.forall_fin_two, b, c] using ⟨isIntegral_algebraMap (x := i), isIntegral_algebraMap (x := j)⟩⟩

variable {D} in
theorem Clears.norm_le (c : D.Clears d) {p : ℕ} [P : Fact p.Prime] {a} {r : ℚ} (n : r ≠ 0)
    (h : ∀ v : Place F, (p : 𝓞 F) ∈ v.asIdeal → ‖algebraMap F (v.adicCompletion F) (D.num a)‖ ≤ ‖(d * r : v.adicCompletion F)‖) (i) :
    ‖((a i : ℚ) : ℚ_[p])‖ ≤ ‖(r : ℚ_[p])‖ := by
  have d0 := c.ne_zero
  obtain ⟨N, z, k⟩ := Ideles.exists_nat_mul_integral (algebraMap F (Adele F) (D.num a / (d * r)))
  obtain ⟨e, m, u, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z p P.1.ne_one
  have : IsIntegral ℤ (m * (D.num a / (d * r))) := Ideles.isIntegral_iff.2 fun v => by
    obtain l | l := (Ideles.norm_nat_le v p).lt_or_eq
    · rw [map_mul, map_natCast, ← one_mul 1]
      exact norm_mul_le_of_le (Ideles.norm_nat_le v m) (by simpa using div_le_one_of_le₀ (h v (natCast_mem_iff.2 l)) (_root_.norm_nonneg _))
    · have := k v
      rw [map_mul, Ideles.ev_algebraMap] at this
      simpa [l] using this
  obtain ⟨j, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (c.out (a := (m / (d * r)) • a) (by convert this using 1; simp [Rat.smul_def]; ring) i)
  have : a i = j * r / m := by have := right_ne_zero_of_mul z; rw [← eq_intCast (algebraMap ℤ ℚ), e]; simp; field_simp
  rw [this]; push_cast
  rw [norm_div, Padic.norm_natCast_eq_one_iff.2 (P.1.coprime_iff_not_dvd.2 u), div_one, norm_mul]
  exact mul_le_of_le_one_left (_root_.norm_nonneg _) (Padic.norm_int_le_one j)

variable (ℓ) in
def toPlane : (Fin 2 → ℝ) × (Fin 2 → ℚ) →+ Plane ℓ := .mk' (fun a i => (a.1 i, algebraMap ℚ _ (a.2 i))) fun _ _ => by ext1; simp

def toAdele : (Fin 2 → ℝ) × (Fin 2 → ℚ) →+ Adele F :=
  .mk' (fun a => withArch (D.real.symm a.1) (algebraMap F _ (D.num a.2))) fun _ _ => Ideles.Adele.ext (by simp) (by simp)

@[simp] theorem toPlane_apply (a i) : toPlane ℓ a i = (a.1 i, algebraMap ℚ _ (a.2 i)) := rfl
@[simp] theorem arch_toAdele (a) : arch (D.toAdele a) = D.real.symm a.1 := Ideles.arch_withArch ..
@[simp] theorem ev_toAdele (a) : Ideles.ev v (D.toAdele a) = algebraMap F _ (D.num a.2) := rfl

theorem dense_toPlane : DenseRange (toPlane ℓ) := by
  have : DenseRange (algebraMap ℚ (Af ℓ)) := Prod.snd_surjective.denseRange.comp (denseRange_rat (ℓ := ℓ)) continuous_snd
  refine Dense.mono ?_ (DenseRange.piMap fun _ : Fin 2 => (denseRange_id (X := ℝ)).prodMap this)
  rintro _ ⟨a, rfl⟩
  exact ⟨(fun i => (a i).1, fun i => (a i).2), rfl⟩

theorem dense_toAdele : DenseRange D.toAdele := fun x => by
  refine mem_closure_iff_nhds.2 fun V h => ?_
  obtain ⟨N, n, k⟩ := Ideles.exists_small_subset ((continuous_sub_left x).tendsto' 0 x (sub_zero x) h)
  obtain ⟨a, m⟩ := Ideles.exists_add_integral (algebraMap F _ (N : F)⁻¹ * x)
  refine ⟨_, ?_, (D.real (arch x), D.num.symm (-(N * a))), rfl⟩
  rw [← sub_sub_cancel x (D.toAdele _)]
  refine k ⟨by simp, fun v => ?_⟩
  have := norm_mul_le_of_le (le_refl ‖(N : v.adicCompletion F)‖) (m v)
  rw [map_add, map_mul, Ideles.ev_algebraMap, map_inv₀, map_natCast, mul_add, mul_inv_cancel_left₀ (mod_cast n), mul_one] at this
  rwa [map_sub, ev_toAdele, LinearEquiv.apply_symm_apply, map_neg, sub_neg_eq_add, map_mul, map_natCast]

theorem exists_proj : ∃ g : Adele F →+ Plane ℓ, Continuous g ∧ ∀ a, g (D.toAdele a) = toPlane ℓ a := by
  refine exists_extend _ _ D.dense_toAdele (tendsto_pi_nhds.2 fun i => .prodMk_nhds ?_ fun V h => ?_)
  · have : Continuous fun x : Adele F => D.real (arch x) i := by fun_prop
    simpa [Function.comp_def] using (this.tendsto 0).comp (tendsto_comap (f := D.toAdele))
  obtain ⟨n, z, k⟩ := exists_box_subset h
  obtain ⟨d, c⟩ := D.exists_clears
  have z : n ≠ 0 := by rintro rfl; simp at z
  exact ⟨_, (Ideles.isOpen_multiples (mul_ne_zero c.ne_zero z)).mem_nhds (zero_mem _), fun a m =>
    k fun p => c.norm_le (r := n) (mod_cast z) (fun v _ => by simpa using m v) i⟩

def proj : Adele F →+ Plane ℓ := D.exists_proj.choose

@[fun_prop] theorem continuous_proj : Continuous D.proj := D.exists_proj.choose_spec.1
@[simp] theorem proj_toAdele (a) : D.proj (D.toAdele a) = toPlane ℓ a := D.exists_proj.choose_spec.2 a

@[simp] theorem proj_num (a) : D.proj (algebraMap F _ (D.num a)) = addr ℓ a := by
  rw [show algebraMap F _ (D.num a) = D.toAdele (fun i => a i, a) from Ideles.Adele.ext (by simp [D.real.eq_symm_apply]) fun _ => rfl, proj_toAdele]; rfl

theorem proj_one : D.proj 1 = ![1, 0] := by
  have := D.proj_num ![1, 0]
  rw [num_rat, Rat.cast_one, map_one] at this
  exact this.trans (funext (Fin.forall_fin_two.2 ⟨map_one (algebraMap ℚ _), map_zero (algebraMap ℚ _)⟩))

theorem proj_fst (x i) : (D.proj x i).1 = D.real (arch x) i :=
  D.dense_toAdele.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) (by simp)

theorem proj_mul (x y) : D.proj (x * y) = times Q (D.proj x) *ᵥ D.proj y := by
  refine D.dense_toAdele.induction_on₂ (p := fun x y => D.proj (x * y) = times Q (D.proj x) *ᵥ D.proj y)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun a b => ?_) x y
  rw [show D.toAdele a * D.toAdele b = D.toAdele (times Q a.1 *ᵥ b.1, times Q a.2 *ᵥ b.2) from
    Ideles.Adele.ext (by simp [D.real.eq_symm_apply, real_mul]) (by simp only [map_mul, ev_toAdele, num_mul, implies_true])]
  simp only [proj_toAdele, times_mulVec]
  ext i : 2 <;> fin_cases i <;> simp

theorem norm_ev_le {p : Away ℓ} (m : (p.1 : 𝓞 F) ∈ v.asIdeal) {r : ℚ} (n : r ≠ 0) :
    (∀ i, ‖ev p (D.proj x i).2‖ ≤ ‖(r : ℚ_[p])‖) → ‖Ideles.ev v x‖ ≤ ‖(r : v.adicCompletion F)‖ := by
  refine D.dense_toAdele.induction_on x (isClosed_imp ?_ (isClosed_le (by fun_prop) continuous_const)) fun a h => D.norm_num_le m (by rwa [proj_toAdele] at h)
  simp only [Set.ofPred_forall, ← mem_closedBall_zero_iff]
  exact isOpen_iInter_of_finite fun i => (IsUltrametricDist.isOpen_closedBall _ (norm_ne_zero_iff.2 (mod_cast n))).preimage (by fun_prop)

theorem finite_over {p : ℕ} (h : p ≠ 0) : {v : Place F | (p : 𝓞 F) ∈ v.asIdeal}.Finite :=
  (eventually_cofinite.1 (Ideles.eventually_norm_nat F h)).subset fun _ m => (natCast_mem_iff.1 m).ne

variable {D} in
theorem Clears.norm_proj_le (c : D.Clears d) (p : Away ℓ) {r : ℚ} (n : r ≠ 0) (i) :
    (∀ v : Place F, (p.1 : 𝓞 F) ∈ v.asIdeal → ‖Ideles.ev v x‖ ≤ ‖(d * r : v.adicCompletion F)‖) → ‖ev p (D.proj x i).2‖ ≤ ‖(r : ℚ_[p])‖ := by
  refine D.dense_toAdele.induction_on x (isClosed_imp ?_ (isClosed_le (by fun_prop) continuous_const)) fun a h => by rw [proj_toAdele]; exact c.norm_le n h i
  simp only [Set.ofPred_forall, ← mem_closedBall_zero_iff]
  exact (finite_over p.2.1.ne_zero).isOpen_biInter fun v _ =>
    (IsUltrametricDist.isOpen_closedBall _ (by simp [n, c.ne_zero])).preimage (Ideles.continuous_ev v)

theorem ev_proj_eq_zero (p : Away ℓ) : (∀ i, ev p (D.proj x i).2 = 0) ↔ ∀ v : Place F, (p.1 : 𝓞 F) ∈ v.asIdeal → Ideles.ev v x = 0 := by
  have z (n : ℕ) : (p.1 ^ n : ℚ) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  refine ⟨fun h v m => ?_, fun h i => ?_⟩ <;> by_contra k
  · obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 k) (natCast_mem_iff.1 m)
    exact l.not_ge (by simpa using D.norm_ev_le m (z n) (x := x) fun i => by rw [h, norm_zero]; positivity)
  · obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 k) (Padic.norm_p_lt_one (p := p))
    obtain ⟨d, c⟩ := D.exists_clears
    exact l.not_ge (by simpa using c.norm_proj_le p (z n) i (x := x) fun v m => by rw [h v m, norm_zero]; positivity)

theorem ev_proj_eq (p : Away ℓ) :
    (∀ i, ev p (D.proj x i).2 = ev p (D.proj y i).2) ↔ ∀ v : Place F, (p.1 : 𝓞 F) ∈ v.asIdeal → Ideles.ev v x = Ideles.ev v y := by
  simpa only [map_sub, Pi.sub_apply, Prod.snd_sub, sub_eq_zero] using D.ev_proj_eq_zero (x := x - y) p

theorem proj_eq_iff : D.proj x = D.proj y ↔ arch x = arch y ∧ ∀ v ≠ D.place, Ideles.ev v x = Ideles.ev v y := by
  refine ⟨fun h => ⟨D.real.injective (funext fun i => by simp only [← proj_fst, h]), fun v n => ?_⟩, fun ⟨a, b⟩ => ?_⟩
  · obtain ⟨p, m⟩ := D.exists_away n
    exact (D.ev_proj_eq p).1 (fun _ => by rw [h]) v m
  · exact funext fun i => Prod.ext (by simp only [proj_fst, a]) (Af.ext fun p => (D.ev_proj_eq p).2 (fun v m => b v (D.ne_place m)) i)

theorem adele_ext (h : D.proj x = D.proj y) (k : Ideles.ev D.place x = Ideles.ev D.place y) : x = y :=
  Ideles.Adele.ext (D.proj_eq_iff.1 h).1 fun v => (eq_or_ne v D.place).elim (· ▸ k) ((D.proj_eq_iff.1 h).2 v)

def away : Adele F := (1, ⟨fun v => if v = D.place then 0 else 1, .of_forall fun v => by dsimp only; split; exacts [zero_mem _, one_mem _]⟩)

@[simp] theorem ev_away : Ideles.ev D.place D.away = 0 := ite_eq_left rfl
theorem ev_away_ne (h : v ≠ D.place) : Ideles.ev v D.away = 1 := ite_eq_right h
@[simp] theorem arch_away : arch D.away = 1 := map_one (arch (K := F))
@[simp] theorem proj_away_mul (x) : D.proj (D.away * x) = D.proj x := D.proj_eq_iff.2 ⟨by simp, fun v h => by simp [D.ev_away_ne h]⟩

theorem exists_lift : ∃ g : Plane ℓ →+ Adele F, Continuous g ∧ ∀ a, g (toPlane ℓ a) = D.away * D.toAdele a := by
  refine exists_extend _ ((AddMonoidHom.mulLeft D.away).comp D.toAdele) dense_toPlane (Ideles.hasBasis_small.tendsto_right_iff.2 fun N n => ?_)
  have c : Continuous fun u : Plane ℓ => ‖D.real.symm fun i => (u i).1‖ := by fun_prop
  have k (i) : ∀ᶠ u : Plane ℓ in 𝓝 0, (u i).2 ∈ box ℓ N := ((isOpen_box (mod_cast n)).preimage (continuous_apply i).snd).mem_nhds (zero_mem (box ℓ N))
  filter_upwards [((c.tendsto 0).eventually_le_const (u := (N : ℝ)⁻¹) (by simpa [← Pi.zero_def] using n.bot_lt)).comap _, (eventually_all.2 k).comap _] with a h k
  refine ⟨by simpa using h, fun v => ?_⟩
  obtain rfl | e := eq_or_ne v D.place
  · simp
  obtain ⟨p, m⟩ := D.exists_away e
  simpa [D.ev_away_ne e] using D.norm_num_le m (a := a.2) (k · p)

def lift : Plane ℓ →+ Adele F := D.exists_lift.choose

@[fun_prop] theorem continuous_lift : Continuous D.lift := D.exists_lift.choose_spec.1
theorem lift_toPlane (a) : D.lift (toPlane ℓ a) = D.away * D.toAdele a := D.exists_lift.choose_spec.2 a

@[simp] theorem proj_lift (u) : D.proj (D.lift u) = u :=
  dense_toPlane.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [lift_toPlane])

@[simp] theorem ev_lift (u) : Ideles.ev D.place (D.lift u) = 0 :=
  dense_toPlane.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [lift_toPlane])

theorem isClosedEmbedding_lift : IsClosedEmbedding D.lift := Function.LeftInverse.isClosedEmbedding D.proj_lift D.continuous_proj D.continuous_lift

@[simp] theorem real_arch_lift (u) : D.real (arch (D.lift u)) = fun i => (u i).1 := funext fun i => by rw [← proj_fst, proj_lift]

@[simp] theorem ev_lift_realAddr (a) : Ideles.ev v (D.lift (realAddr ℓ a)) = 0 := by
  rw [show realAddr ℓ a = toPlane ℓ (a, 0) by ext1; simp, lift_toPlane]; simp

end Maass.Legs.AutomorphicFormDictionary
