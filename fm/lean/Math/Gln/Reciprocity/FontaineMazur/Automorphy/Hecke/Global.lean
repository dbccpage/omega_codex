import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.Local
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Oscillation
import Gln.Reciprocity.FontaineMazur.Automorphy.ReductionTheory.Height

noncomputable section

open NumberField IsDedekindDomain Matrix Filter
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Hecke

variable {K : Type} [Field K] [NumberField K] {n N : ℕ} {v w : Place K} {g h r u : G K n}

def infinite : G K n →* GL (Fin n) (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) := GeneralLinearGroup.map (RingHom.fst _ _)

theorem ext_components (e : infinite g = infinite h) (e' : ∀ v, component v g = component v h) : g = h :=
  GeneralLinearGroup.ext fun i j => Prod.ext (congrArg (·.val i j) e) (AutomorphicRepresentationsGL.ext_ev fun v => congrArg (·.val i j) (e' v))

theorem displacement_eq_zero : displacement g = 0 ↔ infinite g = 1 := by
  have : displacement g = 0 ↔ arch (g.val - 1) = 0 :=
    ⟨fun h => Matrix.ext fun i j => norm_le_zero_iff.1 ((le_archNorm _ i j).trans_eq h), fun h => by
      rw [displacement, archNorm_eq, h, ← map_zero arch, ← archNorm_eq, archNorm_zero]⟩
  rw [this, map_sub, map_one, sub_eq_zero, Units.ext_iff]; rfl

@[simp] theorem infinite_single (x : Local v n) : infinite (single v x) = 1 :=
  Eq.trans (Units.ext rfl) (map_one (infinite.comp (single v)))

@[simp] theorem component_single (x : Local v n) : component v (single v x) = x :=
  GeneralLinearGroup.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self ..

theorem component_single_ne (ne : w ≠ v) (x : Local v n) : component w (single v x) = 1 :=
  Eq.trans (GeneralLinearGroup.ext fun _ _ => (AutomorphicRepresentationsGL.ev_update_ne ne _ _).trans (AutomorphicRepresentationsGL.ev_update_ne ne _ _).symm)
    (map_one ((component w).comp (single v)))

@[simp] theorem component_dual (g : G K n) : component v (dual g) = dual (component v g) := Units.ext rfl

@[simp] theorem infinite_dual (g : G K n) : infinite (dual g) = dual (infinite g) := Units.ext rfl

theorem dual_single (x : Local v n) : dual (single v x) = single v (dual x) :=
  ext_components (by simp) fun w => by rcases eq_or_ne w v with rfl | ne <;> simp [component_single_ne, *]

theorem commute_single (hg : component v g = 1) (x : Local v n) : Commute (single v x) g :=
  ext_components (by simp) fun w => by rcases eq_or_ne w v with rfl | ne <;> simp [component_single_ne, *]

theorem single_mul (x : Local v n) (g : G K n) : single v x * g = g * single v ((component v g)⁻¹ * x * component v g) :=
  ext_components (by simp) fun w => by rcases eq_or_ne w v with rfl | ne <;> simp [component_single_ne, mul_assoc, *]

variable (v) in
theorem exists_single_mul (g : G K n) : ∃ x g', component v g' = 1 ∧ g = single v x * g' :=
  ⟨component v g, (single v (component v g))⁻¹ * g, by simp, by simp⟩

theorem eventually_component_mem (g : G K n) : ∀ᶠ v in cofinite, component v g ∈ RamanujanSelberg.KO v n := by
  have (g : G K n) : ∀ᶠ v in cofinite, SymplecticTransfer.IsIntegralMatrix₃ v (component v g).val :=
    eventually_all.2 fun i => eventually_all.2 fun j => Eventually.mono (g.val i j).2.2 fun v hv => (RamanujanSelberg.HeckeCosetSatake.nle _).2 hv
  exact ((this g).and (this g⁻¹)).mono fun _ => mem_maximalCompact_iff_integral_inv.2

theorem det_component (g : G K n) : (component v g).val.det = at_ v g.val.det := ((at_ v).map_det _).symm

theorem detOrder_eq (g : G K n) : detOrder v g = order (component v g) := by rw [order, det_component, detOrder]

open Geometry in
theorem degree_mul (g h : G K n) : degree (g * h) = degree g + degree h := by
  simp only [degree_eq_neg_logIdeleNorm_det, Units.val_mul, det_mul, logIdeleNorm_mul₃ (isUnits_det_units g) (isUnits_det_units h), neg_add]

theorem degree_one : degree (1 : G K n) = 0 := by simpa using degree_mul (1 : G K n) 1

open Geometry in
theorem degree_dual (g : G K n) : degree (dual g) = -degree g := by
  rw [degree_eq_neg_logIdeleNorm_det, val_dual, det_transpose, ← degree_eq_neg_logIdeleNorm_det, eq_neg_iff_add_eq_zero, ← degree_mul, inv_mul_cancel, degree_one]

open Geometry in
theorem degree_eq_sum (hg : infinite g = 1) {s : Finset (Place K)} (hs : ∀ v ∉ s, order (component v g) = 0) :
    degree g = ∑ v ∈ s, order (component v g) * Real.log (RamanujanSelberg.q v) := by
  have one : g.val.det.1 = 1 := 
    ((RingHom.fst (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)).map_det g.val).trans (show (infinite g).val.det = 1 by simp [hg])
  rw [degree_eq_neg_logIdeleNorm_det, neg_eq_iff_eq_neg, ← Real.exp_eq_exp, exp_logIdeleNorm (isUnits_det_units g), one,
    finprod_eq_prod_of_mulSupport_subset (s := s) _ (Function.mulSupport_subset_iff'.2 fun v hv => by
      rw [← det_component, norm_det, hs v hv]; simp)]
  simp [← det_component, norm_det, Real.exp_neg, Real.exp_sum, ← Real.log_zpow, Real.exp_log (zpow_pos (q_pos _) _)]

theorem degree_single (x : Local v n) : degree (single v x) = order x * Real.log (RamanujanSelberg.q v) := by
  simpa using degree_eq_sum (infinite_single x) (s := {v}) fun w hw => by simp [component_single_ne (by simpa using hw)]

theorem norm_natCast_eq_one_iff : ‖(N : v.adicCompletion K)‖ = 1 ↔ ¬Divides v N := by
  simpa only [map_natCast] using! FinitePlace.norm_eq_one_iff_notMem (K := K) v (N : 𝓞 K)

theorem divides_of_dvd {M : ℕ} (h : Divides v N) (d : N ∣ M) : Divides v M := Ideal.mem_of_dvd _ (Nat.cast_dvd_cast d) h

theorem divides_of_pow {c : ℕ} (h : Divides v (N ^ c)) : Divides v N :=
  v.isPrime.mem_of_pow_mem c (by simpa [Divides] using h)

variable (K n) in
def away (N : ℕ) : Subgroup (G K n) where
  carrier := {g | infinite g = 1 ∧ (∀ v, Divides v N → component v g = 1) ∧ ∀ᶠ v in cofinite, component v g = 1}
  one_mem' := by simp
  mul_mem' a b := ⟨by simp [a.1, b.1], fun v hv => by simp [a.2.1 v hv, b.2.1 v hv],
    (a.2.2.and b.2.2).mono fun v h => by simp [h]⟩
  inv_mem' a := by simpa using a

variable (K n) in
def unitsOff (N : ℕ) : Subgroup (G K n) where
  carrier := {g | ∀ v, ¬Divides v N → component v g ∈ RamanujanSelberg.KO v n}
  one_mem' := by simp
  mul_mem' a b v hv := by rw [map_mul]; exact mul_mem (a v hv) (b v hv)
  inv_mem' a v hv := by simpa using a v hv

theorem single_mem_away (hv : ¬Divides v N) (x : Local v n) : single v x ∈ away K n N :=
  ⟨by simp, fun w hw => component_single_ne (by rintro rfl; exact hv hw) x,
    (eventually_cofinite_ne v).mono fun _ h => component_single_ne h x⟩

theorem dual_mem_away (hg : g ∈ away K n N) : dual g ∈ away K n N :=
  ⟨by simp [hg.1], fun v hv => by simp [hg.2.1 v hv], hg.2.2.mono fun v h => by simp [h]⟩

theorem single_mem_unitsOff {k : Local v n} (hk : k ∈ RamanujanSelberg.KO v n) : single v k ∈ unitsOff K n N := fun w _ => by
  rcases eq_or_ne w v with rfl | ne <;> simp [component_single_ne, *]

theorem mem_unitsOff_of_hasLevel {M : ℕ} (hu : HasLevel M u) : u ∈ unitsOff K n N := fun v _ =>
  mem_maximalCompact_iff_integral_inv.2 ⟨hu.integral v, hu.inv v⟩

theorem mem_unitsOff_of_ball_pow {c : ℕ} (hu : u ∈ ball K n (N ^ c)) : u ∈ unitsOff K n N := fun v hv => by
  have {g : G K n} (h : IsIntegral (N ^ c • g.val)) : SymplecticTransfer.IsIntegralMatrix₃ v (component v g).val := fun i j => by
    have := h v i j
    rwa [Matrix.smul_apply, map_nsmul, nsmul_eq_mul, norm_mul, norm_natCast_eq_one_iff.2 (mt divides_of_pow hv), one_mul] at this
  rw [mem_maximalCompact_iff_integral_inv, ← map_inv]
  exact ⟨this hu.1.1, this hu.2.1⟩

theorem mem_unitsOff_of_ball (hu : u ∈ ball K n N) : u ∈ unitsOff K n N := mem_unitsOff_of_ball_pow (c := 1) (by simpa)

theorem hasLevel_of_away (hu : u ∈ away K n N) (hu' : u ∈ unitsOff K n N) : HasLevel N u := by
  have unit (v) : component v u ∈ RamanujanSelberg.KO v n := if hv : Divides v N then hu.2.1 v hv ▸ one_mem _ else hu' v hv
  refine ⟨fun v i j => ?_, fun v => (mem_maximalCompact_iff_integral_inv.1 (unit v)).2⟩
  by_cases hv : Divides v N
  · have : at_ v (u.val i j) = at_ v ((1 : Matrix _ _ _) i j) :=
      congrArg (·.val i j) ((hu.2.1 v hv).trans (map_one (component v)).symm)
    simp [this]
  · rw [norm_natCast_eq_one_iff.2 hv, sub_eq_add_neg]
    exact IsIntegral.add (fun v => (mem_maximalCompact_iff_integral_inv.1 (unit v)).1) IsIntegral.one.neg v i j

theorem places_induction {P : G K n → Prop} (Q : ∀ v : Place K, Local v n → Prop) (one : ∀ v, Q v 1)
    (base : ∀ g, (∀ v, Q v (component v g)) → P g)
    (step : ∀ v x g, ¬Q v x → component v g = 1 → P g → P (single v x * g))
    (hg : ∀ᶠ v in cofinite, Q v (component v g)) : P g := by
  obtain ⟨s, hs⟩ : ∃ s : Finset (Place K), ∀ v ∉ s, Q v (component v g) := ⟨(eventually_cofinite.1 hg).toFinset, by simp⟩
  clear hg
  induction s using Finset.induction generalizing g with
  | empty => exact base g (by simpa using hs)
  | insert v s _ ih =>
    by_cases hv : Q v (component v g)
    · exact ih fun w hw => if e : w = v then e ▸ hv else hs w (by simp [*])
    obtain ⟨x, g, hg, rfl⟩ := exists_single_mul v g
    refine step v x g (by simpa [hg] using hv) hg (ih fun w hw => ?_)
    rcases eq_or_ne w v with rfl | ne
    · exact hg ▸ one w
    · simpa [component_single_ne ne] using hs w (by simp [ne, hw])

theorem away_induction {P : G K n → Prop} (one : P 1)
    (step : ∀ v x g, ¬Divides v N → g ∈ away K n N → component v g = 1 → P g → P (single v x * g))
    (hg : g ∈ away K n N) : P g := by
  refine places_induction (P := fun g => g ∈ away K n N → P g) (fun _ x => x = 1) (fun _ => rfl)
    (fun g h hg => (ext_components (by simpa using hg.1) (by simpa using h) : g = 1) ▸ one) (fun v x g hx e ih hg => ?_) hg.2.2 hg
  have hv : ¬Divides v N := fun hv => hx (by simpa [e] using hg.2.1 v hv)
  rw [mul_mem_cancel_left (single_mem_away hv x)] at hg
  exact step v x g hv hg e (ih hg)

def IsSpherical (N : ℕ) (F : G K n → ℂ) : Prop := ∀ v, ¬Divides v N → ∀ k ∈ RamanujanSelberg.KO v n, ∀ g, F (g * single v k) = F g

variable {F F' : G K n → ℂ} {s t : Alg (G K n)}

theorem isSpherical_of_level (h : ∀ u, HasLevel N u → displacement u = 0 → ∀ g, F (g * u) = F g) : IsSpherical N F :=
  fun _ hv k hk => h _ (hasLevel_of_away (single_mem_away hv k) (single_mem_unitsOff hk)) (displacement_eq_zero.2 (by simp))

theorem isSpherical_of_oscillation {m : ℕ} {M : ℝ} (h : HasOscillation N m M F) (hm : 0 < m) : IsSpherical N F :=
  isSpherical_of_level fun _ => h.level hm

theorem isSpherical_degree (f : ℝ → ℂ) : IsSpherical N fun g : G K n => f (degree g) := fun v _ k hk g => by
  simp [degree_mul, degree_single, (mem_maximalCompact_iff_order_eq_zero.1 hk).2]

namespace IsSpherical

theorem of_dvd {M : ℕ} (hF : IsSpherical N F) (d : N ∣ M) : IsSpherical M F := fun v hv => hF v (mt (divides_of_dvd · d) hv)

theorem of_pow {c : ℕ} (hF : IsSpherical (N ^ c) F) : IsSpherical N F := fun v hv => hF v (mt divides_of_pow hv)

theorem comp₂ (hF : IsSpherical N F) (hF' : IsSpherical N F') (f : ℂ → ℂ → ℂ) : IsSpherical N fun g => f (F g) (F' g) :=
  fun v hv k hk g => congrArg₂ f (hF v hv k hk g) (hF' v hv k hk g)

theorem fixed (hF : IsSpherical N F) (hv : ¬Divides v N) (g : G K n) : Fixed (RamanujanSelberg.KO v n) fun y => F (g * single v y) :=
  fun k hk y => by simp only [map_mul, ← mul_assoc, hF v hv k hk]

theorem left (hF : IsSpherical N F) (x : G K n) : IsSpherical N fun g => F (x * g) := fun v hv k hk g => by
  simp only [← mul_assoc, hF v hv k hk]

theorem right (hF : IsSpherical N F) (hu : u ∈ unitsOff K n N) : IsSpherical N fun g => F (g * u) := fun v hv k hk g => by
  dsimp only
  rw [mul_assoc, single_mul, ← mul_assoc, hF v hv _ (mul_mem (mul_mem (inv_mem (hu v hv)) hk) (hu v hv))]

protected theorem dual (hF : IsSpherical N F) : IsSpherical N fun g => F (dual g) := fun v hv k hk g => by
  simp only [map_mul, dual_single, hF v hv _ (dual_mem_maximalCompact₂ hk)]

theorem transpose_eq (hF : IsSpherical N F) (hF' : IsSpherical N fun g => F g⁻¹) (hr : r ∈ away K n N) :
    F (dual r)⁻¹ = F r := by
  suffices ∃ k k' : G K n, (∀ g, F (k * g * k') = F g) ∧ (dual r)⁻¹ = k * r * k' ∧
      ∀ v, component v r = 1 → component v k = 1 ∧ component v k' = 1 by
    obtain ⟨k, k', h, e, -⟩ := this; rw [e, h]
  refine away_induction (P := fun r => ∃ k k' : G K n, (∀ g, F (k * g * k') = F g) ∧ (dual r)⁻¹ = k * r * k' ∧
      ∀ v, component v r = 1 → component v k = 1 ∧ component v k' = 1) ⟨1, 1, by simp⟩ (fun v x r hv _ one ih => ?_) hr
  rcases eq_or_ne x 1 with rfl | hx
  · simpa using ih
  obtain ⟨k, k', h, e, out⟩ := ih
  obtain ⟨l, hl, l', hl', e'⟩ := exists_dual_eq x
  have left (g) : F (single v l * g) = F g := by simpa using hF' v hv _ (inv_mem hl) g⁻¹
  refine ⟨k * single v l, k' * single v l', fun g => by rw [← mul_assoc, hF v hv _ hl', mul_assoc k, h, left], ?_, fun w hw => ?_⟩
  · rw [map_mul, _root_.mul_inv_rev, e, dual_single, ← map_inv, e']
    refine ext_components (by simp) fun w => ?_
    rcases eq_or_ne w v with rfl | ne
    · simp [one, out _ one]
    · simp [component_single_ne ne]
  · have ne : w ≠ v := by rintro rfl; simp [one, hx] at hw
    simpa [component_single_ne ne] using out w (by simpa [component_single_ne ne] using hw)

theorem transpose (hF : IsSpherical N F) (hF' : IsSpherical N F') (I : (G K n → ℂ) → ℂ)
    (inv : ∀ x y, I (fun g => F (g * x * y) * F' (g * x)) = I fun g => F (g * y) * F' g) (hr : r ∈ away K n N) :
    I (fun g => F (g * dual r) * F' g) = I fun g => F g * F' (g * r) := by
  have move (y) : I (fun g => F (g * y⁻¹) * F' g) = I fun g => F g * F' (g * y) := by simpa using (inv y y⁻¹).symm
  rw [← move]
  simpa using transpose_eq (N := N) (F := fun y => I fun g => F (g * y) * F' g)
    (fun v hv k hk y => by simp only [← mul_assoc, hF v hv k hk])
    (fun v hv k hk y => by simp only [move, ← mul_assoc, hF' v hv k hk]) (inv_mem hr)

end IsSpherical

variable (K n) in
def algebra (N : ℕ) : Subalgebra ℂ (Alg (G K n)) :=
  Algebra.adjoin ℂ {t | ∃ v, ¬Divides v N ∧ ∃ s ∈ keeping (RamanujanSelberg.KO v n), push (single v) s = t}

theorem push_mem_algebra (hv : ¬Divides v N) {s : Alg (Local v n)} (hs : s ∈ keeping (RamanujanSelberg.KO v n)) :
    push (single v) s ∈ algebra K n N := Algebra.subset_adjoin ⟨v, hv, s, hs, rfl⟩

theorem push_dual_single (s : Alg (Local v n)) : push dual (push (single v) s) = push (single v) (push dual s) := by
  induction s using induction <;> simp [dual_single, *]

theorem dual_mem_keeping {s : Alg (Local v n)} (hs : s ∈ keeping (RamanujanSelberg.KO v n)) : push dual s ∈ keeping (RamanujanSelberg.KO v n) :=
  push_mem_keeping (fun _ => dual_mem_maximalCompact₂) dual_dual hs

theorem dual_mem_algebra (ht : t ∈ algebra K n N) : push dual t ∈ algebra K n N := by
  refine Algebra.adjoin_le (S := (algebra K n N).comap (push dual)) ?_ ht
  rintro _ ⟨v, hv, s, hs, rfl⟩
  rw [SetLike.mem_coe, Subalgebra.mem_comap, push_dual_single]
  exact push_mem_algebra hv (dual_mem_keeping hs)

theorem act_dual (t : Alg (G K n)) (F : G K n → ℂ) (g : G K n) : act (push dual t) F g = act t (fun y => F (dual y)) (dual g) := by
  simpa using act_push_apply dual t F (dual g)

theorem heckeAt_eq (x : Local v n) (F : G K n → ℂ) : heckeAt v x F = act (push (single v) (doubleCoset x)) F := by
  ext g
  rw [heckeAt, finsum_mem_eq_finite_toFinset_sum _ (finite_orbit' x)]
  simp [doubleCoset]

theorem act_right (ht : t ∈ algebra K n N) (hF : IsSpherical N F) (hu : u ∈ unitsOff K n N) (g : G K n) :
    act t F (g * u) = act t (fun y => F (y * u)) g := by
  induction ht using Algebra.adjoin_induction generalizing F u g with
  | mem t h =>
    obtain ⟨v, hv, s, hs, rfl⟩ := h
    obtain ⟨k, u, one, rfl⟩ := exists_single_mul v u
    have hk : k ∈ RamanujanSelberg.KO v n := by simpa [one] using hu v hv
    simp only [(commute_single one k).eq, ← mul_assoc, hF v hv k hk]
    rw [act_push_mul, act_push, ← one_mul k, hs _ (hF.fixed hv _) k hk]
    simp only [mul_assoc, (commute_single one _).eq]
  | algebraMap c => rw [AlgHom.commutes]; simp
  | add s t _ _ hs ht => simp [hs hF hu, ht hF hu]
  | mul s t _ _ hs ht =>
    have sph : IsSpherical N (act t F) := fun v hv k hk g => by simp only [ht hF (single_mem_unitsOff hk), hF v hv k hk]
    simp only [map_mul, Module.End.mul_apply, hs sph hu, ht hF hu]

protected theorem IsSpherical.act (hF : IsSpherical N F) (ht : t ∈ algebra K n N) : IsSpherical N (act t F) :=
  fun v hv k hk g => by simp only [act_right ht hF (single_mem_unitsOff hk), hF v hv k hk]

theorem act_comm (hs : s ∈ algebra K n N) (ht : t ∈ algebra K n N) (hF : IsSpherical N F) :
    act s (act t F) = act t (act s F) := by
  have extend {s t} (hs : s ∈ algebra K n N) (h : ∀ v, ¬Divides v N → ∀ s ∈ keeping (RamanujanSelberg.KO v n), ∀ F, IsSpherical N F →
      act (push (single v) s) (act t F) = act t (act (push (single v) s) F)) :
      ∀ F, IsSpherical N F → act s (act t F) = act t (act s F) := by
    induction hs using Algebra.adjoin_induction with
    | mem _ m => obtain ⟨v, hv, s, hs, rfl⟩ := m; exact h v hv s hs
    | algebraMap c => rw [AlgHom.commutes]; simp
    | add _ _ _ _ a b => intro F hF; simp [a F hF, b F hF]
    | mul _ _ _ m a b => intro F hF; simp only [map_mul, Module.End.mul_apply, b F hF, a _ (hF.act m)]
  refine extend hs (fun v hv s hs F hF => (extend ht (fun w _ t ht F hF => ?_) F hF).symm) F hF
  simp only [← Module.End.mul_apply, ← map_mul]
  rcases eq_or_ne w v with rfl | ne
  · ext g; simp only [← map_mul, act_push, act_comm_local ht hs (hF.fixed hv g)]
  · rw [(commute_push (fun x y => commute_single (component_single_ne ne y) x) t s).eq]

theorem oscillation_heckeAct {Y m : ℕ} {M A : ℝ} {S : Set (G K n)} (ht : t ∈ algebra K n N) (mass : HasMass S A t)
    (hF : IsSpherical N F) (osc : HasOscillation Y m M F) : HasOscillation Y m (A * M) (act t F) := by
  have le {m M F} (osc : HasOscillation Y m M F) (g) : ‖act t F g‖ ≤ A * M := mass.norm_act_le osc.nonneg fun _ _ => osc.norm_le _
  induction m generalizing M F with
  | zero => exact le osc
  | succ m ih =>
    refine ⟨le osc, fun u hu => ?_⟩
    have unit : u ∈ unitsOff K n N := mem_unitsOff_of_hasLevel hu.1
    exact (ih ((hF.right unit).comp₂ hF (· - ·)) (osc.2 u hu)).congr
      (fun g => by rw [act_fun_sub, act_right ht hF unit]) (le_of_eq (by ring))

theorem isAutomorphic_act (t : Alg (G K n)) (hF : IsAutomorphic F) : IsAutomorphic (act t F) := fun γ g => by
  simp only [act_left, hF γ]

theorem isWhittaker_act (t : Alg (G K n)) (hF : IsWhittaker F) : IsWhittaker (act t F) := fun x => act_left_of_eq t (hF x)

theorem diagonal_uniformizer_eq_torusAt (i : ℕ) : (RamanujanSelberg.blockScalarDiagonal i (SymplecticTransfer.unif v) : Local v n) = torusAt v fun a => if (a : ℕ) < i then 1 else 0 :=
  Units.ext (congrArg diagonal (funext fun a => by dsimp only; split_ifs <;> simp))

theorem _root_.FontaineMazurTheory.Automorphy.IsEigenAt.fixed {β : Fin n → ℂ} (h : IsEigenAt v β F) (g : G K n) :
    Fixed (RamanujanSelberg.KO v n) fun y => F (g * single v y) := fun k hk y => by simp only [map_mul, ← mul_assoc, h.1 k hk]

theorem _root_.FontaineMazurTheory.Automorphy.IsEigenAt.act_elementary {β : Fin n → ℂ} (h : IsEigenAt v β F) (g : G K n) (i : ℕ) :
    act (elementary v n i) (fun y => F (g * single v y)) = LocalHarmonicAnalysis.Sph.es i β • fun y => F (g * single v y) := by
  unfold elementary; split_ifs with le
  swap; simp [es_eq_zero_of_lt₂ _ (not_le.1 le)]
  ext y
  rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, ← act_push_mul, ← heckeAt_eq, ← diagonal_uniformizer_eq_torusAt, h.2 _ (unif_unif v) i le,
    Finset.esymm_map_val, ← root, mul_assoc]
  exact inv_mul_cancel_left₀ (pow_ne_zero _ (root_ne_zero v)) _

theorem _root_.FontaineMazurTheory.Automorphy.IsEigenAt.act_complete {β : Fin n → ℂ} (h : IsEigenAt v β F) (m : ℕ) :
    act (push (single v) (complete v n m)) F = PowerSeries.coeff m (eulerSeries β) • F := by
  ext g
  simp [act_push, act_complete_of_eigen (h.fixed g) (h.act_elementary g)]

end FontaineMazurTheory.Automorphy.Hecke
