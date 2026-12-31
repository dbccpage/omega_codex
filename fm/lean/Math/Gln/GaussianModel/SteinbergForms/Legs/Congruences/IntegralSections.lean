import Gln.GaussianModel.SteinbergForms.Legs.Congruences.WeightsSchwarz
import Gln.GaussianModel.SteinbergForms.Legs.Ordinary.Defs
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Main
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.Main
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Limits

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries Filter
open scoped NNReal

variable {V ι α : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] (P : QPlace) (x : Problem V ι α) {K K' : Finset Qbar} {n m : ℕ} {c : ℝ≥0}
  {F G : V → MvPowerSeries ι Qbar} {a b : V}

def Val (c : ℝ≥0) (F : V → MvPowerSeries ι Qbar) : Prop := ∀ a, x.Λ.mkQ a ∈ tame x.Λ P.p → P.v (constantCoeff (F a)) ≤ c

def integralSections₂ (n : ℕ) : Submodule P.v.integer (V → MvPowerSeries ι Qbar) where
  carrier := {F | F ∈ x.Θ n ∧ Val P x 1 F}
  zero_mem' := ⟨zero_mem _, by simp [Val]⟩
  add_mem' f g := ⟨add_mem f.1 g.1, fun a t => P.v.map_add_le (f.2 a t) (g.2 a t)⟩
  smul_mem' r _ f := ⟨(x.Θ n).smul_mem r.1 f.1, fun a t => (P.v.map_mul r.1 _).trans_le (mul_le_one' r.2 (f.2 a t))⟩

def good (K : Finset Qbar) (n : ℕ) : Submodule ℤ (V → MvPowerSeries ι Qbar) := AddSubgroup.toIntSubmodule
  { carrier := {F | F ∈ integralSections₂ P x n ∧ IsOver K F}
    zero_mem' := ⟨zero_mem _, by simp [IsOver]⟩
    add_mem' f g := ⟨add_mem f.1 g.1, fun d => add_mem (f.2 d) (g.2 d)⟩
    neg_mem' f := ⟨neg_mem f.1, fun d => neg_mem (f.2 d)⟩ }

variable {P x}

theorem mul_mem_integralSections₂ (f : F ∈ integralSections₂ P x n) (g : G ∈ integralSections₂ P x m) : F * G ∈ integralSections₂ P x (n + m) :=
  ⟨by simpa only [Problem.Θ, add_smul] using Torus.mul_mem_Θ f.1 g.1, fun a t => by simpa using mul_le_one' (f.2 a t) (g.2 a t)⟩

theorem good_mul (f : F ∈ good P x K n) (g : G ∈ good P x K m) : F * G ∈ good P x K (n + m) :=
  ⟨mul_mem_integralSections₂ f.1 g.1, fun d => by classical rw [Pi.mul_apply, coeff_mul]; exact sum_mem fun _ _ => mul_mem (f.2 _) (g.2 _)⟩

theorem good_mul_pow (f : F ∈ good P x K n) (g : G ∈ good P x K 1) : ∀ k : ℕ, F * G ^ k ∈ good P x K (n + k)
  | 0 => by simpa
  | k + 1 => by rw [pow_succ, ← mul_assoc]; exact good_mul (n := n + k) (m := 1) (good_mul_pow f g k) g

theorem good_mono (l : K ≤ K') : good P x K n ≤ good P x K' n := fun _ f => ⟨f.1, fun d => Subfield.closure_mono (Finset.coe_subset.2 l) (f.2 d)⟩

theorem eventually_good (p : 0 < n) (f : F ∈ integralSections₂ P x n) : ∀ᶠ K in atTop, F ∈ good P x K n :=
  let ⟨K, h⟩ := Torus.overNumberField (x.ample.nsmul p) f.1 0; (eventually_ge_atTop K).mono fun _ l => good_mono l ⟨f, h⟩

theorem le_map (f : MvPowerSeries α P.ring) [Fintype α] : IsBoundedOnPolydisc P.v 1 1 (f.map P.ring.subtype) := le_one_iff.2 fun _ => P.v_le _

section Model
variable (X : Abelian.Model x.A x.Λ P)

def jet (n : ℕ) (a : V) : (V → MvPowerSeries ι Qbar) →ₗ[Qbar] MvPowerSeries ι Qbar :=
  LinearMap.mulLeft _ (X.triv (n • x.H) a) ∘ₗ X.log.pull.toLinearMap ∘ₗ .proj a

theorem jet_apply : jet X n a F = X.triv (n • x.H) a * X.log.pull (F a) := rfl

theorem jet_mul (p : 0 < n) (q : 0 < m) : jet X (n + m) a (F * G) = jet X n a F * jet X m a G := by
  simp only [jet_apply, add_smul, X.triv_add (x.ample.nsmul p) (x.ample.nsmul q), Pi.mul_apply, map_mul]; ring

theorem v_jet : P.v (constantCoeff (jet X n a F)) = P.v (constantCoeff (F a)) := by
  obtain ⟨u, e⟩ := X.triv_unit (n • x.H) a
  simp only [jet_apply, map_mul, e, P.isUnit_iff.1 u.isUnit, one_mul, Germ.constantCoeff_pull]

variable {X} in
theorem jet_rel {f} (r : X.Rel (n • x.H) f F) (t) : jet X n a F = (f ⟨x.Λ.mkQ a, t⟩).map P.ring.subtype := (r a t).symm

variable {X} in
theorem val_rel {f} (r : X.Rel (n • x.H) f F) : Val P x 1 F := fun a t => by rw [← v_jet X, jet_rel r t]; exact P.v_le _

theorem exists_mem_ints_rel (p : 0 < n) {f} (h : f ∈ X.Θ (n • x.H)) : ∃ F ∈ integralSections₂ P x n, X.Rel (n • x.H) f F :=
  let ⟨F, m, r⟩ := X.exists_generic (x.ample.nsmul p) f h; ⟨F, ⟨m, val_rel r⟩, r⟩

theorem le_jet (p : 0 < n) (f : F ∈ x.Θ n) (h : Val P x c F) (t : x.Λ.mkQ a ∈ tame x.Λ P.p) : IsBoundedOnPolydisc P.v 1 c (jet X n a F) :=
  le_one_iff.2 (X.v_coeff_le (x.ample.nsmul p) f h t)

theorem exists_frame (p : 0 < n) : ∃ (r : ℕ) (B : Fin r → V → MvPowerSeries ι Qbar), (∀ i, B i ∈ integralSections₂ P x n ∧ ∃ f ∈ X.Θ (n • x.H), X.Rel (n • x.H) f (B i)) ∧
    ∀ F ∈ x.Θ n, ∃ l : Fin r → Qbar, ∑ i, l i • B i = F ∧ ∀ a c, x.Λ.mkQ a ∈ tame x.Λ P.p → IsBoundedOnPolydisc P.v 1 c (jet X n a F) → ∀ i, P.v (l i) ≤ c := by
  classical
  obtain ⟨r, f, b, R⟩ := X.exists_bases (x.ample.nsmul p)
  obtain ⟨k, h⟩ := X.exists_retraction x.ample
  refine ⟨r, fun i => b i, fun i => ⟨⟨(b i).2, val_rel (R i)⟩, _, (f i).2, R i⟩, fun F m => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l : Fin r → Qbar, ∑ i, l i • (b i).1 = F := ⟨b.repr ⟨F, m⟩, by simpa only [Submodule.coe_sum, Submodule.coe_smul] using congr($(b.sum_repr ⟨F, m⟩).1)⟩
  refine ⟨l, rfl, fun a c t le i => ?_⟩
  obtain ⟨ρ, e⟩ := h n p ⟨_, t⟩
  have : Fintype {d : ι →₀ ℕ // d.degree < k * n} := ((Finsupp.finite_of_degree_le (k * n)).subset fun _ => Nat.le_of_lt).fintype
  have H (j) : ∑ d : {d : ι →₀ ℕ // d.degree < k * n}, coeff d.1 (jet X n a (b j)) * f.repr (ρ (Pi.single d 1)) i = if j = i then 1 else 0 := by
    have := e (f j)
    rw [pi_eq_sum_univ' (fun d : {d : ι →₀ ℕ // d.degree < k * n} => coeff d.1 _), map_sum] at this
    simpa [jet_rel (R j) t, Finsupp.single_apply, apply_ite Subtype.val] using congr((f.repr $this i).1)
  have : ∑ d : {d : ι →₀ ℕ // d.degree < k * n}, coeff d.1 (jet X n a (∑ j, l j • (b j).1)) * f.repr (ρ (Pi.single d 1)) i = l i := by
    simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]; simp [← Finset.mul_sum, H]
  exact this ▸ P.v.map_sum_le fun d _ => (map_mul ..).trans_le ((mul_le_of_le_one_right' (P.v_le _)).trans (le.coeff_le _))

theorem val_sum {J} [Fintype J] {B : J → V → MvPowerSeries ι Qbar} {l : J → Qbar} (h : ∀ j, Val P x 1 (B j)) (k : ∀ j, P.v (l j) ≤ c) : Val P x c (∑ j, l j • B j) :=
  fun a t => by rw [Finset.sum_apply, map_sum]; exact P.v.map_sum_le fun j _ => by simpa using mul_le_mul' (k j) (h j a t)

theorem sum_smul_mem_integralSections {J} [Fintype J] {B : J → V → MvPowerSeries ι Qbar} {l : J → Qbar} (h : ∀ j, B j ∈ integralSections₂ P x n) (k : ∀ j, P.v (l j) ≤ 1) : ∑ j, l j • B j ∈ integralSections₂ P x n :=
  sum_mem fun j _ => (integralSections₂ P x n).smul_mem ⟨_, k j⟩ (h j)

theorem val_of_le (p : 0 < n) (f : F ∈ x.Θ n) (t : x.Λ.mkQ a ∈ tame x.Λ P.p) (h : IsBoundedOnPolydisc P.v 1 c (jet X n a F)) : Val P x c F := by
  obtain ⟨r, B, m, H⟩ := exists_frame X p
  obtain ⟨l, rfl, k⟩ := H F f
  exact val_sum (fun j => (m j).1.2) (k a c t h)

theorem jet_congr (p : 0 < n) (f : F ∈ x.Θ n) (t : x.Λ.mkQ a ∈ tame x.Λ P.p) (e : x.Λ.mkQ a = x.Λ.mkQ b) : jet X n a F = jet X n b F := by
  obtain ⟨r, B, m, H⟩ := exists_frame X p
  obtain ⟨l, rfl, -⟩ := H F f
  choose _ f _ R using m
  simp only [map_sum, map_smul, jet_rel (R _) t, jet_rel (R _) (e ▸ t), e]

theorem eq_of_jet (p : 0 < n) (f : F ∈ x.Θ n) (g : G ∈ x.Θ n) (e : jet X n 0 F = jet X n 0 G) : F = G := by
  obtain ⟨r, B, -, H⟩ := exists_frame X p
  obtain ⟨l, s, k⟩ := H _ (sub_mem f g)
  have : ∀ i, l i = 0 := by simpa using k 0 0 (by simp) (by simpa [e] using IsBoundedOnPolydisc.zero)
  simpa [this, sub_eq_zero] using s.symm

theorem exists_span (p : 0 < n) : ∃ (r : ℕ) (B : Fin r → V → MvPowerSeries ι Qbar), .span _ (Set.range B) = integralSections₂ P x n ∧ ∀ i, ∃ f ∈ X.Θ (n • x.H), X.Rel (n • x.H) f (B i) := by
  obtain ⟨r, B, m, H⟩ := exists_frame X p
  refine ⟨r, B, le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (m i).1)) fun F f => ?_, fun i => (m i).2⟩
  obtain ⟨l, s, k⟩ := H F f.1
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => ⟨l i, k 0 1 (by simp) (le_jet X p f.1 f.2 (by simp)) i⟩, s⟩

theorem integralSections_add_le_mul (p : 0 < n) (q : 0 < m) (h : X.Θ ((n + m) • x.H) ≤ X.Θ (n • x.H) * X.Θ (m • x.H)) : integralSections₂ P x (n + m) ≤ integralSections₂ P x n * integralSections₂ P x m := by
  obtain ⟨r, B, e, H⟩ := exists_span X (Nat.add_pos_left p m)
  have t : x.Λ.mkQ 0 ∈ tame x.Λ P.p := by simp
  refine e.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))
  obtain ⟨f, k, R⟩ := H i
  obtain ⟨G, g, E⟩ : ∃ G ∈ integralSections₂ P x n * integralSections₂ P x m, jet X (n + m) 0 G = (f ⟨_, t⟩).map P.ring.subtype := by
    refine Submodule.mul_induction_on (h k) (fun f a g b => ?_) fun _ _ ⟨F, a, b⟩ ⟨G, c, d⟩ => ⟨_, add_mem a c, by rw [map_add, b, d, Pi.add_apply, map_add]⟩
    obtain ⟨F, a, r⟩ := exists_mem_ints_rel X p a
    obtain ⟨G, b, s⟩ := exists_mem_ints_rel X q b
    exact ⟨_, Submodule.mul_mem_mul a b, by rw [jet_mul X p q, jet_rel r t, jet_rel s t, Pi.mul_apply, map_mul]⟩
  exact eq_of_jet X (Nat.add_pos_left p m) (Submodule.mul_le.2 (fun _ a _ b => mul_mem_integralSections₂ a b) g).1 (e.le (Submodule.subset_span ⟨i, rfl⟩)).1 (E.trans (R 0 t)) ▸ g

include X in
theorem eventually_le_mul : ∀ᶠ n in atTop, ∀ k : ℕ, integralSections₂ P x (n + k) ≤ integralSections₂ P x n * integralSections₂ P x 1 ^ k := by
  obtain ⟨c, h⟩ := X.le_mul (fun _ : Fin 1 => x.H) fun _ => x.ample
  filter_upwards [eventually_gt_atTop c] with n l k
  induction k with
  | zero => simp
  | succ k ih =>
    grw [← add_assoc, integralSections_add_le_mul X (by omega) one_pos (by rw [succ_nsmul]; simpa only [Fin.sum_univ_one, one_smul] using h (fun _ => n + k) 0 (by omega)), ih, pow_succ, mul_assoc]

include X in
theorem integralSections_fg (p : 0 < n) : (integralSections₂ P x n).FG := let ⟨_, _, e, _⟩ := exists_span X p; e ▸ Submodule.fg_span (Set.toFinite _)

theorem span_good_mul : Submodule.span P.v.integer (good P x K n : Set (V → MvPowerSeries ι Qbar)) * .span _ (good P x K m) ≤ .span _ (good P x K (n + m)) :=
  (Submodule.span_mul_span ..).trans_le (Submodule.span_mono (Set.mul_subset_iff.2 fun _ a _ b => good_mul a b))

include X in
theorem eventually_span : ∀ᶠ K in atTop, ∀ᶠ n in atTop, integralSections₂ P x n ≤ .span _ (good P x K n) := by
  have H {n} (p : 0 < n) : ∀ᶠ K in atTop, integralSections₂ P x n ≤ .span _ (good P x K n) := by
    obtain ⟨r, B, e, -⟩ := exists_span X p
    exact (eventually_all.2 fun i => eventually_good p (e.le (Submodule.subset_span ⟨i, rfl⟩))).mono fun K h => e.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 h))
  obtain ⟨c, p, h⟩ := ((eventually_gt_atTop 0).and (eventually_le_mul X)).exists
  filter_upwards [H p, H one_pos] with K a b
  filter_upwards [eventually_ge_atTop c] with n l
  obtain ⟨k, rfl⟩ := exists_add_of_le l
  refine (h k).trans ?_
  induction k with
  | zero => simpa
  | succ k ih => grw [pow_succ, ← mul_assoc, ih le_self_add, b, span_good_mul, add_assoc]

end Model

variable [DecidableEq ι]

variable (P x) in
structure Chart where
  X : Abelian.Model x.A x.Λ P
  η : Germ ι ι Qbar
  aut : IsAut P.v η

theorem isUnit_frame (x : Problem V ι α) : IsUnit x.frame.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 x.injective)

theorem isLog {A : Torus V ι} {Λ} (X : Abelian.Model A Λ P) : IsLog P.v X.log := .of_law (X.law.map P.ring.subtype) (fun _ => le_map _) X.log_add

theorem isUnit_log {A : Torus V ι} {Λ} (X : Abelian.Model A Λ P) : IsUnit (jacobian X.log) := by convert X.isUnit_jacobian

namespace Chart
variable (C : Chart P x)

def log : Germ ι ι Qbar := (Germ.ofMatrix x.frame⁻¹).comp (C.X.log.comp C.η)

def jet (n : ℕ) (a : α) : (V → MvPowerSeries ι Qbar) →ₗ[Qbar] MvPowerSeries ι Qbar := C.η.pull.toLinearMap ∘ₗ Congr.jet C.X n (x.site a)

theorem jet_apply {a} : C.jet n a F = C.η.pull (Congr.jet C.X n (x.site a) F) := rfl

theorem jet_mul {a} (p : 0 < n) (q : 0 < m) : C.jet (n + m) a (F * G) = C.jet n a F * C.jet m a G := by simp only [jet_apply, Congr.jet_mul _ p q, map_mul]

theorem jet_mul_pow {a} (p : 0 < n) : ∀ k : ℕ, C.jet (n + k) a (F * G ^ k) = C.jet n a F * C.jet 1 a G ^ k
  | 0 => by simp
  | k + 1 => by rw [pow_succ, ← mul_assoc, ← add_assoc, C.jet_mul (by omega) one_pos, jet_mul_pow p k, pow_succ, mul_assoc]

theorem frame_log : (Germ.ofMatrix x.frame).comp C.log = C.X.log.comp C.η := by
  rw [log, ← Germ.comp_assoc, Germ.ofMatrix_comp, Matrix.mul_nonsing_inv _ (isUnit_frame x), Germ.ofMatrix_one, Germ.id_comp]

protected theorem isLog : IsLog P.v C.log := ((isLog C.X).comp C.aut).linear _

theorem isUnit : IsUnit (jacobian C.log) := isUnit_of_mul_isUnit_right (x := x.frame) (by
  have := congr(jacobian $C.frame_log)
  simp only [Germ.jacobian_comp, Germ.jacobian_ofMatrix] at this
  exact this ▸ (isUnit_log C.X).mul C.aut.isUnit)

@[simps] def comp {ψ : Germ ι ι Qbar} (h : IsAut P.v ψ) : Chart P x := ⟨C.X, C.η.comp ψ, C.aut.comp h⟩

@[simp] theorem comp_log {ψ : Germ ι ι Qbar} (h : IsAut P.v ψ) : (C.comp h).log = C.log.comp ψ := by simp only [log, comp, Germ.comp_assoc]

theorem le_jet {a} (p : 0 < n) (f : F ∈ x.Θ n) (h : Val P x c F) (t : x.Λ.mkQ (x.site a) ∈ tame x.Λ P.p) : IsBoundedOnPolydisc P.v 1 c (C.jet n a F) :=
  C.aut.maps.pull (Congr.le_jet _ p f h t)

theorem small {κ κ' ν k : ℝ} {a} (s : Schwarz P.v (P.v P.p) x.weight κ κ' C.log) (z : 0 ≤ κ) (p : 0 < n) (t : x.Λ.mkQ (x.site a) ∈ tame x.Λ P.p)
    (f : F ∈ integralSections₂ P x n) (h : ∃ G ∈ x.Θ n, x.Vanishes ν (G (x.site a)) ∧ IsDivisible P x.Λ k (F - G)) {e : ℝ} (l : e ≤ κ' * ν) (l' : e ≤ k) (k0 : 0 ≤ k) :
    IsBoundedOnPolydisc P.v (disc (P.v P.p) κ x.weight) (P.v P.p ^ e) (C.jet n a F) := by
  obtain ⟨G, g, van, d⟩ := h
  have D := C.le_jet p (sub_mem f.1 g) d t
  rw [map_sub] at D
  have E : C.jet n a G = C.η.pull (C.X.triv (n • x.H) (x.site a)) * C.log.pull ((Germ.ofMatrix x.frame).pull (G (x.site a))) := by
    rw [← Germ.comp_pull, frame_log, Germ.comp_pull, jet_apply, Congr.jet_apply, map_mul]
  have m {a b : ℝ} := NNReal.rpow_le_rpow_of_exponent_ge (y := a) (z := b) P.v_p_pos P.v_lt.le
  exact ((D.anti fun i => NNReal.rpow_le_one P.v_lt.le (mul_nonneg z (x.weight_pos i).le)).mono (m l')).of_sub
    (E ▸ (s ν _ _ (Germ.pull_eq (.ofMatrix x.frame) _ ▸ van) (E ▸ (D.mono (NNReal.rpow_le_one P.v_lt.le k0)).symm.of_sub (C.le_jet p f.1 f.2 t))).mono (m l))

theorem vanishesMod {κ ν k e : ℝ} {a} (h : Adapted x.weight C.log) (z : 0 ≤ κ) (l : IsBoundedOnPolydisc P.v (disc (P.v P.p) κ x.weight) (P.v P.p ^ e) (C.jet n a F))
    (s : k + 1 ≤ e - κ * ν) : x.VanishesMod P n a ν k F := fun μ I V => by
  obtain ⟨g, van, d⟩ := l.exists_van P.v_p_pos P.v_lt.le z ν
  obtain ⟨u, hu⟩ := (isUnit_iff_constantCoeff (φ := C.η.pull (C.X.triv (n • x.H) (x.site a))).2 (by
    obtain ⟨u, e⟩ := C.X.triv_unit (n • x.H) (x.site a)
    rw [Germ.constantCoeff_pull, e]; exact u.isUnit.map P.ring.subtype)).exists_right_inv
  obtain ⟨f, hf⟩ : ∃ f, (Germ.ofMatrix x.frame).pull f = C.log.inv.pull (u * g) :=
    ⟨(Germ.ofMatrix x.frame⁻¹).pull _, by rw [← Germ.comp_pull, Germ.ofMatrix_comp, Matrix.nonsing_inv_mul _ (isUnit_frame x), Germ.ofMatrix_one, Germ.id_pull]⟩
  have zero : μ f = 0 := V f (by have := (h.inv C.isUnit).pull (van.mul_left x.weight_pos u); rwa [← hf, Germ.pull_eq] at this)
  have E : C.η.pull (C.X.triv (n • x.H) (x.site a) * C.X.log.pull f) = g := by
    rw [map_mul, ← Germ.comp_pull, ← frame_log, Germ.comp_pull, hf, ← Germ.comp_pull, Germ.inv_comp C.isUnit, Germ.id_pull, ← mul_assoc, hu, one_mul]
  have m {a b : ℝ} := NNReal.rpow_le_rpow_of_exponent_ge (y := a) (z := b) P.v_p_pos P.v_lt.le
  obtain ⟨r, hr⟩ : ∃ r, P.v r = P.v P.p ^ (⌈k⌉ : ℝ) := ⟨P.p ^ ⌈k⌉, by simp⟩
  have r0 : 0 < P.v r := hr ▸ NNReal.rpow_pos P.v_p_pos
  have := I P.K C.X (r⁻¹ • (F (x.site a) - f)) (C.aut.le_iff.1 (by
    rw [map_smul, mul_smul_comm, map_smul, map_sub, mul_sub, map_sub, E]
    exact ((d.mono (hr ▸ m ((Int.ceil_lt_add_one k).le.trans s) : _ ≤ P.v r)).smul le_rfl).mono (by rw [map_inv₀, inv_mul_cancel₀ r0.ne']))).coeff_le
  rw [map_smul, map_sub, zero, sub_zero, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_one₀ r0, hr] at this
  exact this.trans (m (Int.le_ceil k))

end Chart
end SteinbergForms.Legs.Congr
