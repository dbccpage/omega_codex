import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.ExtendedRobbaRings
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.FunctionBanachAlgebra
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.TateSenConditions
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.NormWittLemmas

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

local notation "⟦" x "⟧ₜ" => WittVector.teichmuller p x

open RingAux

variable {A G : Type} [NormedCommRing A] [IsDomain A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra ℂ_[p] A]
  [Group G] [MulSemiringAction G A] (𝒞 : Cover p A G)

variable {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra ℚ_[p] B]
  [MulSemiringAction (PadicAbsoluteGaloisGroup₃ p) B] (𝒬 : Periods p B)

variable {B' : Type} [NormedCommRing B'] [NormOneClass B'] [IsUltrametricDist B'] [CompleteSpace B'] [NormedAlgebra ℚ_[p] B']
  [MulSemiringAction (PadicAbsoluteGaloisGroup₃ p) B'] (𝒬' : Periods p B')

namespace Cover

def eval : Evaluation B 𝒞.W (A →ₐ[ℂ_[p]] ℂ_[p]) where
  e x := 𝒬.j.comp (WittVector.map (𝒞.evT x))
  le _ _ := 𝒬.norm_j _
  nonempty := (𝒞.exists_tiltEval_coordFlat_eq 1).nonempty

abbrev Lam : Type := (𝒞.eval 𝒬).Lam

theorem _root_.ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc.RingAux.e_def (x) (a : 𝒞.W) : (𝒞.eval 𝒬).e x a = 𝒬.j (WittVector.map (𝒞.evT x) a) := rfl

theorem _root_.ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc.RingAux.e_act {𝒞 : Cover p A G} {h : G} {x x'} (m : 𝒞.Moves h x x') (a : 𝒞.W) :
    (𝒞.eval 𝒬).e x' (WittVector.map (𝒞.tiltAction h) a) = 𝒞.gal h • (𝒞.eval 𝒬).e x a := by
  rw [e_def, e_def, 𝒬.smul_j, map_map (f' := flatMap (𝒞.gal h)) (g' := 𝒞.evT x) fun y => by rw [𝒞.tiltEval_tiltAction m, smul_flat_def]]

theorem exists_act (h : G) : ∃ F : 𝒞.Lam 𝒬 →+* 𝒞.Lam 𝒬, (∀ m, ‖F m‖ ≤ ‖m‖) ∧
    (∀ b, F (algebraMap B _ b) = algebraMap B _ (𝒞.gal h • b)) ∧
    ∀ a, F ((𝒞.eval 𝒬).w a) = (𝒞.eval 𝒬).w (WittVector.map (𝒞.tiltAction h) a) :=
  (𝒞.eval 𝒬).exists_map (𝒞.eval 𝒬) (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) B (𝒞.gal h)) (fun b => (𝒬.norm_smul _ b).le)
    (WittVector.map (𝒞.tiltAction h)) fun x' => (𝒞.exists_moves h x').imp fun _ m a => e_act 𝒬 m a

instance : MulSemiringAction G (𝒞.Lam 𝒬) where
  smul h := (𝒞.exists_act 𝒬 h).choose
  one_smul := by
    obtain ⟨le, c, w⟩ := (𝒞.exists_act 𝒬 1).choose_spec
    refine (𝒞.eval 𝒬).ext (F := (𝒞.exists_act 𝒬 1).choose) (F' := RingHom.id _) (cont le) continuous_id (fun b => ?_) fun a => ?_
    · rw [c, map_one, one_smul, RingHom.id_apply]
    · rw [w, RingHom.id_apply, map_self 𝒞.tiltAction_one]
  mul_smul g h := by
    obtain ⟨le, c, w⟩ := (𝒞.exists_act 𝒬 (g * h)).choose_spec
    obtain ⟨le₁, c₁, w₁⟩ := (𝒞.exists_act 𝒬 g).choose_spec
    obtain ⟨le₂, c₂, w₂⟩ := (𝒞.exists_act 𝒬 h).choose_spec
    refine (𝒞.eval 𝒬).ext (F := (𝒞.exists_act 𝒬 (g * h)).choose)
      (F' := (𝒞.exists_act 𝒬 g).choose.comp (𝒞.exists_act 𝒬 h).choose) (cont le)
      ((cont le₁).comp (cont le₂)) (fun b => ?_) fun a => ?_
    · rw [c, RingHom.comp_apply, c₂, c₁, map_mul, mul_smul]
    · rw [w, RingHom.comp_apply, w₂, w₁, map_map' (𝒞.tiltAction_mul g h)]
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

def Y (n : ℕ) : 𝒞.Lam 𝒬 := (𝒞.eval 𝒬).w ⟦rt n 𝒞.TiltCoordinate⟧ₜ
abbrev LambdaInfinity : Subring (𝒞.Lam 𝒬) := gen B (Set.range (𝒞.Y 𝒬))
abbrev Lzero : Subring (𝒞.Lam 𝒬) := gen B {𝒞.Y 𝒬 0}

variable {𝒞 𝒬}

theorem norm_act (h : G) (m : 𝒞.Lam 𝒬) : ‖h • m‖ = ‖m‖ := by
  have le : ∀ (h : G) (m : 𝒞.Lam 𝒬), ‖h • m‖ ≤ ‖m‖ := fun h => (𝒞.exists_act 𝒬 h).choose_spec.1
  refine le_antisymm (le h m) ?_
  have := le h⁻¹ (h • m)
  rwa [inv_smul_smul] at this
theorem _root_.ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc.RingAux.cont_act (h : G) : Continuous (MulSemiringAction.toRingHom G (𝒞.Lam 𝒬) h) :=
  cont fun m => (norm_act h m).le
theorem act_const (h : G) (b : B) : h • algebraMap B (𝒞.Lam 𝒬) b = algebraMap B _ (𝒞.gal h • b) := (𝒞.exists_act 𝒬 h).choose_spec.2.1 b
theorem act_w (h : G) (a : 𝒞.W) : h • (𝒞.eval 𝒬).w a = (𝒞.eval 𝒬).w (WittVector.map (𝒞.tiltAction h) a) := (𝒞.exists_act 𝒬 h).choose_spec.2.2 a
theorem act_rat (h : G) (c : ℚ_[p]) : h • algebraMap ℚ_[p] (𝒞.Lam 𝒬) c = algebraMap ℚ_[p] _ c := by
  rw [IsScalarTower.algebraMap_apply ℚ_[p] B (𝒞.Lam 𝒬), act_const, 𝒬.smul_const]
theorem _root_.ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc.RingAux.act_const_of_one {h : G} (one : 𝒞.gal h = 1) (b : B) :
    h • algebraMap B (𝒞.Lam 𝒬) b = algebraMap B _ b := by rw [act_const, one, one_smul]
theorem ev_act {h : G} {x x'} (m : 𝒞.Moves h x x') (f : 𝒞.Lam 𝒬) : (𝒞.eval 𝒬).ev x' (h • f) = 𝒞.gal h • (𝒞.eval 𝒬).ev x f := by
  refine (𝒞.eval 𝒬).ext (F := ((𝒞.eval 𝒬).ev x').toRingHom.comp (MulSemiringAction.toRingHom G _ h))
    (F' := (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) B (𝒞.gal h)).comp ((𝒞.eval 𝒬).ev x).toRingHom)
    (cont fun f => ((𝒞.eval 𝒬).norm_ev x' _).trans (norm_act h f).le)
    (cont fun f => (𝒬.norm_smul _ _).trans_le ((𝒞.eval 𝒬).norm_ev x f)) (fun b => ?_) (fun a => ?_) f
  · change (𝒞.eval 𝒬).ev x' (h • algebraMap B (𝒞.Lam 𝒬) b) = 𝒞.gal h • (𝒞.eval 𝒬).ev x (algebraMap B (𝒞.Lam 𝒬) b)
    rw [act_const, AlgHom.commutes, AlgHom.commutes]; rfl
  · change (𝒞.eval 𝒬).ev x' (h • (𝒞.eval 𝒬).w a) = 𝒞.gal h • (𝒞.eval 𝒬).ev x ((𝒞.eval 𝒬).w a)
    rw [act_w, Evaluation.ev_w, Evaluation.ev_w, e_act 𝒬 m]
theorem w_const (a : Ainf p) : (𝒞.eval 𝒬).w (WittVector.map 𝒞.cT a) = algebraMap B _ (𝒬.j a) :=
  (𝒞.eval 𝒬).w_eq_const fun x => by rw [e_def, map_map_self (𝒞.tiltEval_tiltConst x)]
theorem _root_.ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc.RingAux.norm_p_le : ‖(p : 𝒞.Lam 𝒬)‖ ≤ 𝒬.r := norm_p.trans_le 𝒬.le_r
theorem Lifts.norm_sub_le {w w' f f'} (h : 𝒞.Lifts w f) (h' : 𝒞.Lifts w' f') (near : ‖f - f'‖ ≤ 𝐪) :
    ‖(𝒞.eval 𝒬).w w - (𝒞.eval 𝒬).w w'‖ ≤ 𝒬.r := by
  obtain ⟨u, v, e⟩ := h.exists_sub h' near
  rw [← map_sub, e, map_add, map_mul, map_mul, map_natCast, w_const]
  exact RingAux.norm_add_le (norm_mul_le_left (((𝒞.eval 𝒬).norm_const _).trans_le 𝒬.norm_prime_aux) ((𝒞.eval 𝒬).norm_w _))
    (norm_mul_le_left norm_p_le ((𝒞.eval 𝒬).norm_w _))

theorem _root_.ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc.RingAux.level_teichmuller (a : 𝒞.Tilt) (n : ℕ) : ∃ N, 𝒞.IsLevel N ∧ ∀ σ ∈ N,
    ‖(σ : G) • (𝒞.eval 𝒬).w ⟦a⟧ₜ - (𝒞.eval 𝒬).w ⟦a⟧ₜ‖ ≤ 𝒬.r ^ (n + 1) := by
  obtain ⟨f, ⟨N, level, fix⟩, -, lifts⟩ := 𝒞.exists_lifted ⟦rt n a⟧ₜ
  refine ⟨N, level, fun σ mem => ?_⟩
  have near : ‖(σ : G) • f - f‖ ≤ 𝐪 := by
    rw [show (σ : G) • f = f from fix σ mem, sub_self, norm_zero]; exact TiltAux.q_pos.le
  have := norm_pow_sub (𝒞.eval 𝒬).norm_w norm_p_le 𝒬.r_lt.le ((lifts.smul σ).norm_sub_le (𝒬 := 𝒬) lifts near) n
  rwa [← map_pow (WittVector.map _), ← map_pow (WittVector.teichmuller p), root_pow₂, ← act_w] at this

theorem _root_.ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc.RingAux.level_w (n : ℕ) (a : 𝒞.W) : ∃ N, 𝒞.IsLevel N ∧ ∀ σ ∈ N,
    ‖(σ : G) • (𝒞.eval 𝒬).w a - (𝒞.eval 𝒬).w a‖ ≤ 𝒬.r ^ n := by
  induction n generalizing a with
  | zero =>
    refine ⟨⊤, 𝒞.isLevel_top, fun σ _ => ?_⟩
    rw [act_w, ← map_sub, pow_zero]
    exact (𝒞.eval 𝒬).norm_w _
  | succ n ih =>
    obtain ⟨b, e, -⟩ := exists_eq_teichmuller_add a
    obtain ⟨N, level, le⟩ := level_teichmuller (𝒬 := 𝒬) (a.coeff 0) n
    obtain ⟨N', level', le'⟩ := ih b
    refine ⟨N ⊓ N', level.inf level', fun σ mem => ?_⟩
    have hp : (σ : G) • (p : 𝒞.Lam 𝒬) = p := map_natCast (MulSemiringAction.toRingHom G (𝒞.Lam 𝒬) σ) p
    generalize a.coeff 0 = a₀ at e le
    rw [e, map_add, map_mul, map_natCast, smul_add, smul_mul', hp, add_sub_add_comm, ← mul_sub]
    refine RingAux.norm_add_le (le σ mem.1) ((norm_mul_le _ _).trans ?_)
    rw [pow_succ']
    exact mul_le_mul norm_p_le (le' σ mem.2) (norm_nonneg _) (TiltAux.q_pos.le.trans 𝒬.le_r)

theorem _root_.ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc.RingAux.level_sum {ι : Type} (S : Finset ι) (m : ι → 𝒞.Lam 𝒬) {η : ℝ} (pos : 0 ≤ η)
    (h : ∀ i, ∃ N, 𝒞.IsLevel N ∧ ∀ σ ∈ N, ‖(σ : G) • m i - m i‖ ≤ η) :
    ∃ N, 𝒞.IsLevel N ∧ ∀ σ ∈ N, ‖(σ : G) • ∑ i ∈ S, m i - ∑ i ∈ S, m i‖ ≤ η := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨⊤, 𝒞.isLevel_top, fun σ _ => by simpa using pos⟩
  | cons i S _ ih =>
    obtain ⟨N, level, le⟩ := h i
    obtain ⟨N', level', le'⟩ := ih
    refine ⟨N ⊓ N', level.inf level', fun σ mem => ?_⟩
    rw [Finset.sum_cons, smul_add, add_sub_add_comm]
    exact RingAux.norm_add_le (le σ mem.1) (le' σ mem.2)

theorem exists_level_near (m : 𝒞.Lam 𝒬) {η : ℝ} (pos : 0 < η) : ∃ N, 𝒞.IsLevel N ∧ ∀ σ ∈ N, ‖σ • m - m‖ ≤ η := by
  have s0 : 0 < ‖m‖ + 1 := by positivity
  obtain ⟨k, b, a, hb, near⟩ := (𝒞.eval 𝒬).exists_near m (lt_add_one ‖m‖) pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos pos s0) 𝒬.r_lt
  obtain ⟨N, level, le⟩ := level_sum Finset.univ (fun i => b i • (𝒞.eval 𝒬).w (a i)) pos.le fun i => by
    refine (level_w (𝒬 := 𝒬) n (a i)).imp fun N h => ⟨h.1, fun σ mem => ?_⟩
    rw [Algebra.smul_def (b i), smul_mul', act_const_of_one σ.2.1, ← mul_sub]
    refine (norm_mul_le _ _).trans ((mul_le_mul (((𝒞.eval 𝒬).norm_const _).trans_le (hb i)) ((h.2 σ mem).trans hn.le)
      (norm_nonneg _) s0.le).trans_eq ?_)
    exact mul_div_cancel₀ _ s0.ne'
  refine ⟨N, level, fun σ mem => ?_⟩
  have le' := le σ mem
  generalize ∑ i, b i • (𝒞.eval 𝒬).w (a i) = m' at near le'
  have e : σ • m - m = (σ : G) • (m - m') + ((σ : G) • m' - m') + -(m - m') := by
    rw [smul_sub, Subgroup.smul_def]; ring
  rw [e]
  exact RingAux.norm_add_le (RingAux.norm_add_le ((norm_act _ _).trans_le near) le') ((norm_neg _).trans_le near)
theorem Y_pow (n : ℕ) : 𝒞.Y 𝒬 (n + 1) ^ p = 𝒞.Y 𝒬 n := by
  rw [Y, Y, ← map_pow, ← map_pow, root_succ_pow₃]
theorem act_Y (h : G) (n : ℕ) : h • 𝒞.Y 𝒬 n = 𝒬.j ⟦rt n (epsPow (𝒞.kummerCocycle₅ h))⟧ₜ • 𝒞.Y 𝒬 n := by
  rw [Y, act_w, WittVector.map_teichmuller, map_root₂, tiltAction_coordFlat, map_mul, map_mul, map_mul, ← map_root₂ 𝒞.cT,
    ← WittVector.map_teichmuller p 𝒞.cT, w_const, Algebra.smul_def]
theorem ev_Y (x) (n : ℕ) : (𝒞.eval 𝒬).ev x (𝒞.Y 𝒬 n) = 𝒬.j ⟦rt n (𝒞.evT x 𝒞.TiltCoordinate)⟧ₜ := by
  rw [Y, Evaluation.ev_w, e_def, WittVector.map_teichmuller, map_root₂]
theorem ortho_Y (n : ℕ) : Ortho B (𝒞.Y 𝒬 n) := by
  refine ⟨(𝒞.eval 𝒬).norm_w _, fun P i => 𝒬.norm_coeff_le P (fun z => ?_) i⟩
  obtain ⟨x, hx⟩ := 𝒞.exists_tiltEval_coordFlat_eq (z ^ p ^ n)
  have := (𝒞.eval 𝒬).norm_ev x (Polynomial.aeval (𝒞.Y 𝒬 n) P)
  rwa [← Polynomial.aeval_algHom_apply, ev_Y, hx, map_pow (rt n), root_pow₂, Polynomial.coe_aeval_eq_eval] at this
theorem act_eq_of_mem {m : 𝒞.Lam 𝒬} (mem : m ∈ 𝒞.LambdaInfinity 𝒬) (σ : 𝒞.H) : σ • m = m := by
  obtain ⟨one, zero⟩ := 𝒞.mem_H.1 σ.2
  refine map_eq_of_mem_gen (cont_act (σ : G)) (act_const_of_one one) ?_ mem
  rintro _ ⟨n, rfl⟩
  rw [MulSemiringAction.toRingHom_apply, act_Y, zero, epsPow_zero, map_one, map_one, map_one, one_smul]
theorem act_mem_Lzero (h : G) {m : 𝒞.Lam 𝒬} (mem : m ∈ 𝒞.Lzero 𝒬) : h • m ∈ 𝒞.Lzero 𝒬 := by
  rw [← MulSemiringAction.toRingHom_apply]
  exact map_mem_gen_single (cont_act h) (φ := fun b => 𝒞.gal h • b) (act_const h) (e := 𝒬.j ⟦rt 0 (epsPow (𝒞.kummerCocycle₅ h))⟧ₜ) (k := 1)
    (by rw [MulSemiringAction.toRingHom_apply, act_Y, pow_one]) mem
theorem norm_act_sub_le {σ : G} (one : 𝒞.gal σ = 1) {m : 𝒞.Lam 𝒬} (mem : m ∈ 𝒞.Lzero 𝒬) : ‖σ • m - m‖ ≤ 𝒬.r * ‖m‖ := by
  have le : ‖𝒬.j ⟦rt 0 (epsPow (𝒞.kummerCocycle₅ σ))⟧ₜ - 1‖ ≤ 𝒬.r := by
    rw [TiltAux.root_zero₅]
    simpa using 𝒬.norm_sub_one_le (nrm_epsPow_sub_one (κ := 𝒞.kummerCocycle₅ σ) (n := 0) (by rw [pow_zero]; exact PadicInt.norm_le_one _))
  exact (norm_map_sub_le (fun b => ((𝒞.eval 𝒬).norm_const b).le) (ortho_Y 0) (cont_act σ) (act_const_of_one one) (act_Y σ 0)
    (le.trans 𝒬.r_lt.le) mem).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))

variable (𝒞 𝒬) in
theorem tateSen : ∃ (γ : G) (R : 𝒞.Lam 𝒬 → 𝒞.Lam 𝒬) (c : ℝ), 𝒞.gal γ = 1 ∧
    TateSen (𝒞.LambdaInfinity 𝒬) (𝒞.Lzero 𝒬) (MulSemiringAction.toRingHom G _ γ) R c ∧
    Solvable (𝒞.LambdaInfinity 𝒬) (MulSemiringAction.toRingHom G _ γ) R := by
  obtain ⟨γ, one, kum⟩ := 𝒞.exists_gal_eq_one_and_kummerCocycle_eq 1
  obtain ⟨c, hc, inv⟩ := 𝒬.inv_eps
  obtain ⟨R, h⟩ := exists_tateSen (p := p) (fun b => ((𝒞.eval 𝒬).norm_const b).le) (Y := 𝒞.Y 𝒬) Y_pow ortho_Y
    (γ := MulSemiringAction.toRingHom G _ γ) (norm_act γ) (act_const_of_one one) (e := fun n => 𝒬.j ⟦rt n (epsF p)⟧ₜ)
    (fun n => by rw [MulSemiringAction.toRingHom_apply, act_Y, kum, epsPow_one]) hc inv
  exact ⟨γ, R, c, one, h⟩

variable (𝒞) {𝒬'} in
theorem exists_hom {k : ℕ} {φ : B →ₐ[ℚ_[p]] B'} (h : 𝒬.IsHom 𝒬' k φ) : ∃ Φ : 𝒞.Lam 𝒬 →ₐ[ℚ_[p]] 𝒞.Lam 𝒬', (∀ m, ‖Φ m‖ ≤ ‖m‖) ∧
    (∀ (g : G) m, Φ (g • m) = g • Φ m) ∧ (∀ x m, (𝒞.eval 𝒬').ev x (Φ m) = φ ((𝒞.eval 𝒬).ev x m)) ∧
    ∀ m ∈ 𝒞.Lzero 𝒬, Φ m ∈ 𝒞.Lzero 𝒬' := by
  have key : ∀ x a, (𝒞.eval 𝒬').e x (WittVector.map (iterateFrobenius 𝒞.Tilt p k) a) = φ ((𝒞.eval 𝒬).e x a) := fun x a => by
    rw [e_def, e_def, h.map_j, frobenius_iterate, map_map (f' := iterateFrobenius (Flat p) p k) (g' := 𝒞.evT x) fun y => by
      rw [iterateFrobenius_def, iterateFrobenius_def, map_pow]]
  obtain ⟨F, le, c, w⟩ := (𝒞.eval 𝒬).exists_map (𝒞.eval 𝒬') φ.toRingHom h.norm_le
    (WittVector.map (iterateFrobenius 𝒞.Tilt p k)) fun x => ⟨x, key x⟩
  replace c : ∀ b, F (algebraMap B _ b) = algebraMap B' _ (φ b) := c
  refine ⟨⟨F, fun a => (c _).trans (congrArg (algebraMap B' _) (φ.commutes a))⟩, le, fun g => ?_, fun x => ?_, fun m mem => ?_⟩
  · refine (𝒞.eval 𝒬).ext (F := F.comp (MulSemiringAction.toRingHom G _ g)) (F' := (MulSemiringAction.toRingHom G _ g).comp F)
      ((cont le).comp (cont_act g)) ((cont_act g).comp (cont le)) (fun b => ?_) fun a => ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, MulSemiringAction.toRingHom_apply, MulSemiringAction.toRingHom_apply,
        act_const, c, c, act_const, h.smul]
    · rw [RingHom.comp_apply, RingHom.comp_apply, MulSemiringAction.toRingHom_apply, MulSemiringAction.toRingHom_apply,
        act_w, w, w, act_w, map_map (f := 𝒞.tiltAction g) (f' := iterateFrobenius 𝒞.Tilt p k) (g' := 𝒞.tiltAction g) fun y => by
        rw [iterateFrobenius_def, iterateFrobenius_def, map_pow]]
  · refine (𝒞.eval 𝒬).ext (F := ((𝒞.eval 𝒬').ev x).toRingHom.comp F) (F' := φ.toRingHom.comp ((𝒞.eval 𝒬).ev x).toRingHom)
      (cont fun m => ((𝒞.eval 𝒬').norm_ev x _).trans (le m)) (cont fun m => (h.norm_le _).trans ((𝒞.eval 𝒬).norm_ev x m))
      (fun b => ?_) fun a => ?_
    · change (𝒞.eval 𝒬').ev x (F _) = φ ((𝒞.eval 𝒬).ev x _)
      rw [c, AlgHom.commutes, AlgHom.commutes]; rfl
    · change (𝒞.eval 𝒬').ev x (F _) = φ ((𝒞.eval 𝒬).ev x _)
      rw [w, Evaluation.ev_w, Evaluation.ev_w, key]
  · refine map_mem_gen_single (F := F) (cont le) c (e := 1) (k := p ^ k) ?_ mem
    rw [Y, Y, w, WittVector.map_teichmuller, iterateFrobenius_def, map_pow, map_pow, one_smul]

end Cover

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
