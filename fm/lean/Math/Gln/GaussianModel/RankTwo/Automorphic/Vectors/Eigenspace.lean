import Gln.GaussianModel.RankTwo.Automorphic.Vectors.LieAlgebraAction
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.FundamentalDomain
import Gln.GaussianModel.RankTwo.Automorphic.Eigenforms.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Basic

noncomputable section
namespace Automorphic.Vectors
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped ContDiff Matrix.Norms.Operator Classical
variable {F : Type} [Field F] [NumberField F] (f : Eigenform F)

structure Eigen (𝔫 : Ideal (𝓞 F)) (φ : Fn F) : Prop where
  left (γ : GL (Fin 2) F) (g) : φ (rationalToAdelicGL2 γ * g) = φ g
  central (z g) : φ (diagonalGL z z * g) = f.ω z * φ g
  cuspidal (g) : constTerm φ g = 0
  right (g) {k} : k ∈ congruence 𝔫 → φ (g * k) = φ g
  hecke (v : Place F) (ϖ : (v.adicCompletion F)ˣ) : ¬v.asIdeal ∣ 𝔫 → Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) → ∀ g,
    ∑ᶠ b : 𝓞 F ⧸ v.asIdeal, φ (g * upperRightHom (adeleAt v (algebraMap (𝓞 F) _ b.out)) * diagonalGL (atFin v ϖ) 1) +
      φ (g * diagonalGL 1 (atFin v ϖ)) = √(pnorm v : ℝ) * (f.α v + f.β v) * φ g

structure IsVector (S : Finset (Place F)) (φ : Fn F) : Prop where
  smooth : Smooth φ
  level : ∃ 𝔫 ≠ ⊥, (∀ v ∉ S, v.asIdeal ∣ 𝔫 → v.asIdeal ∣ f.level) ∧ Eigen f 𝔫 φ

variable {f} {S T : Finset (Place F)} {φ φ' : Fn F} {𝔪 𝔫 : Ideal (𝓞 F)} {Ω : Set (GA F)} {h : GA F}

theorem norm_mean_le (χ : Adele F → Circle) (φ : Fn F) (g) : ‖∫ x in domain F, φ (upperRightHom x * g) * χ x‖ ≤ ‖φ‖ :=
  (norm_integral_le_of_norm_le_const (C := ‖φ‖) (.of_forall fun x => by simp [φ.norm_coe_le_norm])).trans (by rw [probReal_univ, mul_one])

theorem exists_mean {χ : Adele F → Circle} (c : Continuous χ) :
    ∃ T : Fn F →L[ℂ] Fn F, ∀ φ g, T φ g = ∫ x in domain F, φ (upperRightHom x * g) * χ x := by
  have c : Continuous fun x => (χ x : ℂ) := c.subtype_val
  have u : Continuous fun x : Adele F => upperRightHom x := by fun_prop
  have i (φ : Fn F) (g : GA F) : IntegrableOn (fun x => φ (upperRightHom x * g) * χ x) (domain F) := 
    Tate.integrableOn_domain ((φ.continuous.comp' (u.mul_const g)).mul c)
  let T (φ : Fn F) : Fn F := .ofNormedAddCommGroup _ (continuous_of_dominated (fun g => (i φ g).1)
    (fun g => .of_forall fun x => by simp [φ.norm_coe_le_norm]) (integrable_const ‖φ‖) (.of_forall fun _ => (φ.continuous.comp' (continuous_const_mul _)).mul_const _)) _ (norm_mean_le χ φ)
  have e (φ g) : T φ g = ∫ x in domain F, φ (upperRightHom x * g) * χ x := rfl
  refine ⟨LinearMap.mkContinuous ⟨⟨T, fun φ φ' => ?_⟩, fun a φ => ?_⟩ 1 fun φ => ?_, e⟩
  · ext g; simp only [BoundedContinuousFunction.add_apply, e, add_mul, integral_add (i ..) (i ..)]
  · ext g; simp [e, mul_assoc, integral_const_mul]
  · rw [one_mul]; exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 (norm_mean_le χ φ)

variable (f 𝔫) in
theorem exists_eigen : ∃ M : Submodule ℂ (Fn F), IsClosed (M : Set (Fn F)) ∧ {φ | Eigen f 𝔫 φ} = M := by
  obtain ⟨T, e⟩ := exists_mean (F := F) (continuous_const (y := 1))
  replace e (φ : Fn F) (g) : constTerm φ g = T φ g := by simp [e, constTerm]
  let (v : Place F) := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have i (φ) : Eigen f 𝔫 φ ↔ _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨fun e => ⟨e.1, e.2, e.3, e.4, e.5⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
  simp only [e, finsum_eq_sum_of_fintype] at i
  refine ⟨⟨⟨⟨{φ | Eigen f 𝔫 φ}, ?_⟩, by simp [i]⟩, ?_⟩, show IsClosed {φ | Eigen f 𝔫 φ} from ?_, rfl⟩
  · refine fun {φ φ'} p q => (i _).2 ⟨by simp [p.1, q.1], by simp [p.2, q.2, mul_add], fun g => by rw [map_add]; simp [← e, p.3, q.3],
      fun g k m => by simp [p.4 g m, q.4 g m], fun v ϖ a b g => ?_⟩
    simp only [BoundedContinuousFunction.add_apply, Finset.sum_add_distrib]
    linear_combination ((i _).1 p).2.2.2.2 v ϖ a b g + ((i _).1 q).2.2.2.2 v ϖ a b g
  · refine fun c φ p => (i _).2 ⟨by simp [p.1], by simp [p.2, mul_left_comm], fun g => by rw [map_smul]; simp [← e, p.3],
      fun g k m => by simp [p.4 g m], fun v ϖ a b g => ?_⟩
    simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    linear_combination c * ((i _).1 p).2.2.2.2 v ϖ a b g
  · simp only [i, Set.ofPred_and, Set.ofPred_forall]
    repeat' first | exact isClosed_eq (by fun_prop) (by fun_prop) | apply IsClosed.inter | refine isClosed_iInter fun _ => ?_

variable (f 𝔫) in
def eigen : Submodule ℂ (Fn F) := (exists_eigen f 𝔫).choose.copy {φ | Eigen f 𝔫 φ} (exists_eigen f 𝔫).choose_spec.2

@[simp] theorem mem_eigen : φ ∈ eigen f 𝔫 ↔ Eigen f 𝔫 φ := .rfl
theorem isClosed_eigen : IsClosed (eigen f 𝔫 : Set (Fn F)) := by rw [eigen, Submodule.copy_eq]; exact (exists_eigen f 𝔫).choose_spec.1

theorem exists_denominator {C : Set (Adele F)} (c : IsCompact C) : ∃ N : ℕ, N ≠ 0 ∧ ∀ z ∈ C, N * z ∈ GaussianFoundations.Ideles.integral F := by
  have ⟨N, s⟩ := c.elim_directed_cover (fun N : ℕ+ => ((N : ℕ) * ·) ⁻¹' (GaussianFoundations.Ideles.integral F : Set (Adele F))) (fun _ => isOpen_integral.preimage (by fun_prop))
    (fun z _ => have ⟨N, n, m⟩ := exists_nat_mul_integral z; Set.mem_iUnion.2 ⟨⟨N, n.bot_lt⟩, m⟩) fun M N => ⟨M * N,
      fun z m => by simpa [← mul_assoc, mul_comm] using (GaussianFoundations.Ideles.integral F).mul_mem (natCast_mem _ N) m,
      fun z m => by simpa [mul_assoc] using (GaussianFoundations.Ideles.integral F).mul_mem (natCast_mem _ M) m⟩
  exact ⟨N, N.ne_zero, s⟩

theorem eventually_integral (c : IsCompact Ω) : ∀ᶠ v in .cofinite, ∀ k ∈ Ω, map (ev v) k ∈ localLevel v ⊤ := by
  have {Ω : Set (GA F)} (c : IsCompact Ω) : ∀ᶠ v in .cofinite, ∀ i j, ∀ k ∈ Ω, ‖ev v (k.1 i j)‖ ≤ 1 :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      have ⟨N, n, m⟩ := exists_denominator (c.image (Units.continuous_val.matrix_elem i j))
      (eventually_norm_nat F n).mono fun v e k i => by simpa [e] using m _ ⟨k, i, rfl⟩ v
  filter_upwards [this c, this c.inv] with v a b k m
  exact mem_localLevel_top.2 ⟨(a · · k m), (b · · k⁻¹ (Set.inv_mem_inv.2 m))⟩

namespace Eigen
open Forms (Within)
variable (e : Eigen f 𝔫 φ)
include e

theorem spherical {v : Place F} (n : ¬v.asIdeal ∣ 𝔫) {k} (i : k ∈ localLevel v ⊤) (g) : φ (g * localGL v k) = φ g :=
  e.right g (localGL_mem (by rwa [localLevel_eq_top (absAt_eq_one n)]))

theorem of_within (d : 𝔫 ∣ 𝔪) (w : ∀ v, ∃ r, Within r (map (ev v) h).1 ∧ Within r (map (ev v) h)⁻¹.1 ∧ r * absAt v 𝔪 * r ≤ absAt v 𝔫) :
    Eigen f 𝔪 (rightBy h φ) where
  left γ g := by simpa only [rightBy_apply, mul_assoc] using e.left ..
  central z g := by simpa only [rightBy_apply, mul_assoc] using e.central ..
  cuspidal g := by simpa only [constTerm, rightBy_apply, mul_assoc] using e.cuspidal (g * h)
  right g k m := by
    refine Eq.trans (by simp [mul_assoc]) (e.right (g * h) (k := h⁻¹ * k * h) (mem_congruence.2 ⟨by simp [(mem_congruence.1 m).1], fun v => ?_⟩))
    obtain ⟨r, a, b, l⟩ := w v
    have := Forms.Near.conj ((mem_congruence.1 m).2 v) a b
    rw [map_mul, map_mul, map_inv]; exact ⟨fun i j => (this.1 i j).trans l, fun i j => (this.2 i j).trans l⟩
  hecke v ϖ n u g := by
    obtain ⟨r, a, b, l⟩ := w v
    have l : r ≤ 1 := by rw [absAt_eq_one n] at l; nlinarith [absAt_le_one v 𝔫]
    have i : map (ev v) h ∈ localLevel v ⊤ := mem_localLevel_top.2 ⟨fun i j => (a i j).trans l, fun i j => (b i j).trans l⟩
    obtain ⟨k, t, q⟩ : ∃ k, map (ev v) k = 1 ∧ ∀ g, rightBy h φ g = φ (g * k) :=
      ⟨h * localGL v (map (ev v) h)⁻¹, by simp, fun g => by rw [← mul_assoc, e.spherical (mt (·.trans d) n) (inv_mem i)]; rfl⟩
    simp only [q, ← e.hecke v ϖ (mt (·.trans d) n) u, ← localGL_upper, ← (atFin v).map_one, ← localGL_diagonal]
    simp only [mul_assoc, ← map_mul, localGL_comm t]

theorem mono (d : 𝔫 ∣ 𝔪) (n : 𝔪 ≠ ⊥) : Eigen f 𝔪 φ :=
  ⟨e.1, e.2, e.3, fun g _ m => e.right g (mem_congruence.2 ((mem_congruence.1 m).imp_right fun m v =>
    localLevel_mono ((absAt_le_pow n).2 ((pow_multiplicity_dvd ..).trans d)) (m v))), fun v ϖ n => e.hecke v ϖ (mt (·.trans d) n)⟩

theorem translate (i : ∀ v, map (ev v) h ∈ localLevel v ⊤) : Eigen f 𝔫 (rightBy h φ) :=
  e.of_within dvd_rfl fun v => ⟨1, (mem_localLevel_top.1 (i v)).1, (mem_localLevel_top.1 (i v)).2, by simp⟩

theorem translate_arch (y) : Eigen f 𝔫 (rightBy (archGL y) φ) := e.translate (by simp)
protected theorem der (s : Smooth φ) (X) : Eigen f 𝔫 (der X φ) := s.der_mem isClosed_eigen e.translate_arch X
protected theorem lie (s : Smooth φ) (σ X) : Eigen f 𝔫 (lie σ X φ) := lie_mem (M := eigen f 𝔫) σ X (e.der s)

theorem exists_level_outside (n : 𝔫 ≠ ⊥) (c : IsCompact Ω) (i : ∀ v ∉ T, ∀ k ∈ Ω, map (ev v) k ∈ localLevel v ⊤) :
    ∃ 𝔪 ≠ ⊥, (∀ v ∉ T, v.asIdeal ∣ 𝔪 → v.asIdeal ∣ 𝔫) ∧ ∀ k ∈ Ω, Eigen f 𝔪 (rightBy k φ) := by
  have (v : Place F) : ∃ r > 0, ∀ k ∈ Ω ∪ Ω⁻¹, Within r (map (ev v) k).1 :=
    have ⟨r, p, l⟩ := ((c.union c.inv).image (f := fun k i j => ev v (k.1 i j)) (Units.continuous_val.matrix_map (continuous_ev v))).isBounded.exists_pos_norm_le
    ⟨r, p, fun k m i j => ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => ev v (k.1 i j)) i)).trans (l _ ⟨k, m, rfl⟩)⟩
  choose r p w using this
  choose j l using fun v => exists_pow_lt v (div_pos (div_pos (absAt_pos v 𝔫) (p v)) (p v))
  have ne : 𝔫 * ∏ v ∈ T, v.asIdeal ^ j v ≠ 0 := mul_ne_zero n (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ v.ne_bot)
  refine ⟨_, ne, fun v o d => (v.prime.dvd_or_dvd d).resolve_right (not_dvd_prod o _), fun k m => e.of_within (dvd_mul_right ..) fun v => ?_⟩
  by_cases o : v ∈ T
  · refine ⟨r v, w v k (.inl m), w v k⁻¹ (.inr (Set.inv_mem_inv.2 m)), ?_⟩
    rw [← le_div_iff₀ (p v), ← le_div_iff₀' (p v)]
    exact ((absAt_le_pow ne).2 ((Finset.dvd_prod_of_mem _ o).mul_left _)).trans (l v).le
  · have := mem_localLevel_top.1 (i v o k m)
    exact ⟨1, this.1, this.2, by rw [one_mul, mul_one]; exact (absAt_le_pow ne).2 ((pow_multiplicity_dvd ..).mul_right _)⟩

theorem exists_level (n : 𝔫 ≠ ⊥) (c : IsCompact Ω) : ∃ 𝔪 ≠ ⊥, ∀ k ∈ Ω, Eigen f 𝔪 (rightBy k φ) :=
  have ⟨_, i⟩ := (eventually_outside (eventually_integral c)).exists
  (e.exists_level_outside n c i).imp fun _ h => ⟨h.1, h.2.2⟩

end Eigen

theorem IsVector.zero : IsVector f S 0 := ⟨(Vectors.smooth F).zero_mem, _, f.level_ne_bot, by simp, (eigen f _).zero_mem⟩

namespace IsVector
variable (m : IsVector f S φ)
include m

theorem imp (s : Smooth φ') (h : ∀ 𝔫, Eigen f 𝔫 φ → Eigen f 𝔫 φ') : IsVector f S φ' := ⟨s, m.level.imp fun _ ⟨a, b, e⟩ => ⟨a, b, h _ e⟩⟩

theorem add (m' : IsVector f S φ') : IsVector f S (φ + φ') :=
  have ⟨_, a, b, e⟩ := m.level
  have ⟨_, a', b', e'⟩ := m'.level
  have n := mul_ne_zero a a'
  ⟨(Vectors.smooth F).add_mem m.smooth m'.smooth, _, n, fun v o d => (v.prime.dvd_or_dvd d).elim (b v o) (b' v o),
    (eigen f _).add_mem (e.mono (dvd_mul_right ..) n) (e'.mono (dvd_mul_left ..) n)⟩

theorem smul (c : ℂ) : IsVector f S (c • φ) := m.imp ((Vectors.smooth F).smul_mem c m.smooth) fun 𝔫 => (eigen f 𝔫).smul_mem c
theorem mono (s : S ⊆ T) : IsVector f T φ := ⟨m.smooth, m.level.imp fun _ ⟨a, b, e⟩ => ⟨a, fun v o => b v (mt (s ·) o), e⟩⟩
protected theorem der (X) : IsVector f S (der X φ) := m.imp (smooth_der X φ) fun _ e => e.der m.smooth X
protected theorem lie (σ X) : IsVector f S (lie σ X φ) := m.imp (smooth_lie σ X φ) fun _ e => e.lie m.smooth σ X

theorem right (i : ∀ v ∉ S, ¬v.asIdeal ∣ f.level → map (ev v) h ∈ localLevel v ⊤) : IsVector f S (rightBy h φ) := by
  obtain ⟨𝔫, a, b, e⟩ := m.level
  obtain ⟨𝔪, n, d, e⟩ := e.exists_level_outside (T := S ∪ primeFactors f.level) a (isCompact_singleton (x := h)) (by simpa [mem_primeFactors f.level_ne_bot])
  exact ⟨m.smooth.right h, 𝔪, n, fun v o c => by_contra fun n => n (b v o (d v (by simp [mem_primeFactors f.level_ne_bot, o, n]) c)), e h rfl⟩

theorem exists_level (c : IsCompact Ω) : ∃ 𝔪 ≠ ⊥, ∀ k ∈ Ω, Eigen f 𝔪 (rightBy k φ) := have ⟨_, n, _, e⟩ := m.level; e.exists_level n c

end IsVector

theorem IsVector.left (m : IsVector f S φ) (γ : GL (Fin 2) F) (g) : φ (rationalToAdelicGL2 γ * g) = φ g := m.level.choose_spec.2.2.left γ g
theorem IsVector.central (m : IsVector f S φ) (z g) : φ (diagonalGL z z * g) = f.ω z * φ g := m.level.choose_spec.2.2.central z g
theorem IsVector.cuspidal (m : IsVector f S φ) (g) : constTerm φ g = 0 := m.level.choose_spec.2.2.cuspidal g

end Automorphic.Vectors
