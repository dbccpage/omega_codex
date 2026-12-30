import Gln.GaussianModel.QuaternionForms.Spectral.Rigid.Lattice
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Ultraproduct.Theorems

noncomputable section
namespace QuaternionForms.Rigid
open GaussianFoundations.Laurent Set Function Filter Topology AddMonoidAlgebra
open scoped NNReal

variable {R E : Type} [NRing R] [VField E]

variable (R) in
def Adjoin : Type := AddMonoidAlgebra R (ℕ → ℕ)

namespace Adjoin

instance instRing : Ring (Adjoin R) := inferInstanceAs (Ring (AddMonoidAlgebra R (ℕ → ℕ)))
def coeff (x : Adjoin R) : (ℕ → ℕ) →₀ R := AddMonoidAlgebra.coeff x
def term (m : ℕ → ℕ) (a : R) : Adjoin R := single m a
def copy (g : 𝔖) : Adjoin R →+* Adjoin R := mapRingHom _ (MulSemiringAction.toRingHom 𝔖 R g)
instance : SMul 𝔖 (Adjoin R) := ⟨fun g => copy g⟩

variable {x y : Adjoin R} {g : 𝔖} {a b : R}

@[ext] theorem ext (h : ∀ m, x.coeff m = y.coeff m) : x = y := coeff_injective (Finsupp.ext h)
@[simp] theorem coeff_smul {m} : (g • x).coeff m = g • x.coeff m := coeff_mapRingHom ..
@[simp] theorem smul_term {m} : g • term m a = term m (g • a) := mapRingHom_single ..
@[simp] theorem term_mul {m n} : term m a * term n b = term (m + n) (a * b) := single_mul_single ..
theorem sum_term (x : Adjoin R) : ∑ m ∈ x.coeff.support, term m (x.coeff m) = x := sum_coeff_single (R := R) x

instance : MulSemiringAction 𝔖 (Adjoin R) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero g := map_zero (copy g)
  smul_one g := map_one (copy g)
  smul_add g := map_add (copy g)
  smul_mul g := map_mul (copy g)

instance : NRing (Adjoin R) where
  lies x := x.sum_term ▸ lies_sum fun m _ => (NRing.lies (x.coeff m)).of (by simp +contextual)
  commute {x y} p := x.sum_term ▸ y.sum_term ▸ .sum_left _ _ _ fun m _ => .sum_right _ _ _ fun n _ => by
    have : y.coeff n ⫫ x.coeff m := (p.of (by simp +contextual [← coeff_smul])).symm.of (by simp +contextual [← coeff_smul])
    simp [commute_iff_eq, add_comm, this.comm.eq]

def of : R →ᵣ Adjoin R := ⟨singleZeroRingHom, fun _ _ => smul_term.symm⟩

instance : Powers (Adjoin R) := ⟨fun s => term (fun n => ⌊(s * n : ℝ)⌋₊) 1, by simp⟩

instance [h : HasConst R] : HasConst (Adjoin R) := by
  obtain ⟨k, _, c, h⟩ := h.out
  refine ⟨k, _, of.comp c, fun g T x n f => ?_⟩
  obtain ⟨y, l⟩ := countable_iff_exists_subset_range.1 (countable_iUnion fun i => (x i).coeff.finite_range.countable)
  obtain ⟨θ, u, p, e⟩ := h g T y n f
  refine ⟨θ, u, p, fun i => ext fun m => (coeff_single_zero_mul ..).trans (.trans ?_ (coeff_mul_single_zero ..).symm)⟩
  obtain ⟨j, q⟩ := l (mem_iUnion.2 ⟨i, m, rfl⟩)
  exact (q ▸ e j).trans (congrArg (· * _) coeff_smul.symm)

theorem exists_lift {B : Type} [Ring B] (ρ : R →ₙ+* B) (p : (ℕ → ℕ) → B) (e : ∀ m n, p (m + n) = p m * p n) (c : ∀ m a, Commute (p m) (ρ a)) :
    ∃ σ : Adjoin R →ₙ+* B, ∀ m a, σ (term m a) = ρ a * p m := by
  obtain ⟨σ, h⟩ : ∃ σ : Adjoin R →+ B, ∀ m a, σ (term m a) = ρ a * p m := ⟨liftNC ρ.toAddMonoidHom (p ·.toAdd), liftNC_single _ _⟩
  refine ⟨⟨⟨σ, fun x y => ?_⟩, σ.map_zero, σ.map_add⟩, h⟩
  rw [← x.sum_term, ← y.sum_term]
  simp [Finset.sum_mul_sum, h, e, (c _ _).mul_mul_mul_comm]

theorem exists_extension (ρ : R →ₙ+* 𝒪 E) : ∃ (F : Type) (_ : VField F) (σ : Adjoin R →ₙ+* 𝒪 F), ‖(σ 1 : F)‖ = ‖(ρ 1 : E)‖ ∧
    (∀ s a, vol s (σ (of a)) = vol s (ρ a)) ∧ ∀ s r, vol (s + r) (σ (pw s)) = ‖(σ 1 : F)‖ * r := by
  obtain ⟨F, _, Λ, -⟩ := exists_lim (hyperfilter ℕ) fun _ => E
  choose τ W using fun n : ℕ => exists_within E (s := (n + 2)⁻¹) (s' := (n + 1)⁻¹) (by gcongr; simp)
  lift τ to ℕ → 𝒪 E using fun n => le_v_of_le (r := 0) (W n).le (by positivity)
  let f : Frame := default
  let j := Λ.emb fun _ => .id E
  obtain ⟨σ, h⟩ := exists_lift ((freshHom f 1).toNonUnitalRingHom.comp (j.int.toNonUnitalRingHom.comp ρ))
    (fun m => fresh f 0 (Λ.intHom fun n => τ n ^ m n)) (fun m n => by rw [← fresh_mul, ← map_mul]; simp only [Pi.add_apply, pow_add]; rfl)
    fun _ _ => (fresh_apart_fresh f zero_ne_one ..).comm
  replace h m a : σ (term m a) = fresh f 1 (j.int (ρ a)) * fresh f 0 (Λ.intHom fun n => τ n ^ m n) := h m a
  have o a : σ (of a) = fresh f 1 (j.int (ρ a)) := (h 0 a).trans (by simp [← Pi.one_def, -Lim.intHom_apply])
  have e a : ∃ g : 𝔖, σ (of a) = g • j.int (ρ a) := ⟨_, o a⟩
  refine ⟨F, _, σ, ?_, fun s a => let ⟨_, e⟩ := e a; by rw [e, vol_smul]; simp [vol], fun s => (pure_iff (rank_apply_le ..)).2 ?_⟩
  · obtain ⟨_, e⟩ := e 1; rw [← map_one of, e]; simp
  have u (c : ℝ) : Tendsto (fun n : ℕ => ⌊(s * n : ℝ)⌋₊ * (n + c)⁻¹) (hyperfilter ℕ) (𝓝 (s * 1)) :=
    ((((tendsto_nat_floor_mul_div_atTop s.coe_nonneg).comp tendsto_natCast_atTop_atTop).mul (tendsto_natCast_div_add_atTop c)).congr'
      ((eventually_ne_atTop 0).mono fun n p => div_mul_div_cancel₀ (mod_cast p))).mono_left Nat.hyperfilter_le_atTop
  have w : Within s s (Λ.intHom fun n => τ n ^ ⌊(s * n : ℝ)⌋₊ : F) := (Λ.lawTo (.int _)).within_of_forall fun ε p =>
    (((u 2).eventually_const_le (u := s - ε) (by linarith)).and ((u 1).eventually_le_const (u := s + ε) (by linarith))).mono fun n h =>
      ((W n).pow _).mono h.1 h.2
  obtain ⟨π, w, e⟩ : ∃ π : 𝒪 F, Within s s (π : F) ∧ σ (pw s) = σ 1 * π :=
    ⟨fresh f 0 _, w.smul _, (h ..).trans (by rw [← o, map_one])⟩
  rw [e, 𝒪.coe_mul, w.rks_mul_right, rks_idem (e := (σ 1 : F)) (congrArg 𝒪.val unit_mul) (by simp)]
  exact ⟨w.le.trans (v_le_mul_left (by simp) _), le_rfl⟩

end Adjoin
end QuaternionForms.Rigid
