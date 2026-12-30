import Gln.GaussianModel.MaassForms.HardSubspace.Scales.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.Scales.DoublingTower

noncomputable section
namespace Maass.HardSubspace₂.Scales
open GaussianFoundations GaussianFoundations.Cost Set Lin.Sub Function MeasureTheory
open scoped symmDiff
variable {L : Lin} [Ranked L] {A M P : Type} {d U ε : ℝ}

def parallel (b : A × M ↪ P) : Equiv.Perm (A → Bool) →* Equiv.Perm (P → Bool) := Equiv.Perm.equivUnitsEnd.symm.toMonoidHom.comp <| MonoidHom.toHomUnits
  { toFun g z := extend b (fun p => g (fun a => z (b (a, p.2))) p.1) z
    map_one' := funext fun _ => extend_eq (fun _ => rfl) fun _ _ => rfl
    map_mul' g h := funext fun z => by
      change _ = extend b (fun p => g (fun a => extend b (fun p => h (fun a => z (b (a, p.2))) p.1) z (b (a, p.2))) p.1) (extend b (fun p => h (fun a => z (b (a, p.2))) p.1) z)
      exact extend_eq (by simp) fun _ n => by simp only [extend_apply' _ _ _ n] }

theorem parallel_apply (b : A × M ↪ P) (g z) : parallel b g z = extend b (fun p => g (fun a => z (b (a, p.2))) p.1) z := rfl

def both : Equiv.Perm A →* Equiv.Perm (A × A) := .mk' (fun g => g.prodCongr g) fun _ _ => rfl

@[simp] theorem both_apply (g : Equiv.Perm A) (x) : both g x = (g x.1, g x.2) := rfl

variable [Fintype M] [DecidableEq A] [DecidableEq P]

def rows (b : A × M ↪ P) (I : Finset A) : Finset P := (I ×ˢ .univ).map b

theorem swapPerm_eq (S : Finset P) (x) : swapPerm S x = (fun i => if i ∈ S then x.2 i else x.1 i, fun i => if i ∈ S then x.1 i else x.2 i) := rfl

theorem parallel_swap (b : A × M ↪ P) {g I J} (h : loc g g * Cost.swap I = Cost.swap J * loc g g) :
    both (parallel b g) * swapPerm (rows b I) = swapPerm (rows b J) * both (parallel b g) := by
  refine Equiv.ext fun x => ?_
  have k m : both g (swapPerm I _) = swapPerm J (both g _) := congr(($h).1 (fun a => x.1 (b (a, m)), fun a => x.2 (b (a, m))))
  ext p <;> obtain ⟨⟨a, m⟩, rfl⟩ | n := em (∃ q, b q = p)
  · simpa [swapPerm_eq, parallel_apply, rows] using congr($(k m).1 a)
  swap
  · simpa [swapPerm_eq, parallel_apply, rows] using congr($(k m).2 a)
  all_goals
    have (I : Finset A) : p ∉ rows b I := fun m => n ((Finset.mem_map.1 m).imp fun _ => And.right)
    simp [swapPerm_eq, parallel_apply, extend_apply' _ _ _ n, this]

variable [Finite P] (y : SubspaceFlag₂ L (P → Bool))

def corner (S : Finset P) : SubspaceFlag₂ L (State P) := y.map (spread ((Equiv.prodComm ..).trans (swapPerm S)))

theorem gap_corner (S T : Finset P) : gap (corner y S) (corner y T) = ex y ↑(S ∆ T) := by
  have e (S : Finset P) (u : P → Bool) z : Equiv.sumArrowEquivProdArrow _ _ _ (extend (side S) u z) = swapPerm S (fun p => z (side Sᶜ p), u) := by
    rw [← Equiv.eq_symm_apply]; refine extend_eq (fun p => ?_) ?_
    · by_cases h : p ∈ S <;> simp [side_apply, swapPerm_eq, h]
    rintro (p | p) n <;> have := not_exists.1 n p <;> by_cases h : p ∈ S <;> simp [side_apply, swapPerm_eq, h] at this ⊢
  have (S : Finset P) : corner y S = (y.map (push (side S))).map (rename (Equiv.sumArrowEquivProdArrow ..)) := by
    ext t v; simp only [corner, GaussianFoundations.Flag.map_apply, mem_spread, mem_rename, mem_push, e]
    exact ⟨fun h _ => h _, fun h r => by simpa using h (extend (side (S : Set P)ᶜ) r default)⟩
  rw [this, this, gap_rename, (apart_side _ _).gap_eq, Finset.coe_symmDiff]

theorem integral_smul_corner (S T : Finset P) (p : 0 < d) (f : ℝ → ℝ) (m : Measurable f := by fun_prop) :
    ∫ x, f (x.1 - x.2) ∂(d⁻¹ • corner y S).joint (d⁻¹ • corner y T) = (∫ x, f (x / d) ∂ex y ↑(S ∆ T)) * Nat.card (State P) := by
  rw [← gap_corner, integral_gap _ _ fun x => f (x / d), div_mul_cancel₀ _ (card_pos _).ne', GaussianFoundations.Flag.smul_eq _ (inv_pos.2 p).le,
    GaussianFoundations.Flag.smul_eq _ (inv_pos.2 p).le, GaussianFoundations.Flag.integral_joint_comp _ _ _ _ fun x => f (x.1 - x.2)]
  simp only [inv_mul_eq_div, sub_div]

variable {y} in
theorem nearCube {C : Class L} {n : ℕ} (b : Fin n × M ↪ P) (m : ∀ t, C (y t)) (bd : Bounded y) (p : 0 < d)
    (side : ∀ I, |exchangeDisplacement y (rows b I) ^ 2 / d ^ 2 - I.card| ≤ ε) (thin : ∀ a, Thin (ex y (rows b {a})) (U * d))
    (gate : ∀ g t, ∀ v ∈ y t, (fun z => v ((parallel b g).symm z)) ∈ y (t - ε * d)) : Nonempty (NearCube C n (U ^ 5) ε) := by
  have e I J : rows b I ∆ rows b J = rows b (I ∆ J) := by
    classical
    simp only [rows, Finset.map_eq_image, ← Finset.image_symmDiff _ _ b.injective]; congr 1; ext; simp [Finset.mem_symmDiff]
  refine ⟨State P, both.comp (parallel b), fun I => d⁻¹ • corner y (rows b I), fun I t => ?_, fun I => (bd.map _).smul (inv_pos.2 p), fun I J => ?_,
    fun I J h a o => ?_, fun g I J h t v k => ?_⟩
  · rw [GaussianFoundations.Flag.smul_apply _ (inv_pos.2 p)]; exact C.reindex (C.left (m _))
  · rw [GaussianFoundations.Flag.d2_sq_eq_integral, integral_smul_corner y _ _ p (· ^ 2), mul_div_cancel_right₀ _ (card_pos _).ne', e]
    simpa only [div_pow, integral_div, measureRootMeanSquare_sq] using side (I ∆ J)
  · obtain ⟨i, h⟩ := Finset.card_eq_one.1 h
    have k (x : ℝ) : max (x / d - a) 0 = max (x - a * d) 0 / d := by rw [← max_div_div_right p.le]; simp [sub_div, p.ne']
    rw [integral_smul_corner y _ _ p fun x => max (x - a) 0, e, h]; gcongr
    simp only [k, integral_div]; rw [← tail, div_le_div_iff₀ p (by positivity)]
    exact le_of_mul_le_mul_left (by linarith [thin i (a * d) (by positivity)]) (pow_pos p 4)
  simp only [GaussianFoundations.Flag.smul_apply _ (inv_pos.2 p), corner, GaussianFoundations.Flag.map_apply, mem_spread, div_inv_eq_mul, sub_mul] at k ⊢
  intro r; convert gate g _ _ (k ((parallel b g).symm r)) using 2 with u
  exact congr(v ($((SemiconjBy.inv_symm_left (parallel_swap b h)).eq) (r, u)))

end Maass.HardSubspace₂.Scales
