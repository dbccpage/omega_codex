import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.BerkovichTopology
import Gln.GaussianModel.SteinbergForms.Leaf.Contact

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set Matrix
open Roots (log unity fn)
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {n m N : ℕ} {S : Type} {l : Filter S} {ε C q : ℝ≥0}

open Curve in
theorem leg_le_max {x y : Roots ℂ_[ℓ]} (o : y ≠ 0) (e : ‖x‖ = ‖y‖) {k : ℕ} (l : ‖y - x‖ ≤ ‖y‖ ^ ℓ ^ k) (f) :
    x.leg f ≤ max (y.leg f) (pw y.size ^ k * gauss y.size f) := by
  obtain rfl | z := eq_or_ne f 0; · simp
  have p := Roots.size_pos o
  have u : Under y.size x.leg := by simpa only [Roots.size, e] using (Roots.isLeg (y := x) (by rwa [← norm_ne_zero_iff, e, norm_ne_zero_iff])).1
  have r {w} (u : Under y.size w) : w (xi y) * ‖y‖₊ ^ (ℓ : ℝ)⁻¹ = w (fn y) := by
    rw [← u.ex_root rfl, NNReal.pow_rpow_inv_natCast _ Leaf.ell_ne, ← map_mul, xi_mul, u.fn_eq le_rfl]
  have d : x.leg (xi y) ≤ pw y.size ^ k * gauss y.size (xi y) := le_of_mul_le_mul_right (by
    grw [mul_assoc, r u, r (under p), ← x.leg.map_sub_of_right_eq_zero x.leg_self, u.le, ← map_sub, (Roots.gauss_fn_le_iff p).2 (l.trans (Local.norm_pow_smul k y).ge),
      map_smul, ← zpow_natCast, (under p).zpow, negPower_pow, mul_comm y.size, Int.cast_natCast]) (NNReal.rpow_pos (p := (ℓ : ℝ)⁻¹) (nnnorm_pos.2 o))
  obtain ⟨b, -, h⟩ := (base_point ⟨le_rfl, le_rfl⟩).reduce (p := p) (algebraMap_mem _ f)
    (mul_pos (pow_pos (negPower_pos y.size) k) (pos_iff_ne_zero.2 ((gauss_eq_zero p).not.2 z)))
  obtain ⟨g, h⟩ : ∃ g, gauss y.size (f - xi y * g - teich (b ())) ≤ _ := h ()
  have one := negPower_le_one.2 p.le
  have B : ‖b ()‖₊ ≤ max (y.leg f) (pw y.size ^ k * gauss y.size f) := le_of_le_max_negPower_mul p <| by
    have a := (Roots.leg_le_gauss _ o).trans h
    have := y.leg.map_sub (f - xi y * g) (f - xi y * g - teich (b ()))
    rw [sub_sub_cancel, Roots.leg_teich, (Roots.isLeg o).sub_xi] at this; order
  have G := val_le _ _ (h.trans (max_le (mul_le_of_le_one_of_le one B) (le_max_right ..))) (by rwa [gauss_teich])
  have M := (gauss y.size).map_sub_le (x := f) le_rfl (G.trans (max_le (Roots.leg_le_gauss _ o) (mul_le_of_le_one_left' (pow_le_one' one k))))
  rw [sub_sub_cancel, map_mul] at M
  exact val_le _ _ ((u.le _).trans G) (le_max_of_le_right (by grw [map_mul, d, u.le, mul_assoc, M]))

variable (l) in
def circleBoundedFamilies : Subalgebra Curve (S → Curve) where
  carrier := {f | ∀ ρ > 0, ∃ C, ∀ᶠ s in l, gauss ρ (f s) ≤ C}
  algebraMap_mem' c ρ _ := ⟨gauss ρ c, by simp⟩
  add_mem' a b ρ p := let ⟨_, a⟩ := a ρ p; let ⟨_, b⟩ := b ρ p; ⟨_, (a.and b).mono fun _ h => (Valuation.map_add ..).trans (max_le_max h.1 h.2)⟩
  mul_mem' a b ρ p := let ⟨_, a⟩ := a ρ p; let ⟨_, b⟩ := b ρ p; ⟨_, (a.and b).mono fun _ h => (Valuation.map_mul ..).trans_le (mul_le_mul' h.1 h.2)⟩

theorem const_mem_boundedFamilies (c : Curve) : (fun _ => c) ∈ circleBoundedFamilies l := (circleBoundedFamilies l).algebraMap_mem c

theorem dotProduct_mem_boundedFamilies {f g : S → Fin n → Curve} (a : ∀ i, (f · i) ∈ circleBoundedFamilies l) (b : ∀ i, (g · i) ∈ circleBoundedFamilies l) : (fun s => f s ⬝ᵥ g s) ∈ circleBoundedFamilies l := by
  convert sum_mem (t := .univ) fun i _ => mul_mem (a i) (b i); simp [dotProduct]

variable (l) in
def HasBoundedRange (y : S → Roots ℂ_[ℓ]) : Prop := ∃ c > 0, ∃ r > 0, ∃ R, ∀ᶠ s in l, c ≤ ‖y s‖ ∧ (y s).size ∈ Icc r R

namespace HasBoundedRange
variable {x y : S → Roots ℂ_[ℓ]} {f : S → Curve}

theorem const {y : Roots ℂ_[ℓ]} (o : y ≠ 0) : HasBoundedRange l fun _ => y := ⟨_, norm_pos_iff.2 o, _, Roots.size_pos o, y.size, by simp⟩

theorem bdd : HasBoundedRange l y → f ∈ circleBoundedFamilies l → ∃ C, ∀ᶠ s in l, gauss (y s).size (f s) ≤ C ∧ (y s).leg (f s) ≤ C := fun ⟨_, o, r, p, R, h⟩ m => by
  obtain ⟨⟨C, a⟩, D, b⟩ := And.intro (m r p) (m (max r R) (lt_max_of_lt_left p))
  use max C D
  filter_upwards [h, a, b] with s h a b
  have := (Curve.maximum p h.2.1 (le_max_of_le_right h.2.2) _).trans (max_le_max a b)
  exact ⟨this, (Roots.leg_le_gauss _ (norm_pos_iff.1 (o.trans_le h.1))).trans this⟩

theorem close (h : HasBoundedRange l y) (t : Tendsto (fun s => x s - y s) l (𝓝 0)) (m : f ∈ circleBoundedFamilies l) (e : 0 < ε) : ∀ᶠ s in l, max ε ((x s).leg (f s)) = max ε ((y s).leg (f s)) := by
  obtain ⟨⟨C, b⟩, c, o, r, p, R, h⟩ := And.intro (h.bdd m) h
  obtain ⟨k, u⟩ := (Curve.eventually_geometric (powNeg_lt_one_iff.2 p) C e).exists
  filter_upwards [b, h, NormedAddGroup.tendsto_nhds_zero.1 t _ o, NormedAddGroup.tendsto_nhds_zero.1 t _ (pow_pos o (ℓ ^ k))] with s b h v w
  have e := norm_eq_of_lt (v.trans_le h.1)
  have w := w.le.trans (pow_le_pow_left₀ o.le h.1 _)
  have A := leg_le_max (norm_pos_iff.1 (o.trans_le h.1)) e (norm_sub_rev (x s) _ ▸ w) (f s)
  have B := leg_le_max (norm_pos_iff.1 (e ▸ o.trans_le h.1)) e.symm (e ▸ w) (f s)
  rw [show (x s).size = (y s).size by simp only [Roots.size, e]] at B
  have : pw (y s).size ^ k * gauss (y s).size (f s) ≤ ε := by grw [b.1, negPower_anti h.2.1, u]
  apply le_antisymm <;> order

end HasBoundedRange

theorem hasBoundedRange_side [NeZero n] {B : Set (Pt n)} (b : Bounded B) {z : S → Pt n} (h : ∀ᶠ s in l, z s ∈ B) (k) : HasBoundedRange l fun s => (z s).side k := by
  simp only [Shtuka.side]; split; · exact .const Roots.unity_ne
  obtain ⟨⟨r, o, u⟩, _, -, c, p, v⟩ := And.intro b.family_base.bdd b
  obtain ⟨a, q, R, k⟩ := Steady.size (U := {z : Pt n | ‖z.base‖ ≤ r ∧ c ≤ ‖log z.base‖}) ⟨⟨r, o, c, p, fun _ => id⟩, by simp⟩
  obtain ⟨d, p, l⟩ := Roots.exists_le_norm ℂ_[ℓ] (C := ⟨c, p.le⟩) p
  exact ⟨d, p, a, q, R, h.mono fun s m => ⟨l _ ((v _ m).2.trans (z s).base.nnnorm_log_le), k _ ⟨u _ m, (v _ m).2⟩⟩⟩

theorem mat_mem_boundedFamilies_of_bounded [NeZero n] {B : Set (Pt n)} (b : Bounded B) {z : S → Pt n} (h : ∀ s, z s ∈ B) (i j) : (fun s => (z s).mat i j) ∈ circleBoundedFamilies l := fun ρ p => by
  obtain ⟨r, o, _, -, b⟩ := b
  obtain ⟨C, -, u⟩ := Roots.exists_height_le Cl o
  obtain ⟨c, (v : C / (unity : Roots Cl).height < ‖c‖₊)⟩ := NormedField.exists_lt_nnnorm ℚ_[ℓ] _
  refine ⟨_, .of_forall fun s => (Roots.gauss_fn_le_iff (y := c • unity) p).2 (Roots.height_le_iff.1 ?_)⟩
  grw [Roots.height_smul, u _ (((z s).norm_entry_le i j).trans (b _ (h s)).1), ← div_le_iff₀ Roots.height_unity_pos, v]

def sums (N : ℕ) (C : ℝ≥0) : Set Curve := {a | ∃ b : Fin N → Tilted, (∀ i, ‖b i‖₊ ≤ C) ∧ a = ∑ i, teich (b i)}

theorem gauss_sums {a} (h : a ∈ sums N C) (ρ) : gauss ρ a ≤ C := by obtain ⟨b, l, rfl⟩ := h; exact Valuation.map_sum_le _ (by simpa)

def Tidy (a : Curve) : Prop := ∃ b, ∃ q < 1, ∀ ρ, gauss ρ (a - teich b) ≤ q * ‖b‖₊

theorem exists_centre {y : Roots ℂ_[ℓ]} (o : y ≠ 0) {f g} (p : 0 < y.leg g) (l : y.leg f ≤ C * y.leg g) :
    ∃ a ∈ sums N C, Tidy a ∧ y.leg (f - a * g) ≤ pw y.size ^ N * C * y.leg g := by
  induction N generalizing f C with
  | zero => exact ⟨0, ⟨0, by simp⟩, ⟨0, 0, by simp⟩, by simpa⟩
  | succ N ih =>
  obtain ⟨b, e⟩ : ∃ b, y.lead f = b * y.lead g := ⟨_, (div_mul_cancel₀ _ (nnnorm_pos.1 (by simpa using p))).symm⟩
  have k : y.leg f = ‖b‖₊ * y.leg g := by simpa using congr(‖$e‖₊)
  have u : ‖b‖₊ ≤ C := le_of_mul_le_mul_right (k ▸ l) p
  have one := powNeg_lt_one_iff.2 (Roots.size_pos o)
  obtain ⟨a, m, -, h⟩ := ih (f := f - teich b * g) (C := pw y.size * ‖b‖₊) <| Curve.val_trans _ (teich (y.lead f)) (by grw [Roots.leg_sub_lead _ o, k, mul_assoc]) <| by
    grw [Valuation.map_sub_swap, e, map_mul, ← mul_sub, map_mul, Roots.leg_sub_lead _ o, Roots.leg_teich, mul_left_comm, mul_assoc]
  refine ⟨teich b + a, ?_, ⟨b, _, one, by simpa using gauss_sums m⟩, by grw [add_mul, ← sub_sub, h, u, pow_succ, ← mul_assoc]⟩
  obtain ⟨c, l, rfl⟩ := m
  exact ⟨Fin.cons b c, Fin.cases u fun i => (l i).trans (mul_le_of_le_one_of_le one.le u), by simp [Fin.sum_univ_succ]⟩

abbrev Axes (m : ℕ) := Fin 2 → GL (Fin (m + 1)) Curve

variable (M : Axes m) {B : Set (Pt (m + 1))} {𝒰 : Ultrafilter S} {x z : S → Pt (m + 1)} {a : S → Fin 2 × Fin m → Curve}

def gap (j : Fin 2 × Fin m) (a : Curve) (z : Pt (m + 1)) : ℂ_[ℓ] := z.form j.1 (M j.1 j.2.succ - a • M j.1 0) / z.form j.1 (M j.1 0)

def Affine (B : Set (Pt (m + 1))) : Prop := ∀ k, Above B (‖·.form k (M k 0)‖₊)

variable {M}

theorem nn_form [NeZero n] (z : Pt n) (k a) : ‖z.form k a‖₊ = (z.side k).leg (a ⬝ᵥ z.vector k) := Roots.nnnorm_sharp _

theorem null_form (b : Bounded B) (A : Affine M B) (h : ∀ s, z s ∈ B) (o : ∀ j, Null 𝒰 fun s => ‖gap M j (a s j) (z s)‖₊) (k) {f : S → Fin (m + 1) → Curve}
    (H : ∀ j, (f · j) ∈ circleBoundedFamilies 𝒰.1) : Null 𝒰 (fun s => ‖(z s).form k (f s)‖₊) ↔ Null 𝒰 fun s => ((z s).side k).leg (f s ᵥ* (M k)⁻¹.1 ⬝ᵥ vecCons 1 fun i => a s (k, i)) := by
  have bd {g} (H : g ∈ circleBoundedFamilies 𝒰.1) := ((hasBoundedRange_side b (.of_forall h) k).bdd H).imp fun _ h => h.mono fun _ => And.right
  obtain ⟨c, p, l⟩ := A k
  choose C u using fun j => bd (const_mem_boundedFamilies (M k 0 j))
  have up : ∃ C, ∀ᶠ s in 𝒰, ‖(z s).form k (M k 0)‖₊ ≤ C := ⟨Finset.univ.sup C, (eventually_all.2 u).mono fun s u => (nn_form ..).trans_le <|
    Valuation.map_sum_le _ fun j m => by grw [map_mul, Shtuka.leg_vector_le (b.log_ne (h s)), mul_one, u, Finset.le_sup (f := C) m]⟩
  have D := Null.sum (v := fun s => ((z s).side k).leg) (t := .univ)
    (f := fun (i : Fin m) s => (M k i.succ - a s (k, i) • M k 0) ⬝ᵥ (z s).vector k * (f s ᵥ* (M k)⁻¹.1) i.succ) fun i =>
      (((o (k, i)).mul up).mul (bd (dotProduct_mem_boundedFamilies H fun j => const_mem_boundedFamilies ((M k)⁻¹.1 j i.succ)))).mono fun s => by
        rw [gap, nnnorm_div, div_mul_cancel₀ _ (p.trans_le (l _ (h s))).ne', nn_form, map_mul]; rfl
  have E (s) : ∑ i : Fin m, (M k i.succ - a s (k, i) • M k 0) ⬝ᵥ (z s).vector k * (f s ᵥ* (M k)⁻¹.1) i.succ =
      f s ⬝ᵥ (z s).vector k - (f s ᵥ* (M k)⁻¹.1 ⬝ᵥ vecCons 1 fun i => a s (k, i)) * M k 0 ⬝ᵥ (z s).vector k := by
    rw [show f s ⬝ᵥ (z s).vector k = f s ᵥ* (M k)⁻¹.1 ⬝ᵥ (M k).1 *ᵥ (z s).vector k by rw [dotProduct_mulVec, vecMul_vecMul, Units.inv_mul, vecMul_one]]
    generalize f s ᵥ* _ = w
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct.eq_1 w, Finset.sum_mul, ← Finset.sum_sub_distrib, mulVec]
    rw [Fin.sum_univ_succ]; simp only [cons_val_zero, cons_val_succ, mul_one, sub_self, zero_add]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [E] at D
  simp only [nn_form] at *
  refine ⟨fun N => Null.cancel ((N.max D).mono fun s => ?_) (not_null.2 ⟨c, p, .of_forall fun s => l _ (h s)⟩), fun N => (D.max (N.mul up)).mono fun s => ?_⟩
  · rw [mul_comm, ← map_mul]; exact (Valuation.map_sub ..).trans' (by rw [sub_sub_cancel])
  · rw [← map_mul]; exact (Valuation.map_add ..).trans' (by rw [sub_add_cancel])

theorem contact (b : Bounded B) (A : Affine M B) (hx : ∀ s, x s ∈ B) (hz : ∀ s, z s ∈ B) (H : ∀ j, (a · j) ∈ circleBoundedFamilies 𝒰.1)
    (t : Tendsto (fun s => (z s).base - (x s).base) 𝒰 (𝓝 0)) (ox : ∀ j, Null 𝒰 fun s => ‖gap M j (a s j) (x s)‖₊) (oz : ∀ j, Null 𝒰 fun s => ‖gap M j (a s j) (z s)‖₊) :
    ∃ γ : SL(m + 1, ℚ_[ℓ]), Tendsto (fun s => (z s, γ • x s)) 𝒰 (tight _) := by
  have key (k) {f : S → Fin (m + 1) → Curve} (F : ∀ j, (f · j) ∈ circleBoundedFamilies 𝒰.1) (o : ∀ s, ‖(z s).form k (f s)‖₊ = 0) : Null 𝒰 fun s => ‖(x s).form k (f s)‖₊ := by
    have := null_iff.1 ((null_form b A hz oz k F).1 (Null.zero.mono fun s => (o s).le))
    refine (null_form b A hx ox k F).2 (null_iff.2 fun ε p => ?_)
    filter_upwards [this ε p, (hasBoundedRange_side b (.of_forall hx) k).close (x := fun s => (z s).side k) (by simp only [Shtuka.side]; split <;> simp [t])
      (dotProduct_mem_boundedFamilies (f := fun s => f s ᵥ* (M k)⁻¹.1) (g := fun s => vecCons 1 fun i => a s (k, i)) (fun i => dotProduct_mem_boundedFamilies F fun _ => const_mem_boundedFamilies _)
        (Fin.cases (one_mem _) fun i => H (k, i))) (half_pos p)] with s u v
    exact (le_max_right ..).trans_lt (v ▸ max_lt (half_lt_self p) u)
  have ⟨r, l, c, p, u⟩ := b
  obtain ⟨C, pos, l⟩ := Roots.exists_height_le Cl l
  have hi {z} (m : z ∈ B) (i j) := l _ ((z.norm_entry_le i j).trans (u z m).1)
  have off : ¬Null 𝒰 fun s => ‖log (x s).base‖₊ := not_null.2 ⟨⟨c, p.le⟩, p, .of_forall fun s => (u _ (hx s)).2⟩
  have site (i) : ∃ v, ∀ j, (fun s => (z s).entry i j - (x s).site v j) ∈ small 𝒰 Cl := by
    refine Shtuka.exists_small_site (fun s => hi (hx s)) (fun s => hi (hz s) i) off (null_iff.2 fun ε p => ?_) fun k => ?_
    · simp only [pi_nnnorm_lt_iff p, eventually_all]
      intro j k
      have e (y w : Pt (m + 1)) : ‖y.form 0 (w.mat i k • Pi.single j 1 - w.mat i j • Pi.single k 1)‖₊ = ‖y.period j * log (w.entry i k) - y.period k * log (w.entry i j)‖₊ := by
        rw [← nnnorm_toC]; simp [nn_form, Shtuka.side, Shtuka.vector, Roots.leg_unity_eq, Shtuka.mat_apply, Function.surjInv_eq, mul_comm]
      refine null_iff.1 ((key 0 (fun _ => ?_) fun s => (e _ (z s)).trans ?_).mono fun s => (e ..).ge) ε p
      · exact sub_mem (mul_mem (mat_mem_boundedFamilies_of_bounded b hz i k) (const_mem_boundedFamilies _)) (mul_mem (mat_mem_boundedFamilies_of_bounded b hz i j) (const_mem_boundedFamilies _))
      · obtain ⟨α, e⟩ := (z s).period_spec.2.2
        simp only [Shtuka.log] at e; rw [e, e, nnnorm_eq_zero]; ring
    obtain ⟨D, -, d⟩ := (b.gens_factor 1 k).exists_le
    refine ((key 1 (mat_mem_boundedFamilies_of_bounded b hz i) fun s => (nn_form ..).trans ((Shtuka.isDual_kernel (b.log_ne (hz s))).kills i)).mul ⟨D, .of_forall fun s => d _ (hx s)⟩).mono fun s => ?_
    rw [← Shtuka.leg_column (b.log_ne (hx s)), ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, dotProduct_comm]; rfl
  choose v site using site
  have d : (of v).det = 1 := by
    obtain ⟨D, -, d⟩ := Shtuka.height_base_sub_le Cl (m + 1) (lt_max_of_lt_left (c := ‖v‖₊ * C) pos)
    have N : Null 𝒰 fun s => Finset.univ.sup fun p : Fin (m + 1) × Fin (m + 1) => ((z s).entry p.1 p.2 - (x s).site (v p.1) p.2).height := by
      exact null_iff.2 fun ε p => by simpa only [Finset.sup_lt_iff (show ⊥ < ε from p), Finset.eventually_all] using fun (i : _ × _) _ => null_iff.1 (site i.1 i.2) ε p
    have e : (fun s => (z s).base - (of v • x s).base) ∈ small 𝒰 ℂ_[ℓ] := (N.const_mul D).mono fun s => d _ _ (fun i j => le_max_of_le_left (hi (hz s) i j))
      (fun i j => le_max_of_le_right ((Shtuka.height_site_le (hi (hx s)) (v i) j).trans (by grw [nnnorm_le_pi_nnnorm v i]))) _ fun i j => Finset.le_sup_of_le (b := (i, j)) (by simp) le_rfl
    have f : (fun s => (z s).base - (x s).base) ∈ small 𝒰 ℂ_[ℓ] := null_iff.2 fun ε p => let ⟨r, p, l⟩ := Roots.exists_le_norm ℂ_[ℓ] p
      (NormedAddGroup.tendsto_nhds_zero.1 t r p).mono fun s h => lt_of_not_ge fun k => h.not_ge (l _ k)
    by_contra o
    refine off (Null.mono ((Submodule.smul_mem_iff (small 𝒰 ℂ_[ℓ]) (sub_ne_zero.2 o)).1 ?_) fun s => (x s).base.nnnorm_log_le)
    convert sub_mem f e using 1; ext1; simp [Shtuka.base_smul, sub_smul]
  refine ⟨⟨_, d⟩, tendsto_comap_iff.2 (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => NormedAddGroup.tendsto_nhds_zero.2 fun ε p => ?_)⟩
  obtain ⟨c, p, l⟩ := Roots.exists_le_height Cl p
  exact (null_iff.1 (site i j) c p).mono fun s h => lt_of_not_ge fun k => h.not_ge (l _ k)

theorem eventually_contact (b : Bounded B) (A : Affine M B) (C) {N} (t : N ∈ tight _) : ∃ δ > 0, ∃ s : Finset SL(m + 1, ℚ_[ℓ]), ∀ x ∈ B, ∀ z ∈ B, ‖z.base - x.base‖₊ ≤ δ →
    ∀ a : _ → Curve, (∀ j, (∀ ρ, gauss ρ (a j) ≤ C) ∧ ‖gap M j (a j) x‖₊ ≤ δ ∧ ‖gap M j (a j) z‖₊ ≤ δ) → ∃ γ ∈ s, (z, γ • x) ∈ N := by
  by_contra! H
  obtain ⟨δ, -, q, T⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  choose x hx z hz d a h no using fun s : ℕ × _ => H _ (q s.1) s.2
  obtain ⟨𝒰, l⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop : Filter (ℕ × Finset SL(m + 1, ℚ_[ℓ])))
  have o : Null 𝒰 (δ ·.1) := (T.comp tendsto_fst).mono_left l
  obtain ⟨γ, k⟩ := contact (a := a) b A hx hz (fun j ρ _ => ⟨C, .of_forall fun s => (h s j).1 ρ⟩) (tendsto_zero_iff_norm_tendsto_zero.2 (NNReal.tendsto_coe.2 (o.mono d)))
    (fun j => o.mono fun s => (h s j).2.1) fun j => o.mono fun s => (h s j).2.2
  obtain ⟨s, u, v⟩ := ((k.eventually t).and (l (tendsto_snd.eventually_ge_atTop {γ}))).exists
  exact no s γ (by simpa using v) u

end SteinbergForms.Leaf.Potential
