import Gln.GaussianModel.SteinbergForms.Leaf.Morse.BumpSupport
namespace SteinbergForms.Leaf.Morse
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter RamanujanBound RamanujanBound.Variety
open scoped NNReal
noncomputable section
variable [SteinbergRankThree.Datum] {n : ℕ} {Y S V : Set (Pt n)} {W W' : Finset (Block Y)} {g : Pt n → ℂ_[ℓ]} {ρ : Pt n → ℝ≥0}

def reduce (d : W → ℤ) (g : Pt n → ℂ_[ℓ]) (z : Y) : Res := res (g z / toC (triv d z))

theorem nnnorm_div_triv (d : W → ℤ) (x : ℂ_[ℓ]) (z : Y) : ‖x / toC (triv d z)‖₊ = ‖x‖₊ / wt d z := by rw [nnnorm_div, nnnorm_up, nnnorm_triv]

theorem div_triv_le {d : W → ℤ} {x : ℂ_[ℓ]} {z : Y} (h : ‖x‖₊ ≤ wt d z) : ‖x / toC (triv d z)‖₊ ≤ 1 :=
  (nnnorm_div_triv ..).trans_le (div_le_one_of_le₀ h zero_le)

theorem reduce_ne_zero {d : W → ℤ} {z : Y} (h : ‖g z‖₊ ≤ wt d z) : reduce d g z ≠ 0 ↔ ‖g z‖₊ = wt d z := by
  rw [reduce, res_ne_zero (div_triv_le h), nnnorm_div_triv, div_eq_one_iff_eq (wt_pos z.2).ne']

variable (W) in
def degree : (Block Y →₀ ℤ) →+ W → ℤ := .mk' (fun d b => d b) fun _ _ => rfl

theorem wt_degree {d : Block Y →₀ ℤ} (h : d.support ⊆ W) (z) : wt (degree W d) z = weight d z := wt_eq h

theorem Model.red_var (M : Model W) {g z} : M.red (M.var g).val z ≠ 0 ↔ ‖g.2.1 z‖₊ = g.1.1.wt z := by
  rw [red_ne_zero, nnnorm_var, div_eq_one_iff_eq (Block.wt_pos _ z.2).ne']

theorem Model.exists_monomial (M : Model W) (l : W' ⊆ W) (π : Chart W') (e : Block Y → ℕ) (h : ∀ b ∉ W', e b = 0) :
    ∃ p : M.X.Form, p.deg = (fun b : W => (e b : ℤ)) ∧ M.raw p.val = π.mono (e ·) ∧ ∀ z : Y, z.1 ∈ π.set → M.red p.val z ≠ 0 := by
  refine ⟨∏ b : W', M.var ⟨⟨b, l b.2⟩, π b⟩ ^ e b, ?_, funext fun z => ?_, fun z m => ?_⟩
  · rw [Form.deg_prod]
    change ∑ b : W', e b • (Pi.single ⟨b, l b.2⟩ 1 : W → ℤ) = _
    ext c
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, Subtype.ext_iff]
    rw [W'.sum_coe_sort fun b => e b • if c.1 = b then (1 : ℤ) else 0]
    by_cases o : c.1 ∈ W'
    exacts [by simp [o], by simp [h _ o]]
  · simp only [Form.val_prod, Form.val_pow, map_prod, map_pow, Finset.prod_apply, raw, eval_var, Chart.mono, Pi.pow_apply, zpow_natCast]
  simp only [Form.val_prod, Form.val_pow, map_prod, map_pow, Finset.prod_apply, Pi.pow_apply]
  exact Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (M.red_var.2 (by exact m.2 b))

variable [NeZero n]

theorem eventually_open (h : Affinoid V) : ∀ᶠ W : Finset (Block Y) in atTop, ∀ M : Model W, ∃ v : M.X.Form, ∀ z : Y, M.red v.val z ≠ 0 ↔ z.1 ∈ V := by
  classical
  obtain ⟨s, d, hd, t, ht, rfl⟩ := h.out
  obtain ⟨b, l, e⟩ := Block.exists_of (Y := Y) (insert d (insert 1 t)) (fun f m => ⟨s, .of_polys (by revert f; simpa [hd])⟩) one_pos
  filter_upwards [eventually_ge_atTop {b}] with W m M
  refine ⟨M.var ⟨⟨b, m (by simp)⟩, d, l (by simp)⟩, fun z => ?_⟩
  rw [M.red_var]; dsimp only; rw [e z (by simp)]; simp

theorem eventually_reg {d : Block Y →₀ ℤ} (near : Nearly S ρ g) (eq : ∀ z ∈ Y, weight d z = ρ z) (le : ∀ z ∈ S, ‖g z‖₊ ≤ ρ z) :
    ∀ᶠ W : Finset (Block Y) in atTop, ∀ (M : Model W) (𝒰 : Ultrafilter Y), (M.reduction S).set ∈ 𝒰 → (M.reduction S).Reg 𝒰 (degree W d) (reduce (degree W d) g) := by
  classical
  obtain ⟨q, hq, T, cover, near⟩ := near
  suffices ∀ V ∈ T, ∀ π : Chart d.support, ∀ᶠ W : Finset (Block Y) in atTop, ∀ (M : Model W) (𝒰 : Ultrafilter Y), (∀ᶠ z : Y in 𝒰, z.1 ∈ S ∧ z.1 ∈ V ∧ z.1 ∈ π.set) →
      (M.reduction S).Reg 𝒰 (degree W d) (reduce (degree W d) g) by
    filter_upwards [(eventually_all_finset T).2 fun V m => eventually_all.2 (this V m)] with W h M 𝒰 m
    obtain ⟨V, i, k⟩ := (𝒰.eventually_exists_mem_iff (P := fun V z => z.1 ∈ V) T.finite_toSet).1 (mem_of_superset m fun _ m => cover m)
    obtain ⟨π, l⟩ := Chart.along d.support 𝒰
    exact h V i π M 𝒰 (Eventually.and m (k.and l))
  intro V m π
  obtain ⟨aff, G, ⟨s, an⟩, near⟩ := near V m
  have eq₀ (z m) : wt (degree d.support d) z = ρ z := (wt_degree le_rfl z).trans (eq z m)
  obtain ⟨c, p, l⟩ := le_wt (degree d.support d)
  obtain ⟨A, hA, D, hD, an⟩ := an _ (half_pos p)
  have close (z : Y) (a : z.1 ∈ S) (b : z.1 ∈ V) : ‖g z - toC (A z / D z)‖₊ < ρ z := by
    have l := (l z z.2).trans_eq (eq₀ z z.2)
    rw [← sub_add_sub_cancel _ (toC (G z)), ← map_sub]
    exact (IsUltrametricDist.nnnorm_add_le_max ..).trans_lt (max_lt ((near z ⟨a, b⟩).trans_lt (mul_lt_of_lt_one_left (p.trans_le l) hq))
      (((nnnorm_up _).trans_le (an z b).2).trans_lt ((half_lt_self p).trans_le l)))
  let a (b : d.support) : ℤ := (d b).toNat
  let b (b : d.support) : ℤ := (-d b).toNat
  obtain ⟨c', p', l'⟩ := le_wt a
  obtain ⟨B, sub, hB⟩ := Block.exists_of (Y := Y) {D * π.mono a, A * π.mono b}
    (by simpa using ⟨(analytic Y).mul_mem ⟨s, .of_polys hD⟩ (π.analytic_nat _), (analytic Y).mul_mem ⟨s, .of_polys hA⟩ (π.analytic_nat _)⟩) p'
  filter_upwards [eventually_ge_atTop {B}, eventually_ge_atTop d.support, eventually_open aff] with W mem supp op M 𝒰 along
  replace mem : B ∈ W := mem (by simp)
  obtain ⟨v, hv⟩ := op M
  obtain ⟨P, dP, rP, -⟩ := M.exists_monomial supp π (fun b => (d b).toNat) (by simp +contextual)
  obtain ⟨Q, dQ, rQ, nQ⟩ := M.exists_monomial supp π (fun b => (-d b).toNat) (by simp +contextual)
  let x := M.var ⟨⟨B, mem⟩, A * π.mono b, sub (by simp)⟩ * P
  let y := M.var ⟨⟨B, mem⟩, D * π.mono a, sub (by simp)⟩ * Q
  have deg : x.deg = y.deg + degree W d := by
    simp only [x, y, Form.deg_mul, dP, dQ, add_assoc]
    exact congrArg _ (funext fun b => show ((d b).toNat : ℤ) = (-d b).toNat + d b by omega)
  refine ⟨v * x, v * y, (congrArg _ deg).trans (add_assoc ..).symm, along.mono fun z ⟨i, j, k⟩ => ?_, fun z i => ?_⟩
  · simp only [y, Form.val_mul, map_mul, Pi.mul_apply]
    refine mul_ne_zero ((hv z).2 j) (mul_ne_zero (M.red_var.2 ?_) (nQ z k))
    have o := (an z j).1
    have h : ‖A z / D z‖₊ ≤ ρ z := by
      rw [← nnnorm_up, ← sub_sub_cancel (g z) (toC _), sub_eq_add_neg]
      exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (le z i) ((nnnorm_neg _).trans_le (close z i j).le))
    rw [nnnorm_div, div_le_iff₀' (one_pos.trans_le o)] at h
    dsimp only
    specialize hB z
    simp only [Finset.sup_insert, Finset.sup_singleton, Pi.mul_apply, nnnorm_mul, Chart.nnnorm_mono k] at hB ⊢
    rw [hB (le_max_of_le_left (le_mul_of_one_le_of_le o (l' z z.2))), left_eq_sup]
    grw [h, ← eq₀ z z.2, mul_assoc, ← wt_add z.2, show degree d.support d + b = a from funext fun b => show d b + (-d b).toNat = (d b).toNat by omega]
  simp only [Form.val_mul v, map_mul, Pi.mul_apply, mul_assoc]
  refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun o => ?_)
  have j := (hv z).1 o
  have w : wt (degree W d) z = ρ z := (wt_degree supp z).trans (eq z z.2)
  obtain ⟨k, e⟩ := res_congr (y := toC (A z / D z) / toC (triv (degree W d) z)) (div_triv_le ((le z i).trans w.ge))
    (by rw [← sub_div, nnnorm_div_triv, div_lt_one (wt_pos z.2), w]; exact close z i j)
  rw [reduce, e, M.red_eq, M.red_eq, ← res_mul (M.ev_le ..) k, ← map_div₀, ← map_mul, M.ev_eq x.mem, M.ev_eq y.mem, deg, nrm_apply, nrm_apply]
  congr 2
  erw [triv_add]
  have := Rigid.ne_of_le one_pos (an z j).1
  simp only [x, y, Form.val_mul, map_mul, rP, rQ]
  simp only [Model.raw, Model.eval_var, Pi.mul_apply, a, b]; field_simp

end
end SteinbergForms.Leaf.Morse
