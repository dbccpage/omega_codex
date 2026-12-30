import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.JacobiAction
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.DiagonalTwists
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.HermitianUpperBound
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Counts
open Matrix Filter Topology
open scoped UpperHalfPlane ComplexOrder
variable {S ι : Type} [Ring S] [Algebra ℂ S] [HasDim S] [Fintype ι] [DecidableEq ι] {τ : Bool → ℍ} {H : Twist ι} {η r : ℝ} {b m : ℕ}

def radius (η : ℝ) (b : ℕ) : ℕ := ⌊√(η / 2) * √b⌋₊

theorem tendsto_radius (h : 0 < η) : Tendsto (fun b : ℕ => (2 * radius η b ^ 2 / b : ℝ)) atTop (𝓝 η) := by
  convert (((tendsto_nat_floor_mul_div_atTop (Real.sqrt_nonneg (η / 2))).comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).pow 2).const_mul 2 using 2
  · simp [radius, div_pow, mul_div_assoc]
  · rw [Real.sq_sqrt (by positivity)]; ring

theorem volume_near (H : Twist ι) (η : ℝ) : volume (1 + η • H) = η ^ Fintype.card ι * (H true + H false + η • (H true * H false)).det.re := by
  rw [← Complex.re_ofReal_mul, Complex.ofReal_pow, ← det_smul, volume]
  congr 2
  simp [add_mul, mul_add]
  module

theorem tends_near (h : ∀ f, (H f).IsHermitian) (k : ∀ f i j, H f i j ∈ entries f) (p : (H true + H false).PosDef) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, Tends true (fun b => near b (radius η b) H) (1 + η • H) := by
  have t : Tendsto (fun η : ℝ => 1 + η • H false) (𝓝[>] 0) (𝓝 1) := (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have i : Tendsto (fun η : ℝ => H true + H false * (1 + η • H false)⁻¹) (𝓝[>] 0) (𝓝 (H true + H false)) := by
    simpa using (((continuousAt_matrix_inv 1 (by simp)).tendsto.comp t).const_mul (H false)).const_add (H true)
  have s (η : ℝ) f : (1 + η • H f).IsHermitian := isHermitian_one.add ((h f).smul (.all η))
  filter_upwards [eventually_posDef t .one, eventually_posDef i p, eventually_mem_nhdsWithin] with η q p (z : 0 < η)
  specialize q (s _ _)
  have e : schur (1 + η • H) = η • (H true + H false * (1 + η • H false)⁻¹) := by
    have := mul_nonsing_inv _ q.det_pos.ne'.isUnit
    rw [add_mul, one_mul, smul_mul] at this
    dsimp [schur]
    linear_combination (norm := module) -this
  refine ⟨fun b f => ?_, fun b f i j => ?_, fun f => ?_, q, e ▸ (p ?_).smul z⟩
  · simp [near, IsHermitian, (h f).eq]
  · exact add_mem (mul_mem (natCast_mem _ _) (by simp [one_apply, ite_mem])) (mul_mem (mod_cast natCast_mem _ _) (k f i j))
  · refine (((tendsto_radius z).smul_const (H f)).const_add 1).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with b n
    simp [near, smul_smul, n, ← Complex.coe_smul, div_eq_inv_mul]
  · rw [← (inv_smul_eq_iff₀ z.ne').2 e]
    exact ((s η true).sub q.1.inv).smul (.all _)

theorem withPencils_sum (γ : Bool → ι → ℤ) (p : Fin m → Pencil ι) :
    withPencils γ p true + withPencils γ p false = diagonal (fun j => ((γ true j + γ false j : ℤ) : ℂ)) + ∑ j, (p j).form := by
  rw [← Fintype.sum_bool]
  simp only [withPencils, Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_pi_single']
  simp [diagonals]

theorem tends_withPencils {γ : Bool → ι → ℤ} (h : ∀ j, 0 < γ true j + γ false j) (p : Fin m → Pencil ι) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, Tends true (fun b => near b (radius η b) (withPencils γ p)) (1 + η • withPencils γ p) := by
  have pos (p : Pencil ι) : p.form.PosSemidef := posSemidef_vecMulVec_star_self _
  have mem (p : Pencil ι) i j : p.form i j ∈ entries p.flavour := by
    have u : .I ^ p.n ∈ entries p.flavour := by
      cases f : p.flavour
      · obtain ⟨k, h⟩ := (p.even f).two_dvd
        simp [h, pow_mul, pow_mem]
      · exact pow_mem (show _ ∈ entries true from ⟨⟨0, 1⟩, by simp [GaussianInt.toComplex_def]⟩) _
    simp only [Pencil.form, vecMulVec_apply, Pi.star_apply, Pi.sub_apply, Pi.single_apply]
    have v : (-.I) ^ p.n ∈ entries p.flavour := neg_pow Complex.I _ ▸ mul_mem (pow_mem (by simp) _) u
    apply mul_mem <;> split_ifs <;> simp [u, v, sub_mem]
  refine tends_near (fun f => ?_) (fun f i k => ?_) ?_
  · rw [withPencils, Pi.add_apply, Finset.sum_apply]
    refine .add (by simp [diagonals, isHermitian_diagonal_iff]) (posSemidef_sum _ fun j _ => ?_).1
    by_cases e : f = (p j).flavour <;> simp [e, pos, PosSemidef.zero]
  · rw [withPencils, Pi.add_apply, Finset.sum_apply, Matrix.add_apply, Matrix.sum_apply]
    refine add_mem (by by_cases e : i = k <;> simp [diagonals, e]) (sum_mem fun j _ => ?_)
    by_cases e : f = (p j).flavour <;> simp [e, mem]
  · rw [withPencils_sum]
    exact (PosDef.diagonal fun j => mod_cast h j).add_posSemidef (posSemidef_sum _ fun _ _ => pos _)

def Sharp.unit (W : Sharp S ι τ b) (η : ℝ) : ℝ := size S W.M * (b ^ Fintype.card ι) ^ 2 * η ^ Fintype.card ι

variable {A : ℝ → ℕ → Twist ι} {v : ℝ → ℝ}

theorem eventually_div_lt (h : ∀ᶠ η in 𝓝[>] 0, AtMost S τ (A η) (η ^ Fintype.card ι * v η)) (k : Continuous v) (l : v 0 < r) :
    ∀ᶠ η in 𝓝[>] 0, ∀ᶠ b in atTop, ∀ (W : Sharp S ι τ b) c, realDim (W.F.sections (A η b) c) / W.unit η < r := by
  filter_upwards [h, k.continuousWithinAt.eventually_lt_const l, eventually_mem_nhdsWithin] with η h l (z : 0 < η)
  filter_upwards [h (η ^ Fintype.card ι * r) (by gcongr)] with b h W c
  rw [Sharp.unit, ← div_div, div_lt_iff₀' (by positivity)]
  exact h W c

theorem eventually_lt_div (h : ∀ᶠ η in 𝓝[>] 0, AtLeast S τ (A η) (η ^ Fintype.card ι * v η)) (k : Continuous v) (l : r < v 0) :
    ∀ᶠ η in 𝓝[>] 0, ∀ᶠ b in atTop, ∀ (W : Sharp S ι τ b) c, r < realDim (W.F.sections (A η b) c) / W.unit η := by
  filter_upwards [h, k.continuousWithinAt.eventually_const_lt l, eventually_mem_nhdsWithin] with η h l (z : 0 < η)
  filter_upwards [h (η ^ Fintype.card ι * r) (by gcongr)] with b h W c
  rw [Sharp.unit, ← div_div, lt_div_iff₀' (by positivity)]
  exact h W c

variable (S τ) in
theorem diagonal_near (γ : Bool → ι → ℤ) : ∀ᶠ η : ℝ in 𝓝[>] 0,
    letI v := η ^ Fintype.card ι * ∏ j, max (γ true j + γ false j + η * γ true j * γ false j) 0
    AtMost S τ (fun b => near b (radius η b) (diagonals γ)) v ∧ AtLeast S τ (fun b => near b (radius η b) (diagonals γ)) v := by
  have p f j : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < 1 + η * γ f j :=
    Tendsto.eventually_const_lt (by simp) (Continuous.continuousWithinAt (by fun_prop))
  filter_upwards [eventually_all.2 fun f => eventually_all.2 (p f), eventually_mem_nhdsWithin] with η p (z : 0 < η)
  have t f j : Tendsto (fun b : ℕ => ((b + 2 * radius η b ^ 2 * γ f j : ℤ) / b : ℝ)) atTop (𝓝 (1 + η * γ f j)) := by
    refine (((tendsto_radius z).mul_const _).const_add 1).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with b n
    push_cast
    field_simp
  have e b ρ : near b ρ (diagonals γ) = diagonals fun f j => b + 2 * ρ ^ 2 * γ f j := by
    ext f i j
    by_cases e : i = j <;> simp [near, diagonals, e]
  have k : η ^ Fintype.card ι * ∏ j, max (γ true j + γ false j + η * γ true j * γ false j) 0 =
      ∏ j, max ((1 + η * γ true j) * (1 + η * γ false j) - 1) 0 := by
    rw [← Finset.card_univ, Finset.pow_card_mul_prod]
    simp only [mul_max_of_nonneg _ _ z.le]
    congr! 2 <;> ring
  simp only [e, k]
  exact ⟨atMost_diagonal t p, atLeast_diagonal t p⟩

theorem exists_counts (e : τ true = .I) (h : ∃ᶠ b in atTop, Nonempty (Sharp S ι τ b)) :
    ∃ (I : Type) (l : Filter I) (s : I → Ulrich.Stage S ι (parameter (τ false))), l.NeBot ∧ Ulrich.Counts l s := by
  let I := {n : ℝ × ℕ // 0 < n.1 ∧ Nonempty (Sharp S ι τ n.2) ∧ 0 < n.2}
  let W (n : I) := n.2.2.1.some
  have pos n : 0 < (W n).unit n.1.1 := mul_pos (mul_pos (W n).sharp.size_pos (by have := n.2.2.2; positivity)) (pow_pos n.2.1 _)
  let l : Filter I := comap Subtype.val ((𝓝[>] 0).curry atTop)
  have ev {P : ℝ → ℕ → Prop} (h : ∀ᶠ η in 𝓝[>] 0, ∀ᶠ b in atTop, P η b) : ∀ᶠ n in l, P n.1.1 n.1.2 :=
    tendsto_comap.eventually (p := P.uncurry) h
  refine ⟨I, l, fun n => (W n).stage e (radius n.1.1 n.1.2) (pos n), ?_, fun {γ} z => ?_, fun p γ a z r k => ?_⟩
  · rw [comap_neBot_iff_frequently, Subtype.range_coe_subtype, frequently_curry_iff]
    exact eventually_mem_nhdsWithin.frequently.mono fun η z => (h.and_eventually (eventually_gt_atTop 0)).mono fun _ k => ⟨z, k⟩
  · have z j : (0 : ℝ) ≤ γ true j + γ false j := mod_cast z j
    obtain ⟨u, v⟩ := eventually_and.1 (diagonal_near S τ γ)
    exact tendsto_order.2 ⟨fun r k => (ev (eventually_lt_div v (by fun_prop) (by simpa [z] using k))).mono fun n h => h (W n) _,
      fun r k => (ev (eventually_div_lt u (by fun_prop) (by simpa [z] using k))).mono fun n h => h (W n) _⟩
  · have t := (tends_withPencils (γ := γ) (by grind) p).mono fun η t => volume_near (withPencils γ p) η ▸ t.atMost (S := S) e
    filter_upwards [ev (eventually_div_lt (r := r) t (by fun_prop) (by simpa [withPencils_sum, z, hilbert] using k))] with n h
    obtain ⟨c, k⟩ := (W n).segre_le e (radius n.1.1 n.1.2) (pos n) γ p
    exact (div_le_div_of_nonneg_right k (pos n).le).trans_lt (h _ c)
