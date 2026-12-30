import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.SuperharmonicLimits

noncomputable section
namespace SteinbergForms.Atom
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt)
open SteinbergForms.Leaf.Potential (fine around)
open Filling.Cells (apart)
open scoped MatrixGroups NNReal
set_option linter.unusedSectionVars false
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I}
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} (Y : Filled Γ V out b)

section
variable {Y : Filling.Frames n K} (v w : Y.Vertex)

theorem height_le_weight (l) : ∀ᶠ y in Y.large, v.height (.single l 1) ≤ v.weight y (.single l 1) :=
  (v.vanishes_one (D := .single l 1) (by simp)).le.mono fun _ h => sub_nonneg.1 ((Real.rpow_le_rpow_left_iff Limit.one_lt).1 (by simpa using h))

theorem length_of_metric (h : ∀ᶠ y in Y.large, v.weight y = w.weight y) (lat : v.lattice = w.lattice) {D a}
    (m : a ∈ Y.forms D) (s t) : v.length s t a = w.length s t a := by
  have le {v w : Y.Vertex} (h : ∀ᶠ y in Y.large, v.weight y = w.weight y) (l) : v.height (.single l 1) ≤ w.height (.single l 1) :=
    let ⟨_, a, b, c⟩ := ((w.ae_weight (.single l 1)).and (w.ae_le (h.and (height_le_weight v l)))).exists; a ▸ b ▸ c
  have h' := h.mono fun _ => Eq.symm
  have height : v.height = w.height := by ext l; exact (le h l).antisymm (le h' l)
  have depth {v w : Y.Vertex} (h : ∀ᶠ y in Y.large, v.weight y = w.weight y) (e : v.lattice = w.lattice) {a} (i : v.Integral D a) (o : Off Y.sites a) (θ) :
      w.Integral D a ∧ v.depth D θ a ≤ w.depth D θ a := by
    have j : w.Integral D a := ⟨i.mem, (h.and i.le).mono fun _ h => h.1 ▸ h.2⟩
    have c := ((by fun_prop : Continuous fun u : ℝ => (∏ k, max (u * Divisor.deg D k + 1) 0) ^ (n - 1) * w.depth D θ a).tendsto' 0 (w.depth D θ a) (by simp))
    refine ⟨j, ge_of_tendsto (c.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (eventually_nhdsWithin_of_forall fun u (p : 0 < u) => ?_)⟩
    let F : Divisor n := .std n fun _ => u⁻¹
    have := (v.le_len_act (D := F) (E := D + F) (by simpa) o θ).trans (e ▸ w.len_act_le (D := F) (E := D + F) (by simpa) o θ)
    rw [add_sub_cancel_right, Y.rk_frame, Y.rk_frame, mul_assoc, mul_assoc, mul_le_mul_iff_right₀ Y.unit_pos] at this
    have vol (D : Divisor n) : (∏ _k : Fin 2, u) ^ (n - 1) * Divisor.volume D = (∏ k, max (u * Divisor.deg D k) 0) ^ (n - 1) := by
      simp only [Divisor.volume, ← mul_pow, ← Finset.prod_mul_distrib, mul_max_of_nonneg _ _ p.le, mul_zero]
    replace := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (∏ _k : Fin 2, u) ^ (n - 1))
    rw [← mul_assoc, ← mul_assoc, vol, vol] at this; simpa [F, mul_add, p.ne'] using this
  obtain ⟨c, i⟩ := (v.eventually_integral m).exists
  suffices v.length (s + c) (t + c) (pw c * a) = w.length (s + c) (t + c) (pw c * a) by simpa [Frames.List.length, lenIn, FilledFibreForms.len_twist_inf_ball] using this
  generalize pw c * a = a at i
  obtain ⟨g, o⟩ := Y.exists_off Y.countable i.mem
  replace i := i.perm g
  have j := (depth h lat i o 0).1
  rw [← v.length_perm g, ← w.length_perm g, ← v.lenIn_value _ _ i.mem o, ← w.lenIn_value _ _ i.mem o]
  have e (θ) := (depth h lat i o (θ + w.height D)).2.antisymm (depth h' lat.symm j o _).2
  simp only [v.depth_eq_value i o, w.depth_eq_value j o, height, add_sub_cancel_right] at e
  simp only [Limit.lenIn_eq_max, Bop.len, e]
end

variable {Y}

theorem Sized.level (Z : Sized Y) (S : Y.Stationary) : Level Y := by
  constructor
  · rintro g a s t int ⟨D, m⟩
    have pos {l : Wall n} (h : ‖l.form‖ = 1) : ∀ᶠ y in Y.large, 0 ≤ Y.ord y l := by
      simpa [Z.height_eq h, Frames.List.weight, Forms.weight, Y.gauss_metric] using height_le_weight Y.gauss l
    have one (k) (j : Fin n) : ‖(Wall.coord k j).form‖ = 1 := (Pi.norm_single (G := fun _ => ℚ_[ℓ]) 1).trans norm_one
    have zero (k) : ∀ᶠ y in Y.large, (Y.toric.vertex g.2 0).metric k y = 0 := by
      filter_upwards [Y.ord_coord, eventually_all.2 fun j => pos ((norm_smul_wall int _).trans (one k j)), eventually_all.2 fun j =>
        (Y.toric.ord_move g (g.2⁻¹ • .coord k j)).and ((Y.toric.tendsto_move g).eventually
          (@pos (g.2⁻¹ • .coord k j) (by rw [← norm_smul_wall int, smul_inv_smul, one])))] with y c p q
      obtain ⟨j, e⟩ := (c k).1
      exact le_antisymm (Y.toric.metric_eq .. ▸ ciSup_le fun j => by simpa using p j) (by simpa [(q j).1, e] using (q j).2)
    have h : ∀ᶠ y in Y.large, (Y.toric.vertex 1 0).weight y = (Y.toric.vertex g.2 0).weight y :=
      (eventually_all.2 zero).mono fun y h => funext fun D => by simp [Frames.List.weight, h, Y.toric.vertex_zero, Y.gauss_metric]
    have le {b c} (h : ∀ᶠ y in Y.large, (Y.toric.vertex b 0).weight y = (Y.toric.vertex c 0).weight y) (D) := Y.toric.lattice_le (b := b) (r := 0) (D := D) (c := 0) <|
      (((Y.toric.vertex c 0).ae_weight D).and ((Y.toric.vertex c 0).ae_le h)).mono fun y h => by rw [h.2, h.1, add_zero]
    rw [← Y.toric.vertex_zero, ← Y.toric.length_move g 1 0 s t m, mul_one]
    exact length_of_metric _ _ h (funext fun D => le_antisymm (by simpa using le h D) (by simpa using le (h.mono fun _ => Eq.symm) D)) (Y.toric.move_mem g m) s t
  obtain ⟨R, R1, ae⟩ := Z.ae_tidy S
  obtain ⟨B, bd, inB⟩ := Z.exists_bounded R1
  obtain ⟨r, gauss, r0⟩ := ((Z.eventually_gaussian R1).and self_mem_nhdsWithin).exists
  filter_upwards [Cells.shell_small bd.tame r0] with a small g int
  filter_upwards [ae g int] with y ⟨t, entry⟩
  refine ⟨fun k => by rw [t.ord, Y.gauss_height], (large_proper countable_empty).mono fun x ⟨p, _⟩ U c m k i => (Tidy.ord ⟨gauss _ _ t.toGaussian ?_, p.compact⟩ _).trans (Y.gauss_height k i)⟩
  filter_upwards [inB, entry, t.base, p.base, m] with i h e u v m using ⟨e, small _ (h _ e u) c _ m.2, v⟩

end SteinbergForms.Atom
