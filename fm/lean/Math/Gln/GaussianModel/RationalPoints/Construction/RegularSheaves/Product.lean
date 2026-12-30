import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.DirectSum

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finset Lin.Sub Regular Function
open scoped RealInnerProductSpace
variable {Z : Flow} {I J : Type}

namespace Regular
variable {S : Zeros.Spectrum Z} {U : Type*} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] [FiniteDimensional ℝ U]

def both (g : WeightedConfiguration S I) (g' : WeightedConfiguration S J) : WeightedConfiguration S (I ⊕ J) where
  w := Sum.elim g.w g'.w
  ψ := Sum.elim (fun i => Sum.elim (g.ψ i) 0) fun j => Sum.elim 0 (g'.ψ j)
  adj := by rintro (i | i) (j | j) <;> first | exact WeightedConfiguration.adj .. | exact (free S fun _ : Unit => 0).adj () ()
  self := Sum.rec g.self g'.self

theorem room_both {g : WeightedConfiguration S I} {g' : WeightedConfiguration S J} {s t} (h : g.Room s) (h' : g'.Room t) : (both g g').Room (s.disjSum t) := by
  obtain ⟨d, m, a, b⟩ := h
  obtain ⟨d', m', a', b'⟩ := h'
  exact ⟨by simpa [both] using ⟨d, d'⟩, Sum.elim (fun i => Sum.elim (m i) 0) fun j => Sum.elim 0 (m' j), by simpa [both, margin_zero] using ⟨a, a'⟩,
    by simpa [both] using And.intro b b'⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] (d d' : E → ℝ) (x v : E)

def mixedOf : S.N := Classical.epsilon fun k => ∀ a, ⟪k, a⟫ = (d (Probe.mul x a + v) - d (Probe.mul x a) - d v) / 2

def cross : ℝ := d x * d' v + d' x * d v - 2 * ⟪mixedOf d x v, mixedOf d' x v⟫

variable {d x v}

theorem mixedOf_eq {k : S.N} (h : ∀ a, ⟪k, a⟫ = (d (Probe.mul x a + v) - d (Probe.mul x a) - d v) / 2) : mixedOf d x v = k :=
  ext_inner_right ℝ fun a => (Classical.epsilon_spec (p := fun k : S.N => ∀ a, ⟪k, a⟫ = _) ⟨k, h⟩ a).trans (h a).symm

theorem mixedOf_form (f : ShiftEquivariantMap U E) {q : Form U} (h : ∀ x, q x = d (f x)) (x v) : mixedOf d (f x) (f v) = q.kappa x v :=
  mixedOf_eq fun a => by simp [Form.inner_kappa, Form.bil_eq, h]

end Regular

namespace Vars
variable {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {ι κ : Type} [Finite ι] [Finite κ]
  {V V' W : Vars c} {Y Y' : L.Sub ι} {X X' : L.Sub κ} {G G' : L.Sub Unit} {S : Set Site}

theorem Presents.map {s : Finset I} {F g} (p : V.Presents s F g G) (e : I ↪ J) {F' g'} (a : ∀ i, F' (e i) = F i) (r : WeightedConfiguration.Room g' (s.map e))
    (w : ∀ i, g'.w (e i) = g.w i) (ψ : ∀ i j, g'.ψ (e i) (e j) = g.ψ i j) : V.Presents (s.map e) F' g' G :=
  ⟨by ext; simp [p.axes, a], by simpa [Set.InjOn, a] using p.inj, by simpa [a, w] using p.w, r, by simp [p.eq, WeightedConfiguration.states, comp_def, a, ψ]⟩

theorem Presents.mixed_eq [DecidableEq I] {s : Finset I} {F g} (p : V.Presents s F g G) (x v) :
    mixedOf (V.deg · G) x v = (∏ i ∈ s, (F i).width)⁻¹ • g.mixed s (x ∘ F) (v ∘ F) := mixedOf_eq fun a => by
  simp only [real_inner_smul_left, WeightedConfiguration.inner_mixed, Form.bil_eq, p.deg_eq, Pi.add_comp, show Probe.mul x a ∘ F = Probe.mul (x ∘ F) a from rfl]; ring

theorem IsGas.inf (h : V.IsGas G) (h' : V'.IsGas G') (u : V.IsUnion V' W S) : W.IsGas (G ⊓ G') ∧
    W.euler (G ⊓ G') = rk G' • V.euler G + rk G • V'.euler G' + cross (V.deg · G) (V'.deg · G') := by
  classical
  obtain ⟨I, s, F, g, p⟩ := h
  obtain ⟨J, t, F', g', p'⟩ := h'
  have ne {i j} (a : i ∈ s) (b : j ∈ t) : F i ≠ F' j := fun e => (sites_nonempty (F i)).ne_empty <| Set.eq_empty_of_forall_notMem fun _ m =>
    u.sub' (V'.sites_subset (p'.mem b) (e ▸ m)) (u.sub (V.sites_subset (p.mem a) m))
  have q : W.Presents (s.disjSum t) (Sum.elim F F') (both g g') (G ⊓ G') := by
    refine ⟨by ext; simp [u.axes, p.axes, p'.axes], ?_, ?_, room_both p.room p'.room, ?_⟩
    · rintro (i | i) a (j | j) b e <;> simp at a b e ⊢
      exacts [p.inj a b e, ne a b e, ne b a e.symm, p'.inj a b e]
    · rintro (i | i) m <;> simp at m
      exacts [(u.left (p.mem m)).2.trans (p.w i m), (u.right (p'.mem m)).2.trans (p'.w i m)]
    · rw [p.eq, p'.eq, u.amb, inf_inf_inf_comm]; simp [WeightedConfiguration.states, both]
  rw [show s.disjSum t = s.map .inl ∪ t.map .inr by ext (_ | _) <;> simp] at q
  have a := p.map .inl (F' := Sum.elim F F') (fun _ => rfl) (q.room.subset subset_union_left) (fun _ => rfl) fun _ _ => rfl
  have b := p'.map .inr (F' := Sum.elim F F') (fun _ => rfl) (q.room.subset subset_union_right) (fun _ => rfl) fun _ _ => rfl
  have k : (both g g').Apart (s.map .inl) (t.map .inr) := ⟨disjoint_map_inl_map_inr .., by simp [both]⟩
  refine ⟨⟨_, _, _, _, q⟩, funext₂ fun x v => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Regular.cross, a.mixed_eq, b.mixed_eq]
  simp only [q.euler_eq, a.euler_eq, b.euler_eq, a.rk_eq, b.rk_eq, a.deg_eq, b.deg_eq, k.chi_eq, prod_union k.1, real_inner_smul_left, real_inner_smul_right]
  ring

theorem IsGas.exists_form (h : V.IsGas G) : ∃ d : Form (Axis c → c.spectrum.N), ∀ x, d x = V.deg x G := by
  classical
  obtain ⟨I, s, F, g, p⟩ := h
  exact ⟨(∏ i ∈ s, (F i).width)⁻¹ • Form.comap (.pi fun i => .proj (M := fun _ => c.spectrum.N) (F i)) (g.degree s), fun x => by
    rw [p.deg_eq, div_eq_inv_mul]; rfl⟩

namespace RegularDirectSum

structure Apart (p : V.RegularDirectSum ι) (q : V'.RegularDirectSum κ) (W : Vars c) (S : Set Site) : Prop where
  union : V.IsUnion V' W S
  left (a) : On S (p.C a)
  right (b) : On Sᶜ (q.C b)

namespace Apart
variable {p : V.RegularDirectSum ι} {q : V'.RegularDirectSum κ} (h : p.Apart q W S)

abbrev tens : W.RegularDirectSum (ι × κ) where
  σ := p.σ × q.σ
  C a := (p.C a.1).tens (q.C a.2)
  G a := p.G a.1 ⊓ q.G a.2
  coef a := ⟨Class.tens _ (p.coef _).1 (q.coef _).1, by
    rw [sites, h.union.axes, set_biUnion_union, Set.compl_union]
    exact Class.tens _ (On.inter (p.coef _).2 (On.mono (h.left _) (Set.subset_compl_comm.1 h.union.sub')))
      (On.inter (On.mono (h.right _) (Set.compl_subset_compl.2 h.union.sub)) (q.coef _).2)⟩
  gas a := ((p.gas _).inf (q.gas _) h.union).1
  direct := by
    have o := h.left
    have o' := h.right
    have e : (univ.sup p.C).tens (univ.sup q.C) = univ.sup fun a : p.σ × q.σ => (p.C a.1).tens (q.C a.2) := by
      rw [← univ_product_univ, sup_product_left, finsetSup_tens fun _ _ => ⟨S, by in_class, by in_class⟩]
      exact sup_congr rfl fun _ _ => tens_finsetSup fun _ _ => ⟨S, o _, o' _⟩
    rw [← e, rk_tens ⟨S, by in_class, by in_class⟩, ← p.direct, ← q.direct, sum_mul_sum, Fintype.sum_prod_type]
    simp only [rk_tens ⟨S, o _, o' _⟩]

theorem sum_tens (s t) : (p.sum s).tens (q.sum t) = h.tens.sum (s ×ˢ t) := by
  have o a := (On S).inf (h.left a) (Class.pow _ (On.mono (p.gas a).on h.union.sub))
  have o' a := (On Sᶜ).inf (h.right a) (Class.pow _ (On.mono (q.gas a).on h.union.sub'))
  unfold sum
  rw [sup_product_left, finsetSup_tens fun _ _ => ⟨S, o _, Class.finsetSup _ fun _ _ => o' _⟩]
  refine sup_congr rfl fun _ _ => (tens_finsetSup fun _ _ => ⟨S, o _, o' _⟩).trans (sup_congr rfl fun _ _ => ?_)
  rw [← tens_inf_tens]; simp [Lin.Sub.tens, Lin.Sub.pow_inf]

end Apart
end RegularDirectSum

namespace Regular
variable (h : V.Regular Y Y') (k : V'.Regular X X') (u : V.IsUnion V' W S) (o₁ : On S Y) (o₂ : On S Y') (o₃ : On Sᶜ X) (o₄ : On Sᶜ X')
include h k u o₁ o₂ o₃ o₄

theorem exists_apart : ∃ (p : V.RegularDirectSum ι) (q : V'.RegularDirectSum κ) (S : Set Site), p.Apart q W S ∧ (∃ s t, s ⊆ t ∧ Y = p.sum s ∧ Y' = p.sum t) ∧
    ∃ s t, s ⊆ t ∧ X = q.sum s ∧ X' = q.sum t := by
  obtain ⟨T, l, n, o⟩ := On.exists_countable_family (X := fun b => bif b then X' else X) (Bool.rec o₃ o₄)
  have l := Set.subset_compl_comm.1 (Set.union_subset l u.sub')
  obtain ⟨p, s, t, a, e⟩ := h.exists_off (n.union V'.countable) (Set.subset_compl_iff_disjoint_left.1 (u.sub.trans l)) (On.mono o₁ l) (On.mono o₂ l)
  obtain ⟨A, l', n, a⟩ := On.exists_countable_family a
  obtain ⟨l, l'⟩ := Set.union_subset_iff.1 (Set.subset_compl_comm.1 (Set.union_subset l' (u.sub.trans l)))
  obtain ⟨q, s', t', b, e'⟩ := k.exists_off (n.union V.countable) (Set.subset_compl_iff_disjoint_left.1 l') (On.mono (o false) l) (On.mono (o true) l)
  exact ⟨p, q, _, ⟨⟨u.1, u.2, u.3, Set.subset_union_right, l'⟩, fun _ => On.inl (a _), b⟩, ⟨s, t, e⟩, s', t', e'⟩

protected theorem tens : W.Regular (Y.tens X' ⊔ Y'.tens X) (Y'.tens X') := by
  classical
  obtain ⟨p, q, _, a, ⟨s, t, l, rfl, rfl⟩, s', t', l', rfl, rfl⟩ := exists_apart h k u o₁ o₂ o₃ o₄
  simp only [a.sum_tens]
  exact ⟨a.tens, s ×ˢ t' ∪ t ×ˢ s', t ×ˢ t', by grind, sup_union.symm, rfl⟩

theorem euler_tens {U : Type*} [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] (f : ShiftEquivariantMap U (Axis c → c.spectrum.N))
    {d d' : Form U} (e : ∀ x, d x = V.deg (f x) Y' - V.deg (f x) Y) (e' : ∀ x, d' x = V'.deg (f x) X' - V'.deg (f x) X) (x v : U) :
    (W.euler (Y'.tens X') - W.euler (Y.tens X' ⊔ Y'.tens X)) (f x) (f v) =
      (rk X' - rk X) * (V.euler Y' - V.euler Y) (f x) (f v) + (rk Y' - rk Y) * (V'.euler X' - V'.euler X) (f x) (f v) +
        d x * d' v + d' x * d v - 2 * ⟪d.kappa x v, d'.kappa x v⟫ := by
  classical
  obtain ⟨p, q, _, a, ⟨s, t, l, rfl, rfl⟩, s', t', l', rfl, rfl⟩ := exists_apart h k u o₁ o₂ o₃ o₄
  choose g i using fun a => (p.gas a).exists_form
  choose g' i' using fun a => (q.gas a).exists_form
  obtain rfl : d = ∑ a ∈ t \ s, rk (p.C a) • Form.comap f (g a) := by ext; simp [e, p.deg_eq, sum_sdiff_eq_sub l, i]
  obtain rfl : d' = ∑ a ∈ t' \ s', rk (q.C a) • Form.comap f (g' a) := by ext; simp [e', q.deg_eq, sum_sdiff_eq_sub l', i']
  simp only [a.sum_tens]
  rw [show a.tens.sum (s ×ˢ t') ⊔ a.tens.sum (t ×ˢ s') = a.tens.sum (s ×ˢ t' ∪ t ×ˢ s') from sup_union.symm]
  simp only [RegularDirectSum.euler_eq, RegularDirectSum.rk_eq, ← sum_sdiff_eq_sub l, ← sum_sdiff_eq_sub l']
  rw [← sum_sdiff_eq_sub (by grind), show t ×ˢ t' \ (s ×ˢ t' ∪ t ×ˢ s') = (t \ s) ×ˢ (t' \ s') by grind, sum_product]
  simp only [((p.gas _).inf (q.gas _) a.union).2, Finset.sum_apply, Form.sum_apply, map_sum, LinearMap.sum_apply, sum_inner]
  simp only [inner_sum, sum_mul_sum, sum_comm (s := t' \ s') (t := t \ s)]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  simp [Regular.cross, mixedOf_form f (d := (V.deg · (p.G m))) (q := Form.comap f (g m)) fun _ => i .., i, i', real_inner_smul_left, real_inner_smul_right,
    mixedOf_form f (d := (V'.deg · (q.G n))) (q := Form.comap f (g' n)) fun _ => i' .., rk_tens ⟨_, a.left m, a.right n⟩]
  ring

end Regular
end Vars
end GaussianFoundations.Points.Construction
