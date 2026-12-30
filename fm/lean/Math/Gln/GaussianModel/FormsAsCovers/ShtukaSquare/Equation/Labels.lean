import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Liouville
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Composition
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Labels
namespace FormsAsCovers.Blur.Equation
open Curves Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Curves.Jets (share share₂)
open Maass (Profile)
open scoped Pointwise

variable {E : Type} [VField E] {η δ r M M' : ℝ} {Λ Λ' : E} {n : ℕ} {B B' Q : Set (V n)} {s : Finset ℕ} {x : ℕ → V n} {f g : V n → ℝ} {ν : Measure (V n)}

theorem far_integral (h : Curves.Far B δ ν) (m : Measurable f) (p : ∀ a, f a ∈ Icc 0 r) {u} (mem : u ∈ B) : ∫ a, f a ∂ν ≤ ∫ a, f (a + u) ∂ν + δ * r := by
  have := h.prob
  have hlayerCake {f : V n → ℝ} (m : Measurable f) (p : ∀ a, f a ∈ Icc 0 r) := (Integrable.of_mem_Icc (μ := ν) 0 r m.aemeasurable (.of_forall p)).integral_eq_integral_Ioc_meas_le
    (.of_forall (p · |>.1)) (.of_forall (p · |>.2))
  have int (f : V n → ℝ) : IntegrableOn (fun t => ν.real {a | t ≤ f a}) (Ioc 0 r) :=
    (Antitone.intervalIntegrable (u := fun t => ν.real {a | t ≤ f a}) fun _ _ l => measureReal_mono (μ := ν) (fun _ k => le_trans l k) (measure_ne_top ν _)).1
  have c : IntegrableOn (fun _ => δ) (Ioc 0 r) := integrableOn_const (by simp)
  rw [hlayerCake m p, hlayerCake (f := fun a => f (a + u)) (m.comp (measurable_add_const u)) fun _ => p _]
  refine (integral_mono (int f) ((int fun a => f (a + u)).add c) fun t => h.le (m measurableSet_Ici) u mem).trans ?_
  rw [integral_add' (int _) c]; simp [(p 0).1.trans (p 0).2, mul_comm]

theorem continuous_setIntegral (c : IsCompact Q) {F : V n → V n → ℝ} (h : Continuous F.uncurry) : Continuous fun a => ∫ u in Q, F a u :=
  continuous_parametric_integral_of_continuous h c

theorem total_mono (c : IsCompact Q) (cf : Continuous f) (cg : Continuous g) {w} (l : ∀ i ∈ s, ∀ u ∈ Q, f (w + x i + u) ≤ g (w + x i + u)) :
    total Q s x w f ≤ total Q s x w g :=
  Finset.sum_le_sum fun i m => setIntegral_mono_on (integrableOn c (by fun_prop)) (integrableOn c (by fun_prop)) c.measurableSet (l i m)

theorem total_const (w) (r : ℝ) : total Q s x w (fun _ => r) = s.card * volume.real Q * r := by simp [total, mul_assoc]
theorem total_mul (w) (r : ℝ) : total Q s x w (r * f ·) = r * total Q s x w f := by simp [total, integral_const_mul, Finset.mul_sum]

theorem total_sub (c : IsCompact Q) (cf : Continuous f) (cg : Continuous g) (w) : total Q s x w (fun a => f a - g a) = total Q s x w f - total Q s x w g := by
  simp only [total, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => integral_sub (integrableOn c (by fun_prop)) (integrableOn c (by fun_prop))

theorem continuous_total (c : IsCompact Q) {F : V n → V n → ℝ} (h : Continuous F.uncurry) (w) : Continuous fun a => total Q s x w (F a) :=
  continuous_finsetSum _ fun _ _ => continuous_setIntegral c (h.comp (continuous_id.prodMap (continuous_const_add _)))

theorem total_swap (c : IsCompact Q) {F : V n → V n → ℝ} (h : Continuous F.uncurry) (y w w') :
    total Q s y w' (fun b => total Q s x w (F b)) = total Q s x w fun a => total Q s y w' (F · a) := by
  have k (i j) : Continuous (Function.uncurry fun u v => F (w' + y i + u) (w + x j + v)) := h.comp ((continuous_const_add _).prodMap (continuous_const_add _))
  simp only [total]
  rw [Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => integrableOn c (continuous_setIntegral c (k i j)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => .trans (Finset.sum_congr rfl fun i _ => integral_integral_swap ?_)
    (integral_finsetSum _ fun i _ => integrableOn c (continuous_setIntegral c (by exact (k i j).comp continuous_swap))).symm
  rw [Measure.prod_restrict]; exact (k i j).continuousOn.integrableOn_compact (c.prod c)

structure Spread (B Q : Set (V n)) (M : ℝ) (s : Finset ℕ) (x : ℕ → V n) : Prop extends Cells B Q s x where
  vol : M ≤ s.card * volume.real Q

theorem Level.le (h : Level B Q δ M r f) (p : 0 ≤ r) (q : 0 < δ) (c : Spread B Q (M / δ) s x) (w w') :
    total Q s x w f ≤ total Q s x w' f + s.card * volume.real Q * (4 * δ * r) := by
  obtain ⟨m, h⟩ := h
  linear_combination (abs_le.1 (h s x w c.1)).2 + (abs_le.1 (h s x w' c.1)).1 + 2 * r * (div_le_iff₀ q).1 c.vol

variable [NeZero n] {α α' : Profile (FarGroup n)} {W : ℝ} {J : Jets E α W} {J' : Jets E α' W} {Z : (lin E).Sub Unit}

variable (J η δ M B Q) in
def Full : Prop := ∀ Z Λ, On J.frame.sitesᶜ Z → IsLattice (J.N ⊓ Z) Λ → ∀ s x w, Spread B Q M s x →
  s.card * volume.real Q * (size η Λ / rk J.N - δ * rk Z) ≤ total Q s x w (J.share η Λ)

theorem Full.move (h : Full η δ M B Q J) (g) : Full η δ M B Q (J.move g) := fun Z Λ o l => by
  obtain ⟨Z, rfl⟩ := MulAction.surjective g Z
  obtain ⟨Λ, rfl⟩ := MulAction.surjective g Λ
  have k := h Z Λ (on_iff_lies.2 (by simpa [Curves.Jets.move, ← Equiv.image_compl, image_image] using (on_iff_lies.1 o).image g⁻¹))
    ⟨by simpa using l.int, (perm g).le_iff.1 (by simpa using! l.le)⟩
  simpa [total, share, length_smul] using k

variable [P : Fact (0 < η)]

theorem Even.full (h : Even J η δ M B Q) (sound : J.Sound η δ ν) (far : Curves.Far B δ ν) (q : 0 < δ) : Full η (6 * δ) (M / δ) B Q J := fun Z Λ o l s x w c => by
  have := far.prob
  have := isFiniteMeasure_restrict.2 (c.compact.measure_ne_top (μ := volume))
  have mem (a) : J.share η Λ a ∈ Icc 0 (rk Z) := ⟨J.share_nonneg .., J.share_le o l.le a⟩
  have int (i) : Integrable (Function.uncurry fun a u => J.share η Λ (a + x i + u)) (ν.prod (volume.restrict Q)) :=
    .of_mem_Icc 0 (rk Z) (Continuous.aemeasurable (by fun_prop)) (.of_forall fun _ => mem _)
  have one := integral_mono (integrable_finsetSum s fun i _ => (int i).integral_prod_left) (integrable_const _) fun a => (h Z Λ o l).le (rk_nonneg Z) q c a w
  have two (i) (m : i ∈ s) := setIntegral_mono_on (integrable_const _) (int i).integral_prod_right c.compact.measurableSet fun u k =>
    (sub_le_iff_le_add.2 (far_integral far (J.continuous_share Λ).measurable mem (c.sub i m u k))).trans_eq (by simp [add_assoc])
  rw [integral_finsetSum _ fun i _ => (int i).integral_prod_left] at one
  replace one := (s.card_nsmul_le_sum _ _ fun i m => (two i m).trans (integral_integral_swap (int i)).ge).trans one
  simp only [integral_const, measureReal_restrict_apply_univ, probReal_univ, smul_eq_mul, nsmul_eq_mul] at one
  have k := sound Z Λ o l
  rw [size]; linear_combination one + s.card * volume.real Q * k

theorem share₂_nonneg (Λ a b) : 0 ≤ J.share₂ J' η Λ a b := div_nonneg length_nonneg (mul_pos J.unit_pos J'.unit_pos).le

theorem exists_value₂ (d : Disjoint J.frame.sites J'.frame.sites) (o : On (J.frame.sites ∪ J'.frame.sites)ᶜ Z) (l : IsLattice (J.N ⊓ J'.N ⊓ Z) Λ) (a) :
    ∃ Z' Λ', On J'.frame.sitesᶜ Z' ∧ IsLattice (J'.N ⊓ Z') Λ' ∧ rk Z' = J.unit * rk Z ∧ size η Λ' = J.unit * J.share η Λ a ∧
      J'.share η Λ' = (J.unit * J.share₂ J' η Λ a ·) := by
  obtain ⟨Z', Λ', o', r, l', e⟩ := J.exists_value (η := η) J'.frame.countable d o J'.on_N l a
  have := J.unit_pos
  refine ⟨Z', Λ', o', l', r, ?_, funext fun b => ?_⟩
  · rw [size, e ⊥ (Class.bot _), sup_bot_eq, share]; field
  rw [share, e _ (J'.on_K b), share₂]; field

theorem Full.second (h : Full η δ M B Q J') (d : Disjoint J.frame.sites J'.frame.sites) (o : On (J.frame.sites ∪ J'.frame.sites)ᶜ Z)
    (l : IsLattice (J.N ⊓ J'.N ⊓ Z) Λ) (c : Spread B Q M s x) (a w) :
    s.card * volume.real Q * (J.share η Λ a / rk J'.N - δ * rk Z) ≤ total Q s x w (J.share₂ J' η Λ a) := by
  obtain ⟨Z', Λ', o', l', r, e, f⟩ := exists_value₂ (η := η) d o l a
  have k := h Z' Λ' o' l' s x w c
  rw [r, e, f, total_mul] at k
  exact le_of_mul_le_mul_left (by linear_combination k) J.unit_pos

theorem Full.sees (h : Full η (1 / 4) M B Q J) (p : 0 < M) (c : Spread B Q M s x) (w) : Sees η Q J s x w := by
  have pos := p.trans_le c.vol
  refine ⟨by simpa using pos_of_mul_pos_left pos measureReal_nonneg, pos_of_mul_pos_right pos (by simp), fun Λ l big => lt_of_lt_of_le ?_ (h ⊤ Λ (Class.top _) (by simpa) s x w c)⟩
  grw [← big, show rk (⊤ : (lin E).Sub Unit) = 1 by simp, div_right_comm, div_self J.N_pos.ne']; exacts [by linarith, rk_nonneg _]

set_option maxHeartbeats 600000 in
theorem labels {k l : ℕ} {y t : ℕ → V n} (h : Full η (1 / 4) M B Q J) (h' : Full η (6 * δ) (M' / δ) B Q J')
    (even : ∀ g, Disjoint J'.frame.sites (J'.move g).frame.sites → Even₂ J' (J'.move g) η δ M' B Q) (hM : 0 < M) (q : 0 < δ)
    (large : J.Large J' η r Λ) (large' : J.Large J' η r Λ') (pr : 0 < r) (cx : Spread B Q (M' / δ) (.range l) x) (ct : Cells B Q (.range l) t)
    (cy : Cells B Q (.range l) y) (hk : M ≤ k * volume.real Q) (hl : 2 * k < l)
    (small : ∀ j < l, ∀ e ∈ Q, ∃ w b, ∀ i < l, ∫ u' in Q, ∫ u in Q,
      (J.share₂ J' η Λ (w + y i + u) (b + x i + u') + J.share₂ J' η Λ' (w + y i + u) (b + x i + u' + (t j + e))) ≤ volume.real Q ^ 2 / 64) :
    1 / (1024 * k) ≤ 9 * r ^ 2 + 16 * δ := by
  classical
  obtain ⟨S, cS, oS⟩ := exists_lies Λ
  obtain ⟨S', cS', oS'⟩ := exists_lies Λ'
  obtain ⟨g, fix, new⟩ := exists_fresh J.frame.countable ((cS.union J'.frame.countable).mono (sdiff_subset (t := J.frame.sites))) (cS'.union J'.frame.countable) disjoint_sdiff_right
  have own : J'.frame.sites ⊆ (S ∪ J'.frame.sites) \ J.frame.sites := subset_sdiff.2 ⟨subset_union_right, large.disjoint.symm⟩
  have d : Disjoint J'.frame.sites (J'.move g).frame.sites := new.mono own (image_mono subset_union_right)
  have d' : Disjoint J.frame.sites (g '' J'.frame.sites) := disjoint_right.2 (forall_mem_image.2 fun x m i => large.disjoint.notMem_of_mem_right m (g.injective (fix _ i) ▸ i))
  have same {X : (lin E).Sub Unit} (o : On J.frame.sites X) : perm g X = X := (on_iff_lies.1 o).fixed fix
  have copy (a b) : J.share₂ (J'.move g) η (g • Λ') a b = J.share₂ J' η Λ' a b := by
    rw [share₂, share₂, ← length_smul g (a := Λ')]; simp [same (J.on_K a)]
  obtain ⟨I, lat, big, cells⟩ := compose (B := B) (J'' := J'.move g) (Λ' := g • Λ') (U := Q) large
    ⟨⟨int_smul g large'.int, by simpa [same J.on_N] using (perm g).mono large'.le⟩, d', by rw [← size, size_smul]; simpa using! large'.large⟩ d
    (oS.mono fun x m i => new.notMem_of_mem_left ⟨.inl m, d'.notMem_of_mem_right i⟩ (image_mono subset_union_right i))
    ((oS'.image g).mono (new.mono own (image_mono subset_union_left)).subset_compl_left) pr
  have off : On (J'.frame.sites ∪ (J'.move g).frame.sites)ᶜ J.N := on_mono J.on_N (large.disjoint.union_right d').subset_compl_right
  have pos := J.N_pos
  have pos' := J'.N_pos
  have cQ := cy.compact
  have vol := pos_of_mul_pos_right (hM.trans_le hk) k.cast_nonneg
  have pk := pos_of_mul_pos_left (hM.trans_le hk) vol.le
  have pl : 0 < l := by omega
  have top (a b) : J'.share₂ (J'.move g) η I a b ≤ rk J.N := by
    obtain ⟨Z, Λ, o, l, r, -, e⟩ := exists_value₂ (η := η) d off lat a
    exact le_of_mul_le_mul_left (by simpa only [e, r] using (J'.move g).share_le (η := η) o l.le b) J'.unit_pos
  have upper (j) (m : j < l) (e) (me : e ∈ Q) : total Q (.range l) x 0 (fun a => J'.share₂ (J'.move g) η I a (a + (t j + e))) ≤
      l * volume.real Q * (rk J.N * (1 - 1 / (1024 * k) + 4 * δ)) := by
    obtain ⟨w, b, small⟩ := small j m e me
    generalize t j + e = e at small
    obtain ⟨τ, pτ, eτ⟩ : ∃ τ > 0, τ = rk J.N / (256 * k) := ⟨_, by positivity, rfl⟩
    let F (i) (u' : V n) := ∫ u in Q, (J.share₂ J' η Λ (w + y i + u) (b + x i + u') + J.share₂ J' η Λ' (w + y i + u) (b + x i + u' + e))
    let φ (i) (u : V n) := J'.share₂ (J'.move g) η I (b + x i + u) (b + x i + u + e)
    let poor (i) := ∃ u, F i u ≤ volume.real Q / 32 ∧ rk J.N - φ i u ≤ τ
    have few : ((Finset.range l).filter poor).card ≤ k := le_of_not_ge fun many => by
      obtain ⟨s, mem, rfl⟩ := Finset.exists_subset_card_eq many
      have le := cy.mono (mem.trans (Finset.filter_subset ..))
      replace mem (i) (m : i ∈ s) := (Finset.mem_filter.1 (mem m)).2
      choose! u low cheap using mem
      exact cells s y w (fun i => b + x i + u i) (fun i => b + x i + u i + e) le (by simpa only [copy] using low) (eτ ▸ cheap) (h.sees hM ⟨le, hk⟩ w)
    have cell (i) (m : i ∈ Finset.range l) : ∫ u in Q, φ i u ≤ volume.real Q * (rk J.N - τ / 2) + (if poor i then 1 else 0) * (volume.real Q * τ / 2) := by
      have iφ : IntegrableOn (φ i) Q := integrableOn cQ (by fun_prop)
      have iF : IntegrableOn (F i) Q := integrableOn cQ (continuous_setIntegral cQ (by fun_prop))
      have const (r : ℝ) := integrableOn cQ (continuous_const (y := r))
      split_ifs with p
      · exact (integral_mono iφ (const _) fun _ => top ..).trans (by simp; linarith)
      refine (integral_mono iφ ((const (rk J.N - τ)).add (iF.const_mul (32 * τ / volume.real Q))) fun u => ?_).trans ?_
      · rw [Pi.add_apply]
        obtain a | a := not_and_or.1 (not_exists.1 p u)
        · grw [← (not_le.1 a).le]; exact (top ..).trans_eq (by field)
        have : 0 ≤ F i u := integral_nonneg fun _ => add_nonneg (share₂_nonneg ..) (share₂_nonneg ..)
        exact le_add_of_le_of_nonneg (by linarith) (by positivity)
      grw [integral_add' (const _) (iF.const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul, show ∫ u in Q, F i u ≤ _ from small i (Finset.mem_range.1 m)]
      apply le_of_eq; field
    refine ((even g d _ I off lat e).le pos.le q cx 0 b).trans ?_
    grw [total, Finset.sum_le_sum cell, Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_mul, Finset.sum_boole, few, Finset.card_range, nsmul_eq_mul]
    have twice : 2 * (k : ℝ) ≤ l := mod_cast hl.le
    linear_combination volume.real Q * τ / 4 * twice - l * volume.real Q / 4 * eτ
  have cont : Continuous (Function.uncurry fun d a => J'.share₂ (J'.move g) η I a (a + d)) := by fun_prop
  have one := total_mono (s := .range l) (x := t) (w := 0) cQ (continuous_total (s := .range l) (x := x) cQ cont 0) continuous_const fun j m e me => by
    rw [zero_add]; exact upper j (Finset.mem_range.1 m) e me
  rw [total_swap cQ cont, total_const] at one
  replace one := le_trans (total_mono (f := fun a => l * volume.real Q * ((rk J'.N)⁻¹ * J'.share η I a - 6 * δ * rk J.N)) cQ (by fun_prop)
    (continuous_total cQ (by fun_prop) 0) fun i _ u _ => by
      simpa [total, add_assoc, div_eq_inv_mul] using (h'.move g).second d off lat ⟨ct, cx.vol⟩ (0 + x i + u) (0 + x i + u)) one
  have two := h' ((J'.move g).N ⊓ J.N) I (Class.inf (On _) (on_mono (J'.move g).on_N d.subset_compl_left) (on_mono off (by simp))) (by rwa [← inf_assoc]) _ x 0 cx
  rw [Indep.rk_inf ⟨_, (J'.move g).on_N, on_mono off (by simp)⟩, show rk (J'.move g).N = rk J'.N by simp] at two
  rw [total_mul, total_sub cQ (by fun_prop) continuous_const, total_mul, total_const] at one
  grw [← two, ← big, Finset.card_range, show rk (J'.move g).N = rk J'.N by simp] at one
  refine le_of_mul_le_mul_left ?_ (show 0 < (l * volume.real Q) ^ 2 * rk J.N by positivity)
  linear_combination (norm := (apply le_of_eq; field)) one

end FormsAsCovers.Blur.Equation
