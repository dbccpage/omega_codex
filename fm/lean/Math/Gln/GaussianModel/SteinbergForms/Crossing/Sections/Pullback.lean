import Gln.GaussianModel.SteinbergForms.Crossing.Sections.LineBundleSplitting
import Gln.GaussianModel.SteinbergForms.HodgeMetric.TateLimit.Main
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Laurent Cover Filter
variable {K : Lin} [Tensor K] {R ι : Type} [MeanField R] [Fintype ι] {𝒜 : Lines K (Unit × Fin 2)} {H : Host R} {r : ℕ} {w ε : ℝ} {κ : Width}

theorem fresh {p : Prop} (h : p := by (repeat' first | apart_close | apart_step) <;> (apply Laurent.Apart.symm; repeat' first | apart_close | apart_step)) : p := h

variable (𝒜) in
structure Pullback (H : Cover.Data R) where
  ring : Op K →+* R
  line : 𝒜.Line →* H.Line
  norm (x) : ‖ring x‖ = ‖x‖
  lies {S : Set Site} {x : Op K} : On S x.graph → Lies S (ring x)
  lies_line (L) : Lies (𝒜.sites L) (line L)
  isLine {L} : 𝒜.IsLine L → H.IsLine (line L)
  width (L k) : H.width (line L) k = 𝒜.width L ((), k)
  hom_iff {L L' f} : f ∈ H.Hom (line L) (line L') ↔ ∃ x ∈ 𝒜.Hom L L', ring x = f

variable (H κ) in
def _root_.SteinbergForms.Cover.Host.Stretch : Prop :=
  ∃ φ : Width →L[ℝ] Width, Monotone φ ∧ φ 1 ≤ κ ∧ ∀ L, H.IsLine L → (H.width L).Pos → ∃ q, H.Triv L (φ (H.width L)) q

theorem _root_.SteinbergForms.Cover.Host.Stretch.exists_triv (s : H.Stretch κ) {α : Type} [MulAction Laurent.Sym α] {z : α} {L} (l : H.IsLine L)
    (le : ∀ k, H.width L k ∈ Set.Ioc 0 w) (a : L ⫫ z) : ∃ Ψ ∈ Set.Icc 0 (w • κ), ∃ q, H.Triv L Ψ q ∧ q ⫫ z := by
  obtain ⟨φ, m, one, h⟩ := s
  obtain ⟨q, t⟩ := h L l (le · |>.1)
  obtain ⟨g, e, a⟩ := a.exists_copy q
  exact ⟨_, ⟨map_zero φ ▸ m (le · |>.1.le), (m (b := w • 1) fun k => by simpa using (le k).2).trans ((map_smul ..).trans_le
    (smul_le_smul_of_nonneg_left one ((le 0).1.le.trans (le 0).2)))⟩, _, by simpa only [e] using t.smul g, a⟩

variable (H r w ε κ) in
structure Atoms (a : R) (c : ι → R) where
  (x z u h : Fin r → R)
  p : Fin r → ι → R
  sum : Commute a (∑ k, x k * z k) ∧ ∑ k, x k * z k ∈ H.S (ε • κ) ∧ 1 - ε ≤ ‖∑ k, x k * z k‖
  right (k) : z k ∈ H.S (2 • κ) ∧ Commute a (z k)
  mem (k) : u k ∈ H.S (ε • κ) ∧ ∀ o, p k o ∈ H.S (w • κ + ε • κ)
  nearly (k) : Nearly ε a c (x k) (u k) (p k) (h k)

theorem Fractions.nonempty_atoms {a : Op K} {c : ι → _} (X : Fractions 𝒜 r w ε a c) (π : Pullback 𝒜 H.toData) (s : H.Stretch κ) (pos : κ.Pos) (big : 0 < w) :
    Nonempty (Atoms H r (w + 1) ε κ (π.ring a) (π.ring <| c ·)) := by
  obtain ⟨lL, lE, off⟩ := 𝒜.isLine_mul.1 X.isLine
  have hom {L x} (m : x ∈ 𝒜.Hom 1 L) : π.ring x ∈ H.Hom 1 (π.line L) := map_one π.line ▸ π.hom_iff.2 ⟨x, m, rfl⟩
  have la : Lies X.U (π.ring a, (π.ring <| c ·)) := lies_prod.2 ⟨π.lies X.on.1, lies_pi.2 fun o => π.lies (X.on.2 o)⟩
  have ly : Lies (𝒜.sites X.L) (π.line X.L, (π.ring <| X.y ·)) := lies_prod.2 ⟨π.lies_line _, lies_pi.2 fun k => π.lies (X.lies k)⟩
  have aL : _ ⫫ _ := ⟨_, ly, la.mono X.off.1.subset_compl_right⟩
  have aE : π.line X.E ⫫ (_, _) := ⟨_, π.lies_line _, lies_prod.2 ⟨ly.mono off.subset_compl_right, la.mono X.off.2.subset_compl_right⟩⟩
  obtain ⟨Φ, narrow, e, te, ae⟩ := s.exists_triv (π.isLine lE) (fun k => π.width .. ▸ X.narrow _) aE
  obtain ⟨V, -, count, fix⟩ := Nominal.lies (e, π.line X.E, π.line X.L, π.ring a, (π.ring <| c ·), (π.ring <| X.d ·), fun k o => π.ring (X.p k o))
  obtain ⟨F, lF, wF, dF⟩ := Twigs.exists_line 𝒜 1 (count.union (𝒜.countable X.L))
  rw [Set.disjoint_union_left] at dF
  have aF : π.line F ⫫ _ := ⟨_, π.lies_line _, V, dF.1.subset_compl_right, count, fix⟩
  have lLF := 𝒜.isLine_mul.2 ⟨lL, lF, dF.2⟩
  have gen {f} (m : f ∈ H.Hom 1 (π.line X.L * π.line F)) : ∃ z : Fin r → R, (∀ k, z k ∈ H.Hom 1 (π.line F)) ∧ ∑ k, π.ring (X.y k) * z k = f := by
    rw [← map_one π.line, ← map_mul] at m
    obtain ⟨f, k, rfl⟩ := π.hom_iff.1 m
    obtain ⟨z, mz, rfl⟩ := X.gen lLF wF.ge k
    exact ⟨_, fun k => hom (mz k), by simp⟩
  have near (k) := (Nearly.map_iff π.ring π.norm).2 (X.nearly k)
  have md (k) := hom (X.mem k).1
  have mp (k o) := map_mul π.line .. ▸ hom ((X.mem k).2 o)
  have wE : (H.width (π.line X.E)).Pos := fun k => π.width .. ▸ (X.narrow _).1
  have wide (k) : H.width (π.line X.L * π.line F) k ∈ Set.Ioc 0 (w + 1) := by simp [H.width_mul, π.width, X.wide, wF]; positivity
  obtain ⟨Θ, one, f, tf, af⟩ := s.exists_triv (w := 1) (π.isLine lF) (by simp [π.width, wF]) aF
  replace lLF := map_mul π.line .. ▸ π.isLine lLF
  have small := (X.narrow 0).1.trans_le (X.narrow 0).2
  have ay (k) : π.ring (X.y k) ⫫ (π.ring a, e) := apart_prod.2 ⟨pi_apart.1 (apart_prod.1 (prod_apart.1 aL).2).1 k, pi_apart.1 (apart_prod.1 (apart_prod.1 ae).1).2.symm k⟩
  simp only [apart_prod, prod_apart] at aL aE ae aF af ay
  casesm* _ ∧ _
  obtain ⟨Ψ, le, q, tq, aq⟩ := s.exists_triv (z := (π.ring a, (π.ring <| c ·))) lLF wide (by exact fresh)
  obtain ⟨aq, cq⟩ := apart_prod.1 aq
  obtain ⟨δ, p, lt, thin⟩ := ((eventually_le_nhds small).and (eventually_all.2 fun k => (eventually_le_nhds (pos k)).and (eventually_le_nhds (mul_pos small (pos k))))).exists_gt
  obtain ⟨t, m, form, unit⟩ := tq.gen δ p
  obtain ⟨z, mz, sum⟩ : ∃ z : Fin r → R, (∀ k, z k ∈ H.S (2 • κ)) ∧ ∑ k, q * π.ring (X.y k) * f⁻¹ * z k = q * t := by
    refine Submodule.mul_induction_on m (fun t m b k => ?_) fun _ _ ⟨z, m, e⟩ ⟨z', m', e'⟩ =>
      ⟨z + z', fun k => add_mem (m k) (m' k), by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, e, e']⟩
    obtain ⟨z, mz, rfl⟩ := gen m
    exact ⟨fun k => f * z k * b, fun i => H.mul_mem (tf.mult _ (mz i)) k fun i => by have := one.2 i; simp at this ⊢; linarith [(thin i).1],
      by simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc, ← mul_assoc f⁻¹ f, inv_mul tf.unit, one_mul]⟩
  have ax (k) : q * π.ring (X.y k) * f⁻¹ ⫫ π.ring a := by have := (ay k).1; exact fresh
  obtain ⟨g, fix, az⟩ := (pi_apart.2 ax).exists_copy z
  have comm (k) := (MeanField.commute (pi_apart.1 az k)).symm
  replace sum : ∑ k, q * π.ring (X.y k) * f⁻¹ * (g • z) k = g • (q * t) := by
    rw [← sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [smul_mul' g _ (z k)]; exact congr($fix.symm k * _)
  have mult := tq.mult.mul te.mult lLF (π.isLine lE) (wide · |>.1) wE (by exact fresh) (by exact fresh)
  have units (x : R) : ‖q * e * (x * f⁻¹)‖ ≤ ‖x‖ := by
    rw [MeanField.norm_unit_mul _ (tq.unit.mul te.unit)]
    simpa [mul_assoc, inv_mul tf.unit, norm_unit tf.unit, add_comm] using MeanField.sylvester (x * f⁻¹) f
  have ce (o) : Commute (π.ring (c o)) (q * e) := MeanField.commute (pi_apart.1 (show (π.ring <| c ·) ⫫ q * e by exact fresh) o)
  refine ⟨fun k => q * π.ring (X.y k) * f⁻¹, g • z, fun k => e * π.ring (X.d k), fun k => q * e * π.ring (X.h k) * f⁻¹ * e⁻¹, fun k o => q * e * π.ring (X.p k o) * f⁻¹,
    ⟨.sum_right _ _ _ fun k _ => (MeanField.commute (ax k)).symm.mul_right (comm k), sum ▸ H.smul_mem g (H.mono form (thin · |>.2)), by rw [sum, MeanField.norm_smul]; linarith⟩,
    fun k => ⟨H.smul_mem g (mz k), comm k⟩, fun k => ⟨H.mono (te.mult _ (md k)) narrow.2, fun o => ?_⟩, fun k => ⟨?_, fun o => ?_, ?_⟩⟩
  · have : π.ring (X.p k o) ⫫ π.line F := pi_apart.1 (pi_apart.1 (Apart.symm ‹π.line F ⫫ fun k o => π.ring (X.p k o)›) k) o
    exact H.mono (tf.form mult (H.twist (mp k o) (π.isLine lF) (by exact fresh))) ((sub_le_self _ one.1).trans (add_le_add le.2 narrow.2))
  · exact (near k).unit.trans (MeanField.norm_unit_mul _ te.unit).ge
  · rw [mul_assoc (q * e), (ce o).left_comm, ← mul_assoc (π.ring _)]
    exact (units _).trans ((near k).into o)
  refine le_of_eq_of_le (congrArg _ ?_) ((units _).trans (near k).fixes)
  have : π.ring (X.d k) ⫫ f := pi_apart.1 (Apart.symm ‹f ⫫ (π.ring <| X.d ·)›) k
  have x : Commute f⁻¹ (π.ring (X.d k)) := MeanField.commute (by exact fresh)
  have y : Commute f⁻¹ (π.ring a) := MeanField.commute (by exact fresh)
  have z : Commute f⁻¹ e := MeanField.commute (by exact fresh)
  have t : Commute (π.ring a) e := MeanField.commute (by exact fresh)
  simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc, t.left_comm, ← mul_assoc e⁻¹ e, inv_mul te.unit, one_mul, z.left_comm, y.left_comm, x.eq,
    (MeanField.commute (ay k).2).left_comm]

end SteinbergForms.Sections
