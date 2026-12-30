import Gln.GaussianModel.MaassForms.Curve.RiemannRoch.Steps

noncomputable section

namespace Maass.Roch

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Divisor

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} (v : C.Var) {T : Frame Ω G P} {A B S X : Ω.Sub ι} {Y : Ω.Sub κ} {ε w : ℝ}

theorem Γ_le_comap {f : Mat ι κ} (h : A ≤ Y.comap f) : v.Γ T A ≤ (v.Γ T Y).comap f := (Γ_le_iff v).2 fun _ c l s =>
  map_le_iff.1 (((s.map f).mono le_rfl (map_le_iff.2 h)).le_Γ (Class.map _ c) (map_le_iff.2 (l.trans (pow_le_comap _ f))))

theorem map_Γ_le (T) (f : Mat ι κ) (A : Ω.Sub ι) : (v.Γ T A).map f ≤ v.Γ T (A.map f) := map_le_iff.2 (Γ_le_comap v (map_le_iff.1 le_rfl))

theorem Γ_inter_le {α : Type} [Finite α] (Y : α → Ω.Sub κ) (f : α → Mat ι κ) :
    v.Γ T (inter fun a => (Y a).comap (f a)) ≤ inter fun a => (v.Γ T (Y a)).comap (f a) :=
  le_inter_iff.2 fun a => Γ_le_comap v (inter_le (fun a => (Y a).comap (f a)) a)

theorem Γ_prod (T) (A : Ω.Sub ι) (Y : Ω.Sub κ) : v.Γ T (A.prod Y) = (v.Γ T A).prod (v.Γ T Y) := by
  refine le_antisymm (le_inf (Γ_le_comap v inf_le_left) (Γ_le_comap v inf_le_right)) ?_
  rw [prod_eq_sup, prod_eq_sup]
  exact sup_le ((map_Γ_le ..).trans (Γ_mono v T le_sup_left)) ((map_Γ_le ..).trans (Γ_mono v T le_sup_right))

theorem indep_Γ (i : Indep A Y) (o : On T.sitesᶜ Y) : Indep (v.Γ T A) Y :=
  i.elim fun _ h => ⟨_, on_Γ v T h.1, Set.compl_union .. ▸ On.inter o h.2⟩

section

variable (m : T ∈ v.frames)
include m

theorem Γ_pi {A : κ → Ω.Sub ι} (a : ∀ k, On T.sitesᶜ (A k)) : v.Γ T (pi A) = pi fun k => v.Γ T (A k) := by
  refine le_antisymm (Γ_inter_le ..) (Sec.le_Γ ?_ (Class.pi _ fun _ => const_Γ ..) ((Lin.Sub.pi_mono fun _ => Γ_le ..).trans (pow_right _).le))
  refine (Finset.inf_induction (p := fun X => On T.sitesᶜ X ∧ Sec T v.pt (pi fun k => v.Γ T (A k)) X) ⟨Class.top _, .of_le le_top⟩
    (fun _ x _ y => ⟨Class.inf _ x.1 y.1, by simpa using x.2.inf y.2 x.1 y.1⟩) fun k _ => ⟨Class.comap _ (a k), ?_⟩).2
  exact ((sec_Γ v m (a k)).comap (a k) _).mono (inter_le (fun k => (v.Γ T (A k)).comap (.pull (k, ·))) k) le_rfl

variable (a : On T.sitesᶜ A)
include a

theorem Γ_comap (f : Mat κ ι) : v.Γ T (A.comap f) = (v.Γ T A).comap f ⊓ (T.K 0).pow κ :=
  le_antisymm (le_inf (Γ_le_comap v le_rfl) (Γ_le ..)) ((((sec_Γ v m a).comap a f).mono inf_le_left le_rfl).le_Γ
    (Class.inf _ (Class.comap _ (const_Γ ..)) (Class.pow _ (v.const_K_zero m))) inf_le_right)

theorem Γ_inf_const (c : v.const X) (o : On T.sitesᶜ X) : v.Γ T (A ⊓ X) = v.Γ T A ⊓ X := by
  rw [Γ_inf v m a o, Γ_const v m o c, ← inf_assoc, inf_right_comm, inf_eq_left.2 (Γ_le v T A)]

theorem Γ_tens (c : v.const Y) (i : Indep A Y) (o : On T.sitesᶜ Y) : v.Γ T (A.tens Y) = (v.Γ T A).tens Y :=
  le_antisymm ((Γ_inf_const v m (Class.left _ a) (Class.right _ c) (Class.right _ o)).trans_le (inf_le_inf_right _ (Γ_inter_le ..)))
    (((sec_Γ v m a).tens (indep_Γ v i o) i o).le_Γ (Class.tens _ (const_Γ ..) c) (inf_le_left.trans ((left_mono (Γ_le ..)).trans (pow_left _).le)))

theorem rk_Γ : rk (v.Γ T A) = T.unit * v.h0 A T.width := by simpa [h0m_empty, Γ_le] using rk_Γ_marks v m a marking_empty (by simp)

theorem excess_sections_le_of_jets (p : 0 < ε) : ∃ η > 0, ∀ᶠ α in thin G, ∀ S, v.const S → S ≤ (T.K 0).pow ι →
    T.jets (α.about v.pt) S A ≤ η * α.mass → exc S (v.Γ T A) ≤ ε := by
  obtain w | w := le_or_gt T.width 0
  · exact ⟨1, one_pos, .of_forall fun _ S _ l _ => (excess_le_rk₂ ..).trans (by simp [eq_bot_of_nonpos l w, p.le])⟩
  have q := half_pos (div_pos p T.unit_pos)
  obtain ⟨δ, d, h⟩ := markedH0_le_add_of_excess v marking_empty A T.width q
  refine ⟨_, half_pos d, ?_⟩
  filter_upwards [thin_value v m a marking_empty (by simp) w q, (sec_Γ v m a).small (half_pos d), thin_mass_pos] with α e b z S s l j
  obtain ⟨V, -, big, e, -⟩ := e (S ⊔ v.Γ T A) (Class.sup _ s (const_Γ ..)) (by simp [l, Γ_le])
  rw [← div_le_iff₀ z, jets_eq l] at j
  have := h V (e.trans_le (valueExcess_sup_le.trans (by linarith)))
  rw [← div_le_div_iff_of_pos_right T.unit_pos, exc, sub_div, rk_Γ v m a, mul_div_cancel_left₀ _ T.unit_pos.ne', ← h0m_empty]
  linarith

theorem rk_map_Γ (f : Mat ι κ) : rk ((v.Γ T A).map f) / T.unit = v.h0 A T.width - v.h0 (A ⊓ ker f) T.width := by
  rw [div_eq_iff T.unit_pos.ne', mul_comm, mul_sub, ← rk_Γ v m a, ← rk_Γ v m (by in_class), Γ_inf_const v m a (by in_class) (by in_class),
    ← rk_exact f (v.Γ T A), add_sub_cancel_left]

end

theorem exists_dom (A : Ω.Sub ι) (Y : Ω.Sub κ) (w : ℝ) : ∃ T ∈ v.frames, T.width = w ∧ On T.sitesᶜ A ∧ On T.sitesᶜ Y := by
  simpa using exists_off (F := v.toGround) marking_empty A Y w

theorem h0_const (c : v.const X) (w) : v.h0 X w = max w 0 * rk X := by
  obtain ⟨T, m, rfl, a, -⟩ := exists_dom v X X w
  apply mul_left_cancel₀ T.unit_pos.ne'
  rw [← rk_Γ v m a, Γ_const v m a c, rk_inf_pow (indep_K a 0), T.rk_K, mass_zero, sub_zero]; ring

theorem h0_exact (A : Ω.Sub ι) (f : Mat ι κ) (w) : v.h0 A w ≤ v.h0 (A ⊓ ker f) w + v.h0 (A.map f) w := by
  obtain ⟨T, m, rfl, a, -⟩ := exists_dom v A A w
  rw [← sub_le_iff_le_add', ← rk_map_Γ v m a, div_le_iff₀' T.unit_pos, ← rk_Γ v m (Class.map _ a)]
  exact rk_mono (map_Γ_le ..)

theorem h0_prod (A : Ω.Sub ι) (Y : Ω.Sub κ) (w) : v.h0 (A.prod Y) w = v.h0 A w + v.h0 Y w := by
  obtain ⟨T, m, rfl, a, b⟩ := exists_dom v A Y w
  apply mul_left_cancel₀ T.unit_pos.ne'
  rw [← rk_Γ v m (Class.prod _ a b), Γ_prod, rk_prod, rk_Γ v m a, rk_Γ v m b, mul_add]

def defect (A : Ω.Sub ι) (w : ℝ) : ℝ := w * rk A - v.h0 A w

theorem defect_mono (a : v.field A) : Monotone (defect v A) := fun _ _ l => by
  simpa only [defect, h0m_empty] using monotone_defect v marking_empty a l

theorem defect_nonneg (a : v.field A) (p : 0 ≤ w) : 0 ≤ defect v A w :=
  le_trans (by simp [defect, ← h0m_empty, h0m_of_nonpos]) (defect_mono v a p)

theorem defect_const (c : v.const X) (w) : defect v X w ≤ 0 := by rw [defect, h0_const v c, sub_nonpos]; gcongr <;> simp

theorem defect_sup_inf (A B : Ω.Sub ι) (w) : defect v (A ⊔ B) w + defect v (A ⊓ B) w ≤ defect v A w + defect v B w := by
  simp only [defect, ← h0m_empty]; linear_combination h0m_sup_inf v marking_empty A B w + w * rk_sup_add_inf A B

theorem defect_exact (A : Ω.Sub ι) (f : Mat ι κ) (w) : defect v (A ⊓ ker f) w + defect v (A.map f) w ≤ defect v A w := by
  simp only [defect]; linear_combination h0_exact v A f w + w * rk_exact f A

theorem defect_prod (A : Ω.Sub ι) (Y : Ω.Sub κ) (w) : defect v (A.prod Y) w = defect v A w + defect v Y w := by
  simp only [defect, h0_prod, rk_prod]; ring

theorem defect_map (a : v.field A) (f : Mat ι κ) (p : 0 ≤ w) : defect v (A.map f) w ≤ defect v A w :=
  le_of_add_le_of_nonneg_right (defect_exact v A f w) (defect_nonneg v (by in_class) p)

theorem defect_inf (a : v.field A) (b : v.field B) (p : 0 ≤ w) : defect v (A ⊓ B) w ≤ defect v A w + defect v B w :=
  le_of_add_le_of_nonneg_right (defect_sup_inf v A B w) (defect_nonneg v (by in_class) p)

theorem defect_comap (a : v.field A) (f : Mat κ ι) (p : 0 ≤ w) : defect v (A.comap f) w ≤ defect v A w := by
  have e : A.comap f = ((⊤ : Ω.Sub κ).prod A ⊓ map (.pair 1 f) ⊤).map .fst := by
    rw [inf_comm, ← map_comap_eq, comap_pair_prod, Lin.Sub.map_map]; ext; simp
  rw [e]
  refine (defect_map v (by in_class) _ p).trans ((defect_inf v (by in_class) (by in_class) p).trans ?_)
  rw [defect_prod]
  linarith [defect_const v (X := (⊤ : Ω.Sub κ)) (Class.top _) w, defect_const v (X := map (.pair 1 f) (⊤ : Ω.Sub κ)) (ι := κ ⊕ ι) (by in_class) w]

theorem defect_le {h : ℝ} (a : v.field A) (l : ∃ᶠ w in atTop, defect v A w ≤ h) (w) : defect v A w ≤ h :=
  (frequently_atTop.1 l w).elim fun _ k => (defect_mono v a k.1).trans k.2

theorem bdd_defect {h : ℝ} (a : v.field A) (l : ∀ w ≥ 0, defect v A w ≤ h) : v.field A ∧ BddAbove (.range (defect v A)) :=
  ⟨a, h, Set.forall_mem_range.2 (defect_le v a ((eventually_ge_atTop 0).mono l).frequently)⟩

theorem defect_K (m : T ∈ v.frames) (p : 0 ≤ T.width) (ψ : Profile G) (q : 0 ≤ w) :
    defect v (T.K (ψ.about v.pt)) w ≤ T.unit * (ψ.mass * T.width + C.bound * ∫ g, ψ g ^ 2) := by
  have := T.unit_pos; have := C.bound_nonneg; have := ψ.mass_nonneg
  obtain h | h := le_total T.width ψ.mass
  · rw [T.K_eq_bot.2 (by simpa)]; exact (defect_const v (Class.bot _) w).trans (by positivity)
  obtain ⟨T', m', rfl, d⟩ := v.exists_frame w T.countable
  have a := rk_mono ((D_le_diag v).trans ((sec_diag v m m' d.symm ψ).le_Γ (const_diag v m m' ψ) (by simpa using (diag_le v).trans inf_le_right)))
  have b := (rk_le_rk_add_excess _ _).trans (add_le_add a (Curve.excess_diagonal_le₂ m.1 m'.1 d.symm ψ (E := 0) (E' := 0) (by simpa) (by simpa)))
  rw [rk_Γ v m' (On.compl (T.on_K _) d), (On.indep (T.on_K 0) (T'.on_K 0) d.symm).rk_inf, T.rk_K_of_le (by simpa), T'.rk_K_of_le (by simpa),
    mass_zero] at b
  rw [defect, T.rk_K_of_le (by simpa), mass_about, ← mul_le_mul_iff_right₀ T'.unit_pos]; linarith

theorem const_of_defect (h : ∀ w, defect v A w ≤ 0) : v.const A := v.const.closed.of_dist fun ε p => by
  obtain ⟨E, r, e, -⟩ := v.exists_div 0 zero_le_one
  obtain ⟨R, cR, o⟩ := exists_on A
  obtain ⟨T, m, w, d⟩ := v.exists_frame E.mass cR
  have a := On.compl o d
  obtain ⟨α, k, z, s⟩ := ((thin_cut (one_pos.trans_eq e.symm)).and (thin_mass_pos.and ((sec_Γ v m a).small (div_pos p four_pos)))).exists
  have b := r.mono (cut_le E α)
  generalize cut E α = B at *
  rw [← w] at k
  obtain ⟨c, i, new⟩ := v.rich.exists_cancel (Class.bot _) (v.const_K m b) (bot_lt_iff_ne_bot.2 (T.K_eq_bot.not.2 (by linarith)))
    T.countable (by simp) (T.on_K B) cR
  have f : On c.newᶜ (v.Γ T A) := On.compl (on_Γ v T o) (c.disjoint.symm.union_right new)
  have ex {X} (x : On R X) : exc (c.down (v.Γ T A)) X = exc (v.Γ T A ⊓ (T.K B).pow ι) X / (T.unit * α.mass) := by
    rw [c.excess_down_left_eq_div f (On.compl x (d.union_left new)), pow_bot, sup_bot_eq, rk_bot, sub_zero, rk_K_cut k]
  have x : exc (c.down (v.Γ T A)) A ≤ ε / 4 := by
    rw [ex o, ← excess_sup_kernel_eq_of_le_kernel v b k inf_le_right a]; exact (valueExcess_mono inf_le_left le_rfl).trans s
  have y : rk A ≤ exc (c.down (v.Γ T A)) ⊥ := by
    rw [ex (Class.bot _), excess_bot₂, ← Γ_sub v m a b, rk_Γ v (v.sub_mem m b) a, Frame.sub_unit, mul_div_mul_left _ _ T.unit_pos.ne', Frame.sub_width,
      ← k, add_sub_cancel_left, le_div_iff₀' z]
    exact sub_nonpos.1 (h _)
  refine ⟨_, i.down (Class.bot _) (const_Γ v T A), ?_⟩
  rw [excess_bot₂] at y; rw [dist_comm, dist_eq_two_mul_excess]; linarith

omit v in
theorem le_h0_value (C : Curve Ω G P) {s : Set (Divisor G P)} (u : Divisor.Uniform s) (W : ℝ) {η : ℝ} (p : 0 < η) :
    ∀ᶠ α in thin G, ∀ (v : C.Var), ∀ T ∈ v.frames, T.width ≤ W → ∀ E ∈ s, v.Div E → E.mass + α.mass = T.width →
    ∀ (ι : Type) [Finite ι] (S Y : Ω.Sub ι), v.const S → v.const Y → On T.sitesᶜ Y → S ≤ Y ⊓ (T.K 0).pow ι →
      α.mass * (rk S - η * T.unit * rk Y) ≤ v.h0 (value v T α E S) T.width := by
  filter_upwards [C.excess_move_zeros_le (u.union (.of_finite (Set.finite_singleton 0))) (W + W) p] with α h v T m l E i b e ι _ S Y s y o le
  obtain ⟨R, c, oS, oY, oV, oT⟩ := Site.exists_large ((eventually_on S).and ((eventually_on Y).and
    ((eventually_on (value v T α E S)).and (Site.eventually_subset T.countable))))
  obtain ⟨T', m', w, f⟩ := v.exists_frame T.width c
  have d := (f.mono_right oT).symm
  have := v.const_K m b; have := v.const_K_zero m'
  obtain ⟨Z, k, z, sec, big⟩ := exists_mul v m m' d b e w.symm s (On.compl oS f) (Y := Y ⊓ (T.K E ⊓ T'.K 0).pow ι) (by in_class)
    (inf_le_right.trans (pow_mono inf_le_left))
  have a := rk_mono (sec.le_Γ z (k.trans (inf_le_right.trans (pow_mono inf_le_right))))
  rw [rk_Γ v m' (On.compl oV f), w] at a
  have h := h T m.1 T' m'.1 d (by linarith) 0 (.inr rfl) E (.inl i) E (.inl i) 0 (.inr rfl) (add_comm ..).le α.mass ⟨α.mass_nonneg, le_rfl⟩ e.le
    (by simp [w, ← e])
  have x : S ⊓ (T'.K E).pow ι ≤ Y ⊓ (T.K 0 ⊓ T'.K E).pow ι := by rw [pow_inf, ← inf_assoc]; gcongr
  have := (excess_mono₃ x le_rfl).trans ((excess_diag_le_rk_mul v o (On.compl oY f) ..).trans (mul_le_mul_of_nonneg_left h (rk_nonneg Y)))
  rw [← mul_le_mul_iff_right₀ T'.unit_pos]; linarith

theorem cost_markedH0_sub_mono {M N : Marking Ω G P ι} {E : Divisor G P} (k : v.IsMarking M) (n : v.IsMarking N) (d : v.Div E) (free : ∀ m ∈ M, Disjoint m.1 E)
    (below : ∀ m ∈ N, m.1 ≤ E) (l : A ≤ B) {w'} (h : w ≤ w') : v.h0m M A w - v.h0m (M ∪ N) A w ≤ v.h0m M B w' - v.h0m (M ∪ N) B w' ∧
      v.h0m (M ∪ N) A w - v.h0m M A (w - E.mass) ≤ v.h0m (M ∪ N) B w' - v.h0m M B (w' - E.mass) := by
  have u := marking_union k n
  have key {T A} (m : T ∈ v.frames) (a : On T.sitesᶜ A) (o : ∀ m ∈ M ∪ N, On T.sitesᶜ m.2) :
      T.unit * (v.h0m M A T.width - v.h0m (M ∪ N) A T.width) = exc (v.Γ T A ⊓ T.marks M) (T.marks N) ∧
      T.unit * (v.h0m (M ∪ N) A T.width - v.h0m M A (T.width - E.mass)) = exc (v.Γ T A ⊓ T.marks (M ∪ N)) ((T.K E).pow ι) := by
    have o' m i := o m (.inl i)
    simp only [mul_sub, ← rk_Γ_marks v m a u o, ← rk_Γ_marks v m a k o', ← rk_Γ_marks_inf v m a k o' d free, excess_eq_rank_sub_rank_inf₂, marks_union, inf_assoc,
      inf_eq_right.2 (K_le_marks (T := T) below), and_self]
  obtain ⟨D, -, i⟩ := exists_above u
  obtain ⟨F, r, e, f⟩ := v.exists_div (D + E) (sub_nonneg.2 h)
  rw [disjoint_add_right] at f
  have j m h := f.1.symm.mono_left (i m h)
  obtain ⟨T, m, rfl, a, b, o⟩ := exists_off u A B w'
  have x := key (v.sub_mem m r) a o
  rw [Frame.sub_unit, Frame.sub_width, e, sub_sub_cancel, Γ_marks_sub v m a o r j, Γ_marks_sub v m a (fun m i => o m (.inl i)) r fun m i => j m (.inl i),
    marks_sub (fun m i => o m (.inr i)) fun m i => j m (.inr i), Frame.sub_K, add_comm F, T.K_add f.2.symm, pow_inf,
    excess_inf_of_le₂ inf_le_right, excess_inf_of_le₂ inf_le_right] at x
  constructor <;> rw [← mul_le_mul_iff_right₀ T.unit_pos] <;> simp only [x, key m b o] <;>
    exact excess_mono₃ (inf_le_left.trans (inf_le_inf_right _ (Γ_mono v T l))) le_rfl

end Maass.Roch
