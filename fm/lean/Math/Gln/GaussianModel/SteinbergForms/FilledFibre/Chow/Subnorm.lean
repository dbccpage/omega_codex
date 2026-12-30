import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.GaugePlurisubharmonicity
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.DominatingBalls
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.VertexCoordinates

noncomputable section
namespace SteinbergForms.Filling.Chow
open SteinbergRankThree.Half (Cl)
open Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} {S T : Type} {𝒜 : Subalgebra Cl (S → Cl)} {ℬ : Subalgebra Cl (T → Cl)} {𝓤 : Filter (S × S)} {φ ψ : S → ℝ}

namespace HasFlatMinorants

theorem eventually (h : HasFlatMinorants 𝒜 𝓤 φ) : ∃ C, ∀ ε > 0, ∃ U ∈ 𝓤, ∀ (y₀) (s : Finset S), ∀ᶠ k : ℝ in atTop, ∃ f ∈ 𝒜, (∀ y, ‖f y‖ ≤ (ℓ : ℝ) ^ (C * k)) ∧
    (∀ o ∈ s, ∀ y, (y, o) ∈ U → ‖f y‖ ≤ (ℓ : ℝ) ^ ((φ o + ε) * k)) ∧ (ℓ : ℝ) ^ ((φ y₀ - ε) * k) ≤ ‖f y₀‖ := by
  obtain ⟨C, h⟩ := h
  refine ⟨C + 1, fun ε p => (h _ (half_pos p)).imp fun U => .imp_right fun h y s => ?_⟩
  obtain ⟨f, m, k, q, all, near, low⟩ := h y s
  have t (a : ℝ) : Tendsto (fun l : ℝ => a * k * ⌈l / k⌉₊ / l) atTop (𝓝 a) := by
    simpa [div_div_eq_mul_div, mul_div_assoc', mul_comm k, mul_assoc] using (tendsto_nat_ceil_div_atTop.comp (tendsto_id.atTop_div_const q)).const_mul a
  filter_upwards [(t C).eventually_le_const (lt_add_one C), (t (φ y - ε / 2)).eventually_const_le (u := φ y - ε) (by linarith),
    s.eventually_all.2 fun o _ => (t (φ o + ε / 2)).eventually_le_const (u := φ o + ε) (by linarith), eventually_gt_atTop 0] with l a b c z
  simp only [div_le_iff₀ z, le_div_iff₀ z] at a b c
  have e (x : ℝ) := (Real.rpow_mul_natCast ℓ.cast_nonneg x ⌈l / k⌉₊).symm
  refine ⟨f ^ ⌈l / k⌉₊, pow_mem m _, fun y => ?_, fun o i y j => ?_, ?_⟩ <;> rw [Pi.pow_apply, norm_pow]
  exacts [by grw [all, e, rpow_le a], by grw [near o i y j, e, rpow_le (c o i)], by grw [← low, e, rpow_le b]]

theorem add (h : HasFlatMinorants 𝒜 𝓤 φ) (k : HasFlatMinorants 𝒜 𝓤 ψ) : HasFlatMinorants 𝒜 𝓤 fun y => φ y + ψ y := by
  obtain ⟨⟨C, h⟩, D, k⟩ := And.intro h.eventually k.eventually
  refine ⟨C + D, fun ε p => ?_⟩
  obtain ⟨⟨U, u, h⟩, V, v, k⟩ := And.intro (h _ (half_pos p)) (k _ (half_pos p))
  refine ⟨_, inter_mem u v, fun y s => ?_⟩
  obtain ⟨l, z, ⟨f, m, a, b, c⟩, g, m', a', b', c'⟩ := ((eventually_gt_atTop 0).and ((h y s).and (k y s))).exists
  refine ⟨_, mul_mem m m', l, z, fun y => ?_, fun o i y j => ?_, ?_⟩ <;> rw [Pi.mul_apply, norm_mul]
  exacts [mul_le_rpow (a y) (a' y), mul_le_rpow (b o i y j.1) (b' o i y j.2), by grw [← c, ← c', ← Real.rpow_add Local.Lengths.ell_pos]; exact rpow_le]

theorem const_mul (h : HasFlatMinorants 𝒜 𝓤 φ) {a : ℝ} (p : 0 ≤ a) : HasFlatMinorants 𝒜 𝓤 (a * φ ·) := by
  obtain rfl | p := p.eq_or_lt; exacts [by simpa using HasFlatMinorants.zero, by simpa using h.affine p 0]

theorem sum {ι : Type*} (s : Finset ι) {φ : ι → S → ℝ} (h : ∀ i ∈ s, HasFlatMinorants 𝒜 𝓤 (φ i)) : HasFlatMinorants 𝒜 𝓤 fun y => ∑ i ∈ s, φ i y := by
  simpa only [Finset.sum_fn] using Finset.sum_induction φ (HasFlatMinorants 𝒜 𝓤) (fun _ _ => .add) .zero h

theorem comp (h : HasFlatMinorants 𝒜 (weak 𝒜) φ) {e : T → S} (m : ∀ f ∈ 𝒜, f ∘ e ∈ ℬ) : HasFlatMinorants ℬ (weak ℬ) (φ ∘ e) := by
  classical
  have t : Tendsto (Prod.map e e) (weak ℬ) (weak 𝒜) := tendsto_iInf.2 fun f => tendsto_iInf.2 fun i => tendsto_comap_iff.2 (tendsto_comap.mono_left (iInf₂_le _ (m f i)))
  refine h.imp fun C h ε p => ?_
  obtain ⟨U, u, h⟩ := h ε p
  refine ⟨_, t u, fun y s => ?_⟩
  obtain ⟨f, i, k, q, a, b, c⟩ := h (e y) (s.image e)
  exact ⟨_, m f i, k, q, fun _ => a _, fun o j y => b _ (Finset.mem_image_of_mem e j) _, c⟩

end HasFlatMinorants

variable {U V : Set (Pt n)} {φ ψ : Pt n → ℝ} {w : Pt n → ℝ≥0}

theorem tight_le_weak : comap (Prod.map Subtype.val Subtype.val) (tight n) ≤ weak (analyticOn V) := le_iInf₂ <| by
  rintro _ ⟨f, ⟨s, a⟩, rfl⟩
  refine tendsto_iff_comap.1 (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_)
  lift ε to ℝ≥0 using p.le
  obtain ⟨⟨g, i, d, j, e⟩, C, b⟩ := And.intro (a ε p) a.exists_le
  have q : 0 < max C ε := lt_max_of_lt_right p
  filter_upwards [preimage_mem_comap (tight_near i p), preimage_mem_comap (tight_near j (div_pos p q))] with ⟨x, y⟩ (u : ‖g x - g y‖₊ < _) (v : ‖d x - d y‖₊ < _)
  have z (x : V) : d x ≠ 0 := nnnorm_pos.1 (one_pos.trans_le (e x x.2).1)
  refine mem_closedBall_zero_iff.2 (Rigid.tri (e x x.2).2 (Rigid.tri ?_ (Rigid.flip_le (e y y.2).2)))
  grw [show g x / d x - g y / d y = (g x - g y - (d x - d y) * (g y / d y)) / d x by field_simp [z x, z y]; ring, nnnorm_div, ← (e x x.2).1, div_one]
  exact Rigid.sub_le u.le ((nnnorm_mul_le_of_le v.le ((Rigid.le_iff (le_max_of_le_right (e y y.2).2)).1 (le_max_of_le_left (b y y.2)))).trans (div_mul_cancel₀ _ q.ne').le)

theorem HasFlatMinorants.smul {φ : V → ℝ} (h : HasFlatMinorants (analyticOn V) (weak (analyticOn V)) φ) (γ : SL(n, ℚ_[ℓ])) (m : ∀ z ∈ U, γ • z ∈ V) :
    HasFlatMinorants (analyticOn U) (weak (analyticOn U)) fun z => φ ⟨_, m z z.2⟩ := h.comp <| by
  rintro _ ⟨f, ⟨s, a⟩, rfl⟩
  obtain ⟨t, k⟩ := s.exists_comp (n := n) γ.1 1
  simp only [Shtuka.translate_one] at k
  exact mem_analyticOn (f := fun z => f (γ • z)) ⟨t, (k V f a).subset m⟩

theorem exists_radius {p : Pt n × Pt n → Prop} (h : ∀ᶠ x in tight n, p x) : ∀ᶠ r in 𝓝[>] 0, ∀ y z, Cells.apart y z ≤ r → p (z, y) :=
  let ⟨_, q, k⟩ := (Metric.nhds_basis_closedBall.comap _).mem_iff.1 h
  mem_of_superset (Ioo_mem_nhdsGT q) fun _ l _ _ d => k (mem_closedBall_zero_iff.2 (d.trans l.2.le))

theorem HasFlatMinorants.psh [NeZero n] (h : HasFlatMinorants (analyticOn V) (weak (analyticOn V)) (φ ·.1)) (a : V ∈ around U) : Psh U φ := by
  classical
  obtain ⟨C, h⟩ := h
  refine .of_balls a (C := C) fun ε p => ?_
  obtain ⟨W, w, h⟩ := h ε p
  obtain ⟨N, t, l⟩ := tight_le_weak w
  obtain ⟨r, k, q⟩ := ((exists_radius t).and self_mem_nhdsWithin).exists
  have i := subset_of_around a
  refine ⟨r, q, fun x m s e => ?_⟩
  obtain ⟨_, ⟨f, an, rfl⟩, c, z, all, near, low⟩ := h ⟨x, i m⟩ (s.subtype _)
  exact ⟨f, an, c, z, fun z m => all ⟨z, m⟩, fun o j z m d => near ⟨o, i (e j)⟩ (by simpa) ⟨z, i m⟩ (l (k o z d)), low⟩

variable (V φ) in
structure IsWeight : Prop where
  subnorm : HasFlatMinorants (analyticOn V) (weak (analyticOn V)) (φ ·.1)
  bdd : ∃ C, ∀ z ∈ V, |φ z| ≤ C
  same : ∀ᶠ p in weak (analyticOn V), φ p.1 = φ p.2

namespace IsWeight

theorem const (c : ℝ) : IsWeight V fun _ => c := ⟨.const c, ⟨_, fun _ _ => le_rfl⟩, by simp⟩

theorem add : IsWeight V φ → IsWeight V ψ → IsWeight V fun z => φ z + ψ z
  | ⟨a, ⟨_, b⟩, c⟩, ⟨d, ⟨_, e⟩, f⟩ => ⟨a.add d, ⟨_, fun z m => (abs_add_le ..).trans (add_le_add (b z m) (e z m))⟩, (c.and f).mono fun _ h => by rw [h.1, h.2]⟩

theorem const_mul {a : ℝ} (p : 0 ≤ a) : IsWeight V φ → IsWeight V (a * φ ·)
  | ⟨h, ⟨C, b⟩, c⟩ => ⟨h.const_mul p, ⟨|a| * C, fun z m => by grw [abs_mul, b z m]⟩, c.mono fun _ h => by rw [h]⟩

theorem sum {ι : Type*} (s : Finset ι) {φ : ι → _} (h : ∀ i ∈ s, IsWeight V (φ i)) : IsWeight V fun y => ∑ i ∈ s, φ i y := by
  simpa only [Finset.sum_fn] using Finset.sum_induction φ (IsWeight V) (fun _ _ => .add) (.const 0) h

theorem congr (h : IsWeight V φ) (e : ∀ z ∈ V, φ z = ψ z) : IsWeight V ψ :=
  ⟨by simpa [e] using h.1, h.2.imp fun _ h z m => e z m ▸ h z m, by simpa [e] using h.3⟩

theorem eventually [NeZero n] (h : IsWeight V φ) (a : Affinoid V) : ∀ᶠ r in 𝓝[>] 0, ∀ z ∈ V, ∀ y, Cells.apart z y ≤ r → y ∈ V ∧ φ y = φ z := by
  obtain ⟨N, n, l⟩ := tight_le_weak h.same
  filter_upwards [exists_radius ((tight_mem a).and n)] with r h z i y d
  exact ⟨(h z y d).1.2 i, @l (⟨y, (h z y d).1.2 i⟩, ⟨z, i⟩) (h z y d).2⟩

theorem of_nef {s : Leaf.Stage} (h : s.Nef V w) (a : Above V w) : IsWeight V fun z => lg (w z) := by
  obtain ⟨⟨t, an, e⟩, c, p, l⟩ := And.intro h a
  have same : ∀ᶠ x in weak (analyticOn V), w x.1 = w x.2 := by
    filter_upwards [t.eventually_all.2 fun f m => eventually_weak (mem_analyticOn ⟨s, an f m⟩) (r := c) p] with x h
    have this (x y : V) (h : ∀ f ∈ t, ‖f x - f y‖₊ ≤ c) : w x ≤ w y := (e x x.2).trans_le <| Finset.sup_le fun f m =>
      (Rigid.le_iff ((h f m).trans (l y y.2))).2 (e y y.2 ▸ Finset.le_sup (f := (‖· y‖₊)) m)
    exact (this _ _ h).antisymm (this _ _ fun f m => Rigid.flip_le (h f m))
  obtain ⟨C, b⟩ := (t.eventually_all.2 fun f m => let ⟨C, h⟩ := (an f m).exists_le; (eventually_ge_atTop C).mono fun _ l z m => (h z m).trans l).exists
  replace b (z) (m : z ∈ V) : lg (w z) ≤ lg C := log_le_log₂ (a.pos m) (e z m ▸ Finset.sup_le fun f i => b f i z m)
  refine ⟨⟨lg C, fun ε q => ⟨_, same, fun y _ => ?_⟩⟩, ⟨_, fun z m => abs_le_max_abs_abs (log_le_log₂ p (l z m)) (b z m)⟩, same.mono fun _ h => by rw [h]⟩
  obtain ⟨f, m, big⟩ := (Finset.le_sup_iff (a.pos y.2)).1 (e y y.2).le
  have eq (z : V) : (ℓ : ℝ) ^ lg (w z) = w z := Real.rpow_logb Local.Lengths.ell_pos Local.Lengths.ell_gt.ne' (a.pos z.2)
  have le (z : V) : ‖f z‖ ≤ (ℓ : ℝ) ^ lg (w z) := by rw [eq, e z z.2]; exact Finset.le_sup (f := (‖· z‖₊)) m
  exact ⟨_, mem_analyticOn ⟨s, an f m⟩, 1, one_pos, fun z => (le z).trans (rpow_le (by linarith [b z z.2])),
    fun o _ z (h : w z = w o) => (le z).trans (h ▸ rpow_le), le_trans rpow_le ((eq y).trans_le big)⟩

end IsWeight
end SteinbergForms.Filling.Chow
