import Gln.GaussianModel.RankTwo.Square.Defs

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations Filter Topology MeasureTheory Set Real
variable {φ ψ χ : Posn → ℝ} {s t σ ξ ξ' : Posn} {a b c ℓ ℓ' h h' δ ε : ℝ} {α : Type*}

theorem isProfile_comp_out : IsProfile (φ ∘ posFlow.out) ↔ Profile φ :=
  have i := posFlow.measurePreserving_out.integrable_comp_emb posFlow.homeomorph.measurableEmbedding (g := φ)
  ⟨fun h => ⟨fun ξ => h.1 (posFlow.of ξ), i.1 h.2, h.3.comp_homeomorph posFlow.homeomorph.symm⟩, fun h => ⟨fun _ => h.1 _, i.2 h.2, h.3.comp_homeomorph posFlow.homeomorph⟩⟩

@[simp] theorem mass_comp_out : Rules.mass (φ ∘ posFlow.out) = mass φ := posFlow.integral_out φ
@[simp] theorem comass_comp_out : Rules.comass (φ ∘ posFlow.out) = comass φ := posFlow.integral_out fun σ => exp σ.1 * φ σ
theorem dist_comp_out_eq_integral : posFlow.dist₁ (φ ∘ posFlow.out) (ψ ∘ posFlow.out) = ∫ σ, |φ σ - ψ σ| := posFlow.integral_out fun σ => |φ σ - ψ σ|
theorem shift_comp_out (t) : shift t φ ∘ posFlow.out = posFlow.shift (posFlow.of t) (φ ∘ posFlow.out) := by ext; simp [shift, Flow.shift, sub_eq_add_neg]
theorem adj_comp_out : adj φ ∘ posFlow.out = posFlow.adj (φ ∘ posFlow.out) := by ext; simp [adj, Flow.adj, Flow.exp, exp_neg]

theorem shift_apply : shift t φ σ = φ (σ - t) := rfl
@[simp] theorem zero_shift : shift 0 φ = φ := by ext; simp [shift]
@[simp] theorem shift_zero : shift t 0 = 0 := rfl
@[simp] theorem shift_shift : shift t (shift s φ) = shift (s + t) φ := by ext; simp [shift, sub_sub, add_comm]
theorem shift_add : shift t (φ + ψ) = shift t φ + shift t ψ := rfl
theorem shift_sub : shift t (φ - ψ) = shift t φ - shift t ψ := rfl
theorem shift_smul : shift t (c • φ) = c • shift t φ := rfl
theorem shift_sup : shift t (φ ⊔ ψ) = shift t φ ⊔ shift t ψ := rfl
theorem shift_inf : shift t (φ ⊓ ψ) = shift t φ ⊓ shift t ψ := rfl
theorem shift_sum (s : Finset α) (φ : α → Posn → ℝ) : shift t (∑ a ∈ s, φ a) = ∑ a ∈ s, shift t (φ a) := by ext; simp [shift]
@[gcongr] theorem shift_mono (l : φ ≤ ψ) : shift t φ ≤ shift t ψ := fun _ => l _

@[simp] theorem adj_adj : adj (adj φ) = φ := by ext; simp [adj, exp_neg]
@[simp] theorem adj_zero : adj 0 = 0 := by ext; simp [adj]
theorem adj_add : adj (φ + ψ) = adj φ + adj ψ := by ext; simp [adj, mul_add]
theorem adj_sub : adj (φ - ψ) = adj φ - adj ψ := by ext; simp [adj, mul_sub]
theorem adj_smul : adj (c • φ) = c • adj φ := by ext; simp [adj, mul_left_comm]
theorem adj_sup : adj (φ ⊔ ψ) = adj φ ⊔ adj ψ := funext fun _ => mul_max_of_nonneg _ _ (exp_nonneg _)
theorem adj_inf : adj (φ ⊓ ψ) = adj φ ⊓ adj ψ := funext fun _ => mul_min_of_nonneg _ _ (exp_nonneg _)
theorem adj_shift : adj (shift t φ) = exp t.1 • shift (-t) (adj φ) := by
  ext σ; simp only [adj, shift, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← exp_add, Prod.fst_sub, Prod.fst_neg]; congr 2 <;> abel
@[gcongr] theorem adj_mono (l : φ ≤ ψ) : adj φ ≤ adj ψ := fun _ => mul_le_mul_of_nonneg_left (l _) (exp_nonneg _)

namespace Profile
theorem raw (p : Profile φ) : IsProfile (φ ∘ posFlow.out) := isProfile_comp_out.2 p
@[simp] theorem zero : Profile 0 := isProfile_comp_out.1 .zero
theorem of_continuous (c : Continuous φ) (k : HasCompactSupport φ) (n : ∀ σ, 0 ≤ φ σ) : Profile φ := ⟨n, c.integrable_of_hasCompactSupport k, k⟩
theorem add (p : Profile φ) (q : Profile ψ) : Profile (φ + ψ) := isProfile_comp_out.1 (p.raw.add q.raw)
theorem sub (p : Profile φ) (q : Profile ψ) (l : ψ ≤ φ) : Profile (φ - ψ) := isProfile_comp_out.1 (p.raw.sub q.raw fun _ => l _)
theorem sup (p : Profile φ) (q : Profile ψ) : Profile (φ ⊔ ψ) := isProfile_comp_out.1 (p.raw.sup q.raw)
theorem inf (p : Profile φ) (q : Profile ψ) : Profile (φ ⊓ ψ) := isProfile_comp_out.1 (p.raw.inf q.raw)
theorem smul (p : Profile φ) (n : 0 ≤ c) : Profile (c • φ) := isProfile_comp_out.1 (p.raw.smul n)
protected theorem shift (p : Profile φ) (t) : Profile (shift t φ) := isProfile_comp_out.1 (shift_comp_out t ▸ p.raw.shift _)
protected theorem adj (p : Profile φ) : Profile (adj φ) := isProfile_comp_out.1 (adj_comp_out ▸ p.raw.adj)
theorem sum {s : Finset α} {φ : α → Posn → ℝ} (p : ∀ a ∈ s, Profile (φ a)) : Profile (∑ a ∈ s, φ a) := Finset.sum_induction _ _ (fun _ _ => add) zero p
theorem of_le (p : Profile φ) (m : AEStronglyMeasurable ψ) (n : 0 ≤ ψ) (l : ψ ≤ φ) : Profile ψ :=
  ⟨n, p.2.mono' m (.of_forall fun σ => (abs_of_nonneg (n σ)).trans_le (l σ)), p.3.mono fun σ a b => a (((l σ).trans_eq b).antisymm (n σ))⟩
theorem indicator (p : Profile φ) {S : Set Posn} (m : MeasurableSet S) : Profile (S.indicator φ) :=
  p.of_le (p.2.1.indicator m) (indicator_nonneg fun σ _ => p.1 σ) (indicator_le_self' fun σ _ => p.1 σ)
theorem integrable_mul (p : Profile φ) {f : Posn → ℝ} (c : Continuous f) : Integrable fun σ => f σ * φ σ :=
  (posFlow.measurePreserving_out.integrable_comp_emb posFlow.homeomorph.measurableEmbedding).1 (p.raw.integrable_mul (c.comp posFlow.continuous_out))
theorem mul (p : Profile φ) {f : Posn → ℝ} (c : Continuous f) (n : ∀ σ, 0 ≤ f σ) : Profile fun σ => f σ * φ σ :=
  ⟨fun σ => mul_nonneg (n σ) (p.1 σ), p.integrable_mul c, p.3.mul_left⟩

theorem exists_continuous (p : Profile φ) {U : Set Posn} (o : IsOpen U) (s : φ.support ⊆ U) (e : 0 < ε) :
    ∃ ψ, Profile ψ ∧ Continuous ψ ∧ ψ.support ⊆ U ∧ ∫ σ, |φ σ - ψ σ| < ε := by
  obtain ⟨g, q, c, k, l⟩ := p.raw.exists_continuous (o.preimage posFlow.continuous_out) (fun _ m => s m) e
  exact ⟨g ∘ posFlow.of, isProfile_comp_out.1 q, c.comp posFlow.continuous_of, fun σ m => k (subset_tsupport g m), dist_comp_out_eq_integral.symm.trans_lt l⟩

theorem exists_bound (p : Profile φ) : ∃ R > 0, ∀ σ, φ σ ≠ 0 → ‖σ‖ < R :=
  p.3.exists_pos_le_norm.imp fun _ k => ⟨k.1, fun σ n => not_le.1 (mt (k.2 σ) n)⟩

theorem eventually_disjoint (p : Profile φ) (q : Profile ψ) : ∀ᶠ t in cocompact Posn, shift t φ ⊓ ψ = 0 := by
  obtain ⟨R, -, a⟩ := p.exists_bound
  obtain ⟨R', -, b⟩ := q.exists_bound
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (R + R')] with t l
  ext σ
  by_cases x : φ (σ - t) = 0; simp [shift, x, q.1 σ]
  by_cases y : ψ σ = 0; simp [shift, y, p.1 _]
  have := norm_sub_le σ (σ - t)
  rw [sub_sub_cancel] at this; linarith [a _ x, b _ y]
end Profile

theorem sup_eq_add (d : φ ⊓ ψ = 0) : φ ⊔ ψ = φ + ψ := by simpa [d] using inf_add_sup φ ψ

theorem sum_inf_eq_zero {s : Finset α} {φ : α → Posn → ℝ} (n : 0 ≤ ψ) (d : ∀ a ∈ s, φ a ⊓ ψ = 0) : (∑ a ∈ s, φ a) ⊓ ψ = 0 :=
  Finset.sum_induction _ (· ⊓ ψ = 0) (fun f g a b => funext fun σ => by
    have := congrFun a σ; have := congrFun b σ; simp only [Pi.inf_apply, Pi.add_apply, Pi.zero_apply] at *; grind) (inf_eq_left.2 n) d

@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]
@[simp] theorem comass_zero : comass 0 = 0 := by simp [comass]
@[simp] theorem mass_adj : mass (adj φ) = comass φ := by rw [← mass_comp_out, adj_comp_out, Rules.mass_adj, comass_comp_out]
@[simp] theorem comass_adj : comass (adj φ) = mass φ := by rw [← mass_adj, adj_adj]
@[simp] theorem mass_smul : mass (c • φ) = c * mass φ := integral_const_mul ..
@[simp] theorem comass_smul : comass (c • φ) = c * comass φ := by rw [← mass_adj, adj_smul]; simp
@[simp] theorem mass_shift : mass (shift t φ) = mass φ := integral_sub_right_eq_self ..
@[simp] theorem comass_shift : comass (shift t φ) = exp t.1 * comass φ := by rw [← mass_adj, adj_shift]; simp
theorem Profile.mass_nonneg (p : Profile φ) : 0 ≤ mass φ := integral_nonneg p.1
theorem Profile.comass_nonneg (p : Profile φ) : 0 ≤ comass φ := by simpa using p.adj.mass_nonneg

section
variable (p : Profile φ) (q : Profile ψ)
include p

theorem comass_le_mass {t : ℝ} (l : ∀ σ, φ σ ≠ 0 → σ.1 ≤ t) : comass φ ≤ exp t * mass φ :=
  (integral_mono (p.integrable_mul continuous_fst.rexp) (p.2.const_mul _) fun σ => by
    by_cases z : φ σ = 0; simp [z]; exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (l σ z)) (p.1 σ)).trans_eq (integral_const_mul ..)

theorem mass_le_comass {t : ℝ} (l : ∀ σ, φ σ ≠ 0 → t ≤ σ.1) : exp t * mass φ ≤ comass φ :=
  (integral_const_mul ..).ge.trans (integral_mono (p.2.const_mul _) (p.integrable_mul continuous_fst.rexp) fun σ => by
    by_cases z : φ σ = 0; simp [z]; exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (l σ z)) (p.1 σ))

include q
theorem mass_add : mass (φ + ψ) = mass φ + mass ψ := integral_add p.2 q.2
theorem mass_sub : mass (φ - ψ) = mass φ - mass ψ := integral_sub p.2 q.2
theorem mass_mono (l : φ ≤ ψ) : mass φ ≤ mass ψ := integral_mono p.2 q.2 l
theorem comass_add : comass (φ + ψ) = comass φ + comass ψ := by simpa [← adj_add] using mass_add p.adj q.adj
theorem comass_sub : comass (φ - ψ) = comass φ - comass ψ := by simpa [← adj_sub] using mass_sub p.adj q.adj
theorem comass_mono (l : φ ≤ ψ) : comass φ ≤ comass ψ := by simpa using mass_mono p.adj q.adj (adj_mono l)
theorem mass_sup_add_inf : mass (φ ⊔ ψ) + mass (φ ⊓ ψ) = mass φ + mass ψ := by rw [← mass_add (p.sup q) (p.inf q), add_comm, inf_add_sup, mass_add p q]
end

theorem mass_sum {s : Finset α} {φ : α → Posn → ℝ} (p : ∀ a ∈ s, Profile (φ a)) : mass (∑ a ∈ s, φ a) = ∑ a ∈ s, mass (φ a) := by
  simpa [mass] using integral_finsetSum s fun a m => (p a m).2

theorem comass_sum {s : Finset α} {φ : α → Posn → ℝ} (p : ∀ a ∈ s, Profile (φ a)) : comass (∑ a ∈ s, φ a) = ∑ a ∈ s, comass (φ a) := by
  simpa [comass, Finset.mul_sum] using integral_finsetSum s fun a m => (p a m).integrable_mul continuous_fst.rexp

def OpenProfile (φ : Posn → ℝ) : Prop := Rules.IsOpenProfile (φ ∘ posFlow.out)

theorem openProfile_iff : OpenProfile φ ↔ 0 ≤ φ ∧ LowerSemicontinuous φ ∧ BddAbove (range φ) ∧ HasCompactSupport φ :=
  ⟨fun o => ⟨fun σ => o.1 (posFlow.of σ), o.2.comp posFlow.continuous_of, o.3, o.4.comp_homeomorph posFlow.homeomorph.symm⟩,
    fun o => ⟨fun _ => o.1 _, o.2.1.comp posFlow.continuous_out, o.2.2.1, o.2.2.2.comp_homeomorph posFlow.homeomorph⟩⟩

theorem Profile.isOpen (p : Profile φ) (c : Continuous φ) : OpenProfile φ := Rules.IsOpenProfile.of_continuous p.raw (c.comp posFlow.continuous_out)

namespace OpenProfile
theorem raw (o : OpenProfile φ) : Rules.IsOpenProfile (φ ∘ posFlow.out) := o
theorem profile (o : OpenProfile φ) : Profile φ := isProfile_comp_out.1 o.raw.profile
@[simp] theorem zero : OpenProfile 0 := Rules.IsOpenProfile.zero
theorem add (o : OpenProfile φ) (q : OpenProfile ψ) : OpenProfile (φ + ψ) := o.raw.add q
theorem sup (o : OpenProfile φ) (q : OpenProfile ψ) : OpenProfile (φ ⊔ ψ) := o.raw.sup q
theorem inf (o : OpenProfile φ) (q : OpenProfile ψ) : OpenProfile (φ ⊓ ψ) := o.raw.inf q
theorem smul (o : OpenProfile φ) (n : 0 ≤ c) : OpenProfile (c • φ) := o.raw.smul n
theorem mul (o : OpenProfile φ) {f : Posn → ℝ} (c : Continuous f) (n : ∀ σ, 0 < f σ) : OpenProfile fun σ => f σ * φ σ :=
  o.raw.mul (c.comp posFlow.continuous_out) fun _ => n _
protected theorem shift (o : OpenProfile φ) (t) : OpenProfile (shift t φ) := by rw [OpenProfile, shift_comp_out]; exact o.raw.shift _
protected theorem adj (o : OpenProfile φ) : OpenProfile (adj φ) := by rw [OpenProfile, adj_comp_out]; exact o.raw.adj
theorem sum {s : Finset α} {φ : α → Posn → ℝ} (p : ∀ a ∈ s, OpenProfile (φ a)) : OpenProfile (∑ a ∈ s, φ a) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero p
end OpenProfile

theorem openProfile_indicator {S : Set Posn} (o : IsOpen S) (b : Bornology.IsBounded S) (n : 0 ≤ h) : OpenProfile (S.indicator fun _ => h) :=
  openProfile_iff.2 ⟨indicator_nonneg fun _ _ => n, o.lowerSemicontinuous_indicator n,
    ⟨h, forall_mem_range.2 (indicator_le_self' fun _ _ => n)⟩, .intro b.isCompact_closure fun _ m => indicator_of_notMem (mt (subset_closure ·) m) _⟩

theorem slabStrip_apply : slabStrip ξ a b h σ = if ξ.1 < σ.1 ∧ σ.1 < ξ.1 + a ∧ dist σ.2 ξ.2 < b / 2 then h else 0 := by
  classical simp only [slabStrip, indicator_apply, mem_positionBox]
theorem strip_eq (c : sideOf ℓ ≤ 2⁻¹ ∨ 1 ≤ ℓ) : strip ξ ℓ h = slabStrip ξ (sideOf ℓ) (sideOf ℓ) h := by rw [strip, boxAt_eq_positionBox c]; rfl
@[simp] theorem smul_slabStrip : c • slabStrip ξ a b h = slabStrip ξ a b (c * h) := by ext; simp [slabStrip_apply]
@[simp] theorem shift_slabStrip : shift t (slabStrip ξ a b h) = slabStrip (ξ + t) a b h := by
  ext; simp only [shift, slabStrip_apply, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, dist_sub_eq_dist_add_left]; grind
theorem openProfile_slabStrip (n : 0 ≤ h) : OpenProfile (slabStrip ξ a b h) :=
  openProfile_indicator isOpen_positionBox ((Metric.isBounded_Ioo ..).prod Metric.isBounded_ball) n
theorem profile_slabStrip (n : 0 ≤ h) : Profile (slabStrip ξ a b h) := (openProfile_slabStrip n).profile
theorem mass_slabStrip (n : 0 ≤ a) (p : 0 < b) : mass (slabStrip ξ a b h) = a * turnVol b * h := by
  have := turnVol_pos p
  rw [mass, slabStrip, integral_indicator_const _ isOpen_positionBox.measurableSet, Measure.real, volume_positionBox p, ENNReal.toReal_ofReal (by positivity)]; rfl

theorem strip_apply : strip ξ ℓ h σ = if ξ.1 < σ.1 ∧ σ.1 < ξ.1 + sideOf ℓ ∧ dist σ.2 ξ.2 < sideOf ℓ / 2 ∧
    (σ.2.2 = ξ.2.2 ∨ |2 * (σ.1 - ξ.1) - sideOf ℓ| < sideOf ℓ * (2 * sideOf ℓ - 1)) then h else 0 := by
  classical simp only [strip, indicator_apply, mem_boxAt]
theorem strip_of_mem (m : σ ∈ boxAt ξ ℓ) : strip ξ ℓ h σ = h := indicator_of_mem m _
theorem strip_of_notMem (m : σ ∉ boxAt ξ ℓ) : strip ξ ℓ h σ = 0 := indicator_of_notMem m _
theorem mem_boxAt_of_strip (n : strip ξ ℓ h σ ≠ 0) : σ ∈ boxAt ξ ℓ := mem_of_indicator_ne_zero n
theorem mem_of_strip (n : strip ξ ℓ h σ ≠ 0) : ξ.1 < σ.1 ∧ σ.1 < ξ.1 + sideOf ℓ := (mem_boxAt_of_strip n).1
theorem norm_of_strip (n : strip ξ ℓ h σ ≠ 0) : ‖σ - ξ‖ < sideOf ℓ := norm_lt_of_mem_boxAt (mem_boxAt_of_strip n)
theorem strip_le (n : 0 ≤ h) (σ) : strip ξ ℓ h σ ≤ h := indicator_le_self' (fun _ _ => n) σ
@[simp] theorem strip_zero : strip ξ ℓ 0 = 0 := by ext; simp [strip]
theorem strip_of_nonpos (l : ℓ ≤ 0) : strip ξ ℓ h = 0 := by ext; simp [strip, boxAt_of_nonpos l]
@[simp] theorem strip_length_zero : strip ξ 0 h = 0 := strip_of_nonpos le_rfl
theorem strip_add : strip ξ ℓ (h + h') = strip ξ ℓ h + strip ξ ℓ h' := by ext; simp only [Pi.add_apply, strip_apply]; grind
@[simp] theorem smul_strip : c • strip ξ ℓ h = strip ξ ℓ (c * h) := by ext; simp [strip_apply]
@[simp] theorem shift_strip : shift t (strip ξ ℓ h) = strip (ξ + t) ℓ h := by classical ext; simp only [shift, strip, indicator_apply, sub_mem_boxAt]
@[gcongr] theorem strip_mono (l : h ≤ h') : strip ξ ℓ h ≤ strip ξ ℓ h' := fun _ => by simp only [strip_apply]; grind
theorem strip_le_strip (n : 0 ≤ h') (l : h ≤ h') (s : boxAt ξ ℓ ⊆ boxAt ξ' ℓ') : strip ξ ℓ h ≤ strip ξ' ℓ' h' :=
  (strip_mono l).trans (indicator_le_indicator_of_subset s fun _ => n)
theorem strip_inf_strip (n : 0 ≤ h) (n' : 0 ≤ h') (d : Disjoint (boxAt ξ ℓ) (boxAt ξ' ℓ')) : strip ξ ℓ h ⊓ strip ξ' ℓ' h' = 0 := by
  classical
  ext σ; have := @disjoint_left.1 d σ
  simp only [Pi.inf_apply, Pi.zero_apply, strip, indicator_apply]; grind

theorem openProfile_strip (n : 0 ≤ h) : OpenProfile (strip ξ ℓ h) := openProfile_indicator isOpen_boxAt (Metric.isBounded_ball.subset boxAt_subset_ball) n
theorem profile_strip (n : 0 ≤ h) : Profile (strip ξ ℓ h) := (openProfile_strip n).profile

theorem mass_strip (n : 0 ≤ ℓ) : mass (strip ξ ℓ h) = ℓ * h := by simp [mass, strip, n]
theorem integral_mul_strip (f : Posn → ℝ) : ∫ σ, f σ * strip ξ ℓ h σ = (∫ σ in boxAt ξ ℓ, f σ) * h := by
  simp only [strip, ← indicator_mul_right _ f]; rw [integral_indicator measurableSet_boxAt, integral_mul_const]
theorem le_comass_strip (n : 0 ≤ ℓ) (p : 0 ≤ h) : exp ξ.1 * (ℓ * h) ≤ comass (strip ξ ℓ h) :=
  mass_strip n ▸ mass_le_comass (profile_strip p) fun _ z => (mem_of_strip z).1.le
theorem comass_strip_le (n : 0 ≤ ℓ) (p : 0 ≤ h) : comass (strip ξ ℓ h) ≤ exp (ξ.1 + sideOf ℓ) * (ℓ * h) :=
  mass_strip (ξ := ξ) n ▸ comass_le_mass (profile_strip p) fun _ z => (mem_of_strip z).2.le

theorem adj_strip_apply : adj (strip ξ ℓ h) σ = strip (-ξ - (sideOf ℓ, 0)) ℓ (exp (-σ.1) * h) σ := by
  classical simp only [adj, strip, indicator_apply, neg_mem_boxAt, mul_ite, mul_zero]
theorem adj_strip_le (n : 0 ≤ h) : adj (strip ξ ℓ h) ≤ strip (-ξ - (sideOf ℓ, 0)) ℓ (exp (ξ.1 + sideOf ℓ) * h) := fun σ => by
  simp only [adj_strip_apply, strip_apply, Prod.fst_sub, Prod.fst_neg]; split_ifs with a; gcongr; linarith [a.1]; rfl
theorem le_adj_strip (n : 0 ≤ h) : strip (-ξ - (sideOf ℓ, 0)) ℓ (exp ξ.1 * h) ≤ adj (strip ξ ℓ h) := fun σ => by
  simp only [adj_strip_apply, strip_apply, Prod.fst_sub, Prod.fst_neg]; split_ifs with a; gcongr; linarith [a.2.1]; rfl

theorem Thin.mono (p : Thin δ φ) (l : δ ≤ ε) : Thin ε φ := ⟨p.1, p.2, fun σ => (p.3 σ).trans l, fun n => (p.4 n).trans l⟩
theorem Thin.raw (p : Thin δ φ) : Rules.Thin δ 1 (φ ∘ posFlow.out) := ⟨p.1.raw, fun _ => p.3 _, fun {σ} n => (dist_zero_right (posFlow.out σ)).trans_le (p.4 n)⟩
theorem Thin.of_le (p : Thin δ φ) (q : Profile ψ) (m : 0 < mass ψ) (l : ψ ≤ φ) : Thin δ ψ :=
  ⟨q, m, fun σ => (l σ).trans (p.3 σ), fun {σ} n => p.4 fun z => n (((l σ).trans_eq z).antisymm (q.1 σ))⟩
theorem Thin.comass_le (p : Thin δ φ) : comass φ ≤ exp δ * mass φ := comass_le_mass p.1 fun _ n => (abs_le.1 ((Posn.abs_fst_le _).trans (p.4 n))).2
theorem Thin.le_comass (p : Thin δ φ) : exp (-δ) * mass φ ≤ comass φ := mass_le_comass p.1 fun _ n => (abs_le.1 ((Posn.abs_fst_le _).trans (p.4 n))).1
theorem Thin.mass_le (p : Thin δ φ) : mass φ ≤ 2 * δ ^ 2 := by
  have n := (p.nonneg 0).trans (p.3 0)
  refine (integral_mono_ae p.integrable (profile_slabStrip (ξ := (-δ, 0)) (a := 2 * δ) (b := 2) n).2 ?_).trans
    ((mass_slabStrip (by linarith) two_pos).trans (by norm_num; ring)).le
  filter_upwards [Posn.measurePreserving_fst.quasiMeasurePreserving.ae ((Measure.ae_ne volume δ).and (Measure.ae_ne volume (-δ)))] with σ _
  have := p.3 σ; have := @p.4 σ; have := Posn.abs_fst_le σ; have := Posn.norm_turn_le σ.2
  simp only [slabStrip_apply, dist_zero_right]; grind

theorem thin_strip (p : 0 < ℓ) (q : 0 < h) (l : sideOf ℓ ≤ δ) (k : h ≤ δ) : Thin δ (strip 0 ℓ h) :=
  ⟨profile_strip q.le, mass_strip p.le ▸ mul_pos p q, fun _ => (strip_le q.le _).trans k, fun n => by simpa using (norm_of_strip n).le.trans l⟩

theorem hasBasis_thin : thin.HasBasis (0 < ·) fun δ => {φ | Thin δ φ} :=
  hasBasis_biInf_principal' (fun a p b q => ⟨min a b, lt_min p q, fun _ t => t.mono (min_le_left ..), fun _ t => t.mono (min_le_right ..)⟩) ⟨1, one_pos⟩
theorem eventually_thin_iff {P : (Posn → ℝ) → Prop} : (∀ᶠ φ in thin, P φ) ↔ ∃ δ > 0, ∀ φ, Thin δ φ → P φ := hasBasis_thin.eventually_iff
theorem eventually_thin (p : 0 < δ) : ∀ᶠ φ in thin, Thin δ φ := hasBasis_thin.mem_of_mem p

theorem tendsto_strip_thin : Tendsto (fun x : ℝ × ℝ => strip 0 x.1 x.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0) thin := hasBasis_thin.tendsto_right_iff.2 fun _ p =>
  mem_of_superset (prod_mem_prod (Ioc_mem_nhdsGT (volOf_pos p)) (Ioc_mem_nhdsGT p)) fun _ m => thin_strip m.1.1 m.2.1 ((sideOf_le_iff p.le).2 m.1.2) m.2.2

instance : thin.NeBot := tendsto_strip_thin.neBot

theorem eventually_mass_le (p : 0 < ε) : ∀ᶠ φ in thin, mass φ ≤ ε :=
  (eventually_thin (sqrt_pos.2 (half_pos p))).mono fun _ t => t.mass_le.trans_eq (by rw [sq_sqrt (half_pos p).le]; ring)

theorem tendsto_mass_thin : Tendsto mass thin (𝓝[>] 0) := (nhdsGT_basis 0).tendsto_right_iff.2 fun _ p => by
  filter_upwards [eventually_thin one_pos, eventually_mass_le (half_pos p)] with φ t l using ⟨t.pos, by linarith⟩

macro "profile" : tactic => `(tactic| repeat' first
  | with_reducible first
    | assumption | exact Profile.zero | apply Profile.add | apply Profile.sup | apply Profile.inf | apply Profile.shift | apply Profile.adj
    | apply Profile.smul | apply profile_strip | apply profile_slabStrip | (apply Profile.sum; intro _ _) | exact Thin.toProfile ‹_› | exact OpenProfile.profile ‹_›
    | (apply_assumption -exfalso <;> assumption)
  | positivity)

end RankTwoForms.Square
