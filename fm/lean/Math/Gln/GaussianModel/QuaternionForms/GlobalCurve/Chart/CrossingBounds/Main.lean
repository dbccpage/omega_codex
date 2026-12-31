import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.CrossingBounds.Colength
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.CrossingBounds.SylvesterMatrix
import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Crossing

noncomputable section
namespace QuaternionForms.Global.Charts.Bounds
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory MulOpposite Polys
open GaussianFoundations (Flow)
open scoped ENNReal PowerSeries Pointwise
variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {T : Kernels α} {b : Entire L} {P : Profile Z}

def onDiag (X : Expansion T b) (P : Profile Z) : RIdeal (Const L)⟦X⟧ := ⨆ f : T.ideal P, img (X.act (diag f))

theorem mem_onDiag (X : Expansion T b) {f} (m : f ∈ T.ideal P) : X.act (diag f) ∈ onDiag X P := Submodule.mem_iSup_of_mem ⟨f, m⟩ (self_mem_img _)

theorem stab_onDiag (X : Expansion T b) (a) : X.act a ∈ (onDiag X P).stab :=
  RIdeal.mem_stab_iff_le.2 (iSup_le fun f => img_le.2 (by simpa using mem_onDiag X (mul_mem_ideal (Two.x L a) f.2)))

theorem directed_onDiag (X : Expansion T b) : Directed (· ≤ ·) fun f : T.ideal P => img (X.act (diag f)) := fun f g => by
  obtain ⟨c, h⟩ := exists_entire_row ![(diag f.1 : L), diag g.1]
  refine ⟨⟨_, add_mem (RIdeal.mul_mem f.2 (Two.base L (c 0))) (RIdeal.mul_mem g.2 (Two.base L (c 1)))⟩, ?_⟩
  obtain ⟨⟨x, m, e⟩, y, n, k⟩ := Fin.forall_fin_two.1 h
  exact ⟨img_le_img.2 (map_dvd _ ⟨.mk x m, CSubring.Ty.ext (by simpa using e)⟩), img_le_img.2 (map_dvd _ ⟨.mk y n, CSubring.Ty.ext (by simpa using k)⟩)⟩

variable (R : Rules α κ) (X : Expansion R.T b)

theorem exists_unit_diag (one : 1 ∉ tsupport P) : ∃ f ∈ R.T.ideal P, ‖(diag f : L)‖ = 1 := by
  refine (exists_rank_one Two.serves (I := R.T.ideal P) (fun r _ => mul_mem_ideal r) (isCompact_singleton (x := ((entire L).incl.comp diag).tp)) ?_).imp
    fun f h => ⟨h.1, h.2 _ rfl⟩
  rintro _ rfl
  let x := (Var.id L).map (entire L).incl (Const.incl L).toNHom fun _ => rfl
  obtain ⟨f, m, n⟩ := R.ideals.exists_ne_zero (x := x) (y := x) (P := P) fun σ m e =>
    one (eq_one_of_ent (α := α) (σ := σ) (fun a => CSubring.Ty.ext (congrArg (·.hom a) e.symm)) ▸ m)
  exact ⟨f, m, norm_pos_iff.2 ((Var.map_pair (x := .id L) (y := .id L) (entire L).incl x x f (fun _ => rfl) fun _ => rfl).trans_ne n)⟩

theorem exists_agree {a b : Entire L} (l : ‖(a - b : L)‖ < 1) : ∃ (n : ℕ) (y z : Fin n → Entire L), ∑ i, y i * z i = 1 ∧ ∀ i, y i * a = y i * b := by
  obtain ⟨q, e, fix, -, qe, -, r⟩ := exists_projection (a - b : L)
  obtain ⟨n, k⟩ := exists_nat_ge (1 / ‖1 - e‖)
  obtain ⟨s, t, sum⟩ := exists_compression ((div_le_iff₀ (by have := norm_sub_norm_le 1 e; rw [norm_one] at this; linarith)).1 k)
  refine ⟨n, fun i => (entire L).ofConst (s i) * (1 - q), fun i => (entire L).ofConst (1 - e) * (entire L).ofConst (t i), ?_, fun i => ?_⟩
  · have : (1 - q) * (entire L).ofConst (1 - e) = (entire L).ofConst (1 - e) := CSubring.Ty.ext (by simp [mul_sub, sub_mul, qe])
    simpa only [map_sum, map_mul, map_one, mul_assoc, ← mul_assoc (1 - q), this] using congrArg (entire L).ofConst sum
  · rw [← sub_eq_zero, ← mul_sub, mul_assoc, one_sub_mul, show q * (a - b) = a - b from CSubring.Ty.ext fix, sub_self, mul_zero]

theorem tendsto_of_sum {E : Type} [OpField E] {a : E⟦X⟧} {n} {y z : Fin n → E⟦X⟧} {J : RIdeal E⟦X⟧} (fin : SRk ⊤ (img a) ≠ ∞) (mem : ∀ i, y i * a ∈ J)
    (sum : ∑ i, y i * z i = 1) : Tendsto (fun N : ℕ => SRk (img (PowerSeries.X ^ N : E⟦X⟧)) J) atTop (𝓝 0) := by
  have le (x : E⟦X⟧) (c : ∀ i, Commute (y i) x) : SRk (img x) J ≤ n * SRk (img x) (img a) := by
    have : x ∈ ⨆ i, img (y i * x) := mem_iSup_img.2 ⟨z, by simp [(c _).eq, mul_assoc, ← Finset.mul_sum, sum]⟩
    refine (SRk.mono_left (img_le.2 this)).trans ((SRk.iSup_le_sum ..).trans ?_)
    simpa using Finset.sum_le_sum (s := .univ) fun i _ => (SRk.anti_right (img_le.2 (mem i))).trans (seriesRank_mul_le₂ (y i) x a)
  have := ENNReal.Tendsto.const_mul (a := n) (tendsto_SRk_X_pow_zero fin) (by simp)
  rw [mul_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le) fun N => le _ fun _ => PowerSeries.commute_X_pow _ N

theorem tendsto_onDiag (one : 1 ∉ tsupport P) : Tendsto (fun N : ℕ => SRk (img (PowerSeries.X ^ N)) (onDiag X P)) atTop (𝓝 0) := by
  obtain ⟨f, m, u⟩ := exists_unit_diag R one
  obtain ⟨g, p⟩ := exists_apart_copy f X.act
  obtain ⟨a, -, l, fin⟩ := X.finite (a := diag (g • f)) (isUnit_iff_rank.2 (by simpa using u)) (NHom.apart _ p) one_pos
  obtain ⟨n, y, z, sum, e⟩ := exists_agree l
  have mem i : X.act (y i) * X.act a ∈ onDiag X P := by
    rw [← map_mul, ← e, map_mul]; exact stab_onDiag X _ _ (mem_onDiag X (copy_mem_ideal g m))
  exact tendsto_of_sum (z := fun i => X.act (z i)) fin mem (by simpa using congrArg X.act sum)

variable (κ) in
def weight (P : Profile Z) : ℝ≥0∞ := ∫⁻ σ, .ofReal (P σ) ∂κ

theorem weight_mono : Monotone (weight κ) := fun _ _ l => lintegral_mono fun σ => ENNReal.ofReal_le_ofReal (l σ)

theorem weight_eq {r : ℝ} (p : 0 < r) (P) : weight κ P = .ofReal r * weight κ (r⁻¹ • P) := by
  simp [weight, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul p.le, p.le, p.ne', -ENNReal.ofReal_mul]

theorem exists_thin {p : Profile Z → Prop} (h : ∀ᶠ β in Profile.thin 1, p β) (one : 1 ∉ tsupport P) :
    ∃ B₀ B₁ : Profile Z, B₀ ⋐ B₁ ∧ Disjoint (tsupport B₁) (tsupport P) ∧ ∀ B ∈ Icc B₀ B₁, p B ∧ B.mass ∈ Ioc 0 1 := by
  obtain ⟨B₀, ne, B₁, l, -, h⟩ := ((Profile.thin_ne_zero 1).and (Profile.thin_room ((h.and (Profile.tendsto_mass_thin (1 : Z) (Ioc_mem_nhdsGT one_pos))).and
    (Profile.thin_subset ((isClosed_tsupport P).compl_mem_nhds one))))).exists
  have pos B (l : B₀ ≤ B) : B ≠ 0 := fun e => ne (le_antisymm (e ▸ l) (by simp))
  exact ⟨B₀, B₁, l, disjoint_left.2 (h _ (pos _ l.le) le_rfl).2, fun B m => (h B (pos B m.1) m.2).1⟩

variable (radon : ∀ {C}, IsCompact C → 1 ∉ C → κ C < ⊤) (one : 1 ∉ tsupport P)
include radon one

theorem continuousAt_weight : ContinuousAt (weight κ) P :=
  Profile.continuousAt_lintegral (isOpen_compl_singleton (x := 1)) (fun _ s c => radon c (by simpa using s)) (by simpa)

theorem crossing_le : .ofReal X.unit * SRk ⊤ (onDiag X P) ≤ weight κ P := le_of_forall_gt_imp_ge_of_dense fun r l => by
  obtain ⟨C₁, inside, l, off⟩ := (P.frequently_outside.and_eventually (((continuousAt_weight radon one).eventually (gt_mem_nhds l)).and
    (Profile.eventually_subset (isOpen_compl_singleton (x := 1)) (by simpa)))).exists
  rw [subset_compl_singleton_iff] at off
  obtain ⟨C₀, l₀, l₁⟩ := inside.exists_between
  obtain ⟨_, _, b, d, thin⟩ := exists_thin (l₀.thin_left.and (((continuousAt_weight radon off).tendsto.comp C₁.tendsto_thin_adj_conv).eventually (ge_mem_nhds l))) off
  obtain ⟨B, m, C, n, -, cross, -⟩ := R.crossing b l₁ d
  obtain ⟨⟨fits, le⟩, pos, small⟩ := thin B m
  obtain ⟨w, cross, o⟩ := (cross.and (eventually_gt_atTop 0)).exists
  have bound (N : ℕ) : .ofReal X.unit * SRk ⊤ (onDiag X P ⊔ img (PowerSeries.X ^ N)) ≤ r := by
    have := upper X (fits.mono le_rfl le_rfl n.1) small o (Y := onDiag X P ⊔ img (PowerSeries.X ^ N)) (Submodule.mem_sup_right (self_mem_img _))
      (fun a => RIdeal.mem_stab_sup (stab_onDiag X a) (mul_mem_pow _)) fun _ m => Submodule.mem_sup_left (mem_onDiag X m)
    grw [cross.trans (weight_mono (Profile.conv_mono le_rfl n.2)), weight_eq pos, mul_left_comm, show weight κ _ ≤ r from le] at this
    grw [(ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 pos).ne' ENNReal.ofReal_ne_top).1 this, ← mul_assoc, ← ENNReal.ofReal_mul X.unit_pos.le, X.unit_mul]; simp
  refine ge_of_tendsto' (by simpa using (ENNReal.Tendsto.const_mul (a := .ofReal X.unit) (tendsto_onDiag R X one) (by simp)).const_add r) fun N => ?_
  grw [SRk.triangle _ (onDiag X P ⊔ img (PowerSeries.X ^ N)), mul_add, bound, SRk.self_sup]

theorem le_crossing (t : (b : L) ∈ R.tame) (sing : ∀ z ∈ α.periodic (tsupport P), z.rank b < 1) :
    weight κ P ≤ .ofReal X.unit * SRk ⊤ (onDiag X P) := le_of_forall_lt_imp_le_of_dense fun r l => by
  obtain ⟨C₀, inside, l⟩ := (P.frequently_inside.and_eventually ((continuousAt_weight radon one).eventually (lt_mem_nhds l))).exists
  obtain ⟨C₁, l₀, l₁⟩ := inside.exists_between
  have off {C} (h : C ⋐ P) : 1 ∉ tsupport C := fun m => one (subset_tsupport _ (h.pos m).ne')
  obtain ⟨_, _, i, d, thin⟩ := exists_thin ((Profile.tendsto_adj_thin_one.eventually l₁.thin_left).and
    (((continuousAt_weight radon (off inside)).tendsto.comp C₀.tendsto_thin_adj_conv).eventually (lt_mem_nhds l))) (off l₁)
  obtain ⟨B, m, C, n, mild, -, cross⟩ := R.crossing i l₀ d
  obtain ⟨⟨fits, le⟩, pos, small⟩ := thin B m
  replace fits := fits.mono le_rfl n.2 le_rfl
  have ne := (ENNReal.ofReal_pos.2 pos).ne'
  obtain ⟨k, cross⟩ := cross b t (fun z ⟨θ, m, e⟩ => sing z ⟨θ, by
    obtain ⟨σ, s, τ, t, rfl⟩ := Profile.tsupport_conv _ C ▸ m; exact fits.fits.mem s t, e⟩) (.ofReal B.mass * r)
    ((ENNReal.mul_lt_mul_right ne ENNReal.ofReal_ne_top le).trans_le ((weight_eq pos _).ge.trans (weight_mono (Profile.conv_mono le_rfl n.1))))
  obtain ⟨N, _, c', more, pow, lies, q, ker⟩ := X.kernel k
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le more
  obtain ⟨c, c'', p, p', -, rfl, a, a'⟩ := pow.split (apart_prod.2 ⟨(lies.of_frame X.apart.symm).symm, apart_prod.2 ⟨(lies.of_frame X.apart'.symm).symm, q.symm⟩⟩)
  simp only [apart_prod] at a a'
  have tame {n c} (p : IsPow b n c) : (c : L) ∈ R.tame := by
    induction p with
    | zero => simp
    | succ g _ _ i => exact mul_mem i (R.tame.smul_mem g t)
  have sub : zeros R.T (c * c'') ≤ zeros R.T c := Submodule.span_mono fun ψ ⟨m, x, φ, h, e⟩ =>
    ⟨m, (c'' * x ·), φ, fun i => ⟨mul_mem (tame p') (h i).1, mul_apart a'.1 (h i).2⟩, by simpa only [mul_assoc] using e⟩
  have bound (f : R.T.ideal P) : .ofReal ‖X.q‖ * r ≤ SRk ⊤ (img (X.act (diag f)) ⊔ img (PowerSeries.X ^ N)) := by
    obtain ⟨g, d⟩ := exists_apart_copy f.1 (R.swap • R.frame)
    obtain ⟨θ, u, -, e⟩ := HasConst.serves (Entire L) g ∅ (fun _ => diag f.1) (by simp) (by simp)
    replace u : IsUnit (X.act θ) := u.map X.act.toRingHom
    refine le_trans ?_ (SRk.smul_le (X.act θ) ..)
    rw [Submodule.smul_sup', smul_img, ← map_mul, show θ * _ = _ * θ from e 0, map_mul, img_mul_unit u, ← img_one, smul_img, mul_one, img_unit u, ← map_smul]
    refine le_trans ?_ (SRk.anti_right (sup_le_sup_left (RIdeal.smul_le.2 (mul_mem_pow _)) _))
    rw [← ENNReal.mul_le_mul_iff_right ne ENNReal.ofReal_ne_top, mul_left_comm]
    refine ENNReal.le_of_forall_pos_le_add fun δ o _ => ?_
    obtain ⟨ε, o, k⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.natCast_ne_top N) (ENNReal.coe_ne_zero.2 o.ne')
    obtain ⟨w, h₁, h₂⟩ := ((cross c p a.1 a.2.1).and (lower R X fits small (fun w => ⟨mild w B (by simp), mild w C (by simp)⟩) (tame p) a.1 a.2.2.symm
      (fun φ d => le_zero_iff.1 ((Rk.anti_right sub).trans (ker φ d).le)) (copy_mem_ideal g f.2) d (NNReal.coe_pos.2 o))).exists
    grw [h₁, h₂, ENNReal.ofReal_coe_nnreal, mul_comm (N : ℝ≥0∞), k]
  have := le_iInf bound
  rw [← SRk.iSup_right (Y := fun f : R.T.ideal P => img (X.act (diag f)) ⊔ img (PowerSeries.X ^ N))
    ((directed_onDiag X).mono_comp _ (g := (· ⊔ img (PowerSeries.X ^ N))) fun _ _ l => sup_le_sup_right l _) (i := 0) (by simp [seriesRank_X_pow]), ← iSup_sup] at this
  grw [← this.trans (SRk.anti_right (Y' := onDiag X P) le_sup_left), ← mul_assoc, ← ENNReal.ofReal_mul X.unit_pos.le, X.unit_mul]; simp

theorem _root_.QuaternionForms.Global.Charts.Expansion.crossing (t : (b : L) ∈ R.tame) (sing : ∀ z ∈ α.periodic (tsupport P), z.rank b < 1) :
    .ofReal X.unit * SRk ⊤ (RIdeal.push X.act (RIdeal.push ((Var.id L).pair (.id L)) (R.T.ideal P))) = ∫⁻ σ, .ofReal (P σ) ∂κ := by
  have : R.T.ideal P = ⨆ f : R.T.ideal P, img f.1 := le_antisymm (fun f m => Submodule.mem_iSup_of_mem ⟨f, m⟩ (self_mem_img f)) (by simp)
  rw [this]
  simp only [RIdeal.push_iSup, RIdeal.push_img]
  exact (crossing_le R X radon one).antisymm (le_crossing R X radon one t sing)

end QuaternionForms.Global.Charts.Bounds
