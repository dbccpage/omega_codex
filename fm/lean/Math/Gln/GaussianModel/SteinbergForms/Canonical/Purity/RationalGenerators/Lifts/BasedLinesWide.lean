import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Twins.WideLines

namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open Cover.Lengths (Reads value sections)
open SteinbergRankThree (Bop)
open Filling.Divisor (std)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)
variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Fintype ι] {U : Set Site} {θ t b τ τ' : ℝ} {u v w : Width} {g : Equiv.Perm Site}

theorem PairedFactors.mul_dep_le (p : 0 < t) (l : t ≤ θ) (M : K.Mod ι) (A) : θ * dep t M (sub A) ≤ t * dep θ M (sub A) := by
  have e s (p : 0 < s) : len (ball 0) (M ⊓ ball 0 ⊔ sub A ⊔ twist s (ball 0)) / s = exc ⊤ A - dep s M (sub A) / s := by
    have := dep_split (θ := s) (inf_le_right (a := M)) inf_le_right (sub A)
    rw [dep_ball p.le, dep_inf_ball, dep_eq le_rfl, sup_comm] at this
    field_simp; simp [this]
  have := len_sup_twist_div_anti (ball 0) (M ⊓ ball 0 ⊔ sub A) p l
  rw [e _ p, e _ (p.trans_le l), sub_le_sub_iff_left, div_le_div_iff₀ p (p.trans_le l)] at this; linarith

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {X : Target Y} {σ : Scales}

noncomputable def PairedFactors.Line.copy {B : Y.Pt → K.Sub ι} (ℓ : Line X U B w b τ) (fix : ∀ s ∈ Y.sites, g s = s) (l : τ ≤ τ') : Line X (g '' U) (fun y => perm g (B y)) w b τ' where
  L j := (ℓ.L j).move g
  χ := ℓ.χ
  d := ℓ.d
  sites := g '' ℓ.sites
  E := perm g ℓ.E
  f := (perm g).onMap ℓ.f
  countable := ℓ.countable.image g
  fam := ℓ.fam.perm fix
  fits j := X.move (ℓ.fits j) g
  apart _ _ h := (Set.disjoint_image_iff g.injective).2 (ℓ.apart h)
  pos := ℓ.pos
  on j := Set.image_mono (ℓ.on j)
  subset := Set.image_mono ℓ.subset
  on_f := by rw [← Hom.map_graph]; exact On.image ℓ.on_f g
  on_E := by rw [← Set.image_sdiff g.injective]; exact On.image ℓ.on_E g
  width_le := ℓ.width_le
  peak_le i := (ℓ.peak_le i).trans l
  rk_le := by simpa using ℓ.rk_le
  range_le := by simpa [Hom.map_finsetInf] using (perm g).mono ℓ.range_le
  le y := by simpa [Hom.map_finsetSup] using (perm g).mono (ℓ.le y)

theorem PairedFactors.Fam.probe_perm_eq_of_fixes_sites {B : Y.Pt → K.Sub ι} (a : Fam Y U B) (fix : ∀ s ∈ Y.sites, g s = s) (D E) :
    probe Y E θ (fun y => perm g (B y)) (ball 0) (lat (Y.frame D)) = probe Y E θ B (ball 0) (lat (Y.frame D)) := by
  rw [probe, probe, eq_comm, ← len_move g, move_product, Lies.fixed (Lies.act (lies_lat.2 (Y.on_frame D)) (Y.gauss.on_jet D E)) fix, (a.reads.perm fix).value_eq]; simp

namespace Folding
variable {B : Y.Pt → K.Sub Unit} {κ : Y.Pt → Bop K}

theorem Base.jets (h : Base Y B v w κ) (o : Off Y.sites κ) (l : v ≤ u) {z} (thin : z ≤ u + w) : (diag _ (Bop.val (Y.gauss.value κ))).act (lat (Y.gauss.jets (std n z))) ≤
    (Y.gauss.jet _ _).act (lat (Y.frame (std n u))) ⊔ sub ((value Y B).pow _) := by
  obtain ⟨r, i, h⟩ := h
  obtain ⟨t, h, a, b⟩ := ((h u l).and ((eventually_ge_atTop u).and (eventually_ge_atTop (u + w + r)))).exists
  have m : κ ∈ Y.forms (std n t - std n (u + w)) := Y.forms_mono (by rw [← map_sub]; exact std_mono (le_sub_iff_add_le'.2 b)) i.mem
  have onto : lat (Y.gauss.jets (std n z)) ≤ (Y.gauss.jet (std n (u + w)) _).act (ball 0) := by
    grw [← lat_le_ball (Y.frame _), ← Y.gauss_lattice, Y.gauss.onto (by simpa)]; simp
  grw [onto, ← act_comp, ← Y.gauss.jet_act _ m o, act_comp, h, act_sup, ← act_comp, Y.gauss.jet_one (std_mono a), act_sub]
  refine sup_le_sup ?_ (sub.mono (Lin.Map.image_le_iff.2 (inf_le_of_right_le (iInf_le _ _))))
  grw [← act_one_le le_rfl, ← act_comp, Y.gauss.jet_one le_rfl]

theorem Base.le_testValue (h : Base Y B v w κ) (a : Fam Y U B) (o : Off Y.sites κ) (p : 0 < θ) (l : v ≤ u) {z} (thin : z ≤ u + w) :
    rk (Y.frame (std n z)) * (Y.gauss.mean fun y => dep θ (κ y).lattice (sub (B y))) ≤ probe Y (std n z) θ B (ball 0) (lat (Y.frame (std n u))) := by
  have jets := h.jets o l thin
  obtain ⟨r, i, -⟩ := h
  have e (a : Matrix Unit Unit (Bop K)) : Bop.toMap a = Bop.val (a () ()) := by ext; simp [Bop.toMap_apply]
  have x := len_jets (f := .of fun _ _ : Unit => κ) a.reads (fun _ _ => ⟨⟨_, i.mem⟩, o⟩)
    (by simpa only [HodgeMetricFramesVote.toMap_eq] using (Valued.toMap (Y := Y) (.of fun _ _ : Unit => κ) fun _ _ => ⟨_, Y.integral_iff.1 i, height_std .., o⟩).1) (std n z) p
  simp only [Cover.Lengths.gaussValueMap, ← HodgeMetricFramesVote.toMap_eq, e, Matrix.map_apply, Matrix.of_apply] at x
  have j : (Y.gauss.jet (std n u) (std n z)).act (lat (Y.frame _)) ≤ ball 0 := by
    rw [show std n u = Scales.div ⟨1, 1, by simp⟩ u by simp [Scales.div]]; exact (act_mono _ (lat_le_ball _)).trans (Scales.jet_ball ..)
  refine x.2.ge.trans ?_
  rw [probe, ball_product, twist_zero, ← len_sup (Lin.Sub.right _ _), show (Bop.val (Y.gauss.value κ)).left _ = (diag (Fin (Y.dim (std n z))) (Bop.val (Y.gauss.value κ))).right Unit by
    ext; simp [diag_apply], act_right]
  refine len_mono_left ((right_mono jets).trans ?_) _ (sup_within_iff.2 ⟨(right_mono j).trans_within (by rw [ball_right]; within), .rfl⟩)
  rw [right_sup]; exact sup_le_sup_left (le_sup_of_le_right fun x => by simp [Unique.forall_iff]) _

theorem Broad.wide (h : Broad X σ) : Wide X σ.div := fun u e ⟨e₀, e₁⟩ => by
  obtain ⟨C, -, ratio⟩ := X.G.exists_vol_add_le ((fun _ => e) + u)
  obtain ⟨k, one, big⟩ := ((eventually_ge_atTop 1).and (eventually_ge_atTop (C / e))).exists
  have k₀ : 0 < k := by positivity
  have z₀ : Width.Pos fun _ => k := fun _ => k₀
  have c₀ := X.G.vol_pos z₀
  obtain ⟨U, B, b, κ, d, ⟨b₀, ⟨ℓ⟩, o, base⟩, full⟩ := h k k₀ (e / k) (by positivity) _ Y.countable
  simp only [add_mul, one_mul, div_mul_cancel₀ _ k₀.ne'] at ℓ base full
  refine ⟨σ.div fun _ => k, _, c₀, b, b₀, fun θ θ₁ S s => ?_⟩
  obtain ⟨g, fix, off⟩ := exists_copy Y.countable ℓ.countable s d
  refine ⟨_, _, _, ℓ.copy fix le_rfl, off, ?_, fun {v} p lt _ l => ⟨(Scales.reader p fun _ => k).thick, Scales.size_eq p z₀, ?_⟩⟩
  · have least : Width.least (fun _ => k) = k := by simp [Width.least]
    have := (abs_le.1 (ratio (fun _ => k) (by linarith))).2.trans ((div_le_iff₀ (by linarith)).2 (show C ≤ e * _ by rwa [least, ← div_le_iff₀' e₀]))
    rwa [sub_le_iff_le_add', div_le_iff₀ c₀, ← add_assoc] at this
  have θ₀ : 0 < θ := by positivity
  simp only [Scales.div, Filling.Divisor.deg_std] at base
  have x := base.le_testValue (u := fun i => σ.scale i * v (σ.swap i)) ℓ.fam (fun y => On.compl (o y) d) θ₀ (fun i => mul_le_mul_of_nonneg_left (lt _).le (σ.pos i).le)
    (le_add_of_nonneg_left fun i => (mul_pos (σ.pos i) (e₀.trans (lt _))).le)
  rw [← Scales.div, ← Scales.div.eq_1 σ fun _ => k] at x
  have y : (1 - e) * (b * θ) ≤ Y.gauss.mean fun y => dep θ (κ y).lattice (sub (B y)) := by
    have := Y.gauss.mean.mono fun y => mul_dep_le e₀ (e₁.trans θ₁) (κ y).lattice (B y)
    simp only [Weight.const_mul] at this
    exact le_of_mul_le_mul_left (by linear_combination this + θ * full + b * e * θ * div_le_self e₀.le one) e₀
  have := rk_nonneg p.Q; have := rk_nonneg (Y.frame (σ.div fun _ => k))
  rw [(Scales.reader p fun _ => k).length_eq_probe_of_disjoint_sites (ℓ.fam.perm fix) (ℓ.countable.image g) le_rfl (off.mono_left l) (lies_ball ..), ℓ.fam.probe_perm_eq_of_fixes_sites fix]
  dsimp only [Reader.R]
  grw [← x, ← y, σ.rk_frame X z₀, Scales.unit_eq p]
  exact le_of_eq (by ring)

end SteinbergForms.Canonical.Folding
