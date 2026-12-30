import Gln.GaussianModel.QuaternionForms.Disc.GreenMeasure.Comparison
import Gln.GaussianModel.QuaternionForms.Disc.GreenMeasure.LocallyFiniteMeasures

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Green
open scoped ENNReal PowerSeries

variable {F E E' D R R' κ : Type} [VField F] [VComplete F] [VField E] [VField E'] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [NRing R] [NRing R'] {c : Const F →ᵣ R} {e : Const F →ᵣ 𝒪 E} {S : Scaling F D} (Δ : Disc S) {B C P Q : Profile D} {σ : D} {s r : ℝ} {a : Pair F}
  {x y : Point e}

namespace Green

def lower (P : Profile D) (x y : Point e) : ℝ≥0∞ := ⨆ (Q) (_ : Q ⋐ P) (f) (_ : Δ.Spans Q f), len (x.pair y f : E)

theorem lower_le {t} : lower Δ P x y ≤ t ↔ ∀ Q, Q ⋐ P → ∀ f, Δ.Spans Q f → len (x.pair y f : E) ≤ t := by simp [lower]
theorem le_lower (h : Δ.Spans Q a) (l : Q ⋐ P) : len (x.pair y a : E) ≤ lower Δ P x y := (lower_le Δ).1 le_rfl Q l a h

theorem exists_le_lower (l : Q ⋐ P) (x y : Point e) : ∃ f, Δ.Vanishes Q f ∧ len (x.pair y f : E) ≤ lower Δ P x y :=
  let ⟨_, l, m⟩ := l.exists_between; (Δ.exists_eqn l ()).imp fun _ h => ⟨h.2.vanishes, le_lower Δ h.2.spans m⟩

theorem le_len_of_rks {a : E} (h : rks s a = 0) : .ofReal s ≤ len a := le_len (le_v_of_rks h)

theorem le_len_of_le_v {a : 𝒪 E} {t : ℝ≥0∞} (h : (t : EReal) ≤ v (a : E)) : t ≤ len (a : E) :=
  EReal.coe_ennreal_le_coe_ennreal_iff.1 ((h.trans (v_le_ell _)).trans_eq (ell_eq_len a.2))

variable (d : x.depth ≠ 0) (d' : y.depth ≠ 0)
include d d'

theorem lower_le_v (h : Δ.Vanishes P a) : (lower Δ P x y : EReal) ≤ v (x.pair y a : E) := Valued.Basic.le_v_iff.2 fun s l => by
  by_contra n
  have p : 0 ≤ s := not_lt.1 fun l => n (rks_eq_zero_of_le (r := 0) (by simp) l)
  have : lower Δ P x y ≤ .ofReal s := (lower_le Δ).2 fun Q l f k =>
    (within_iff_rks (s := 0).2 ⟨by simp, (compare Δ k (h.mono l.le) d d' s).resolve_right n⟩).len_le
  exact l.not_ge (by simpa [p] using EReal.coe_ennreal_le_coe_ennreal_iff.2 this)

theorem lower_add : lower Δ (P + Q) x y = lower Δ P x y + lower Δ Q x y := by
  refine le_antisymm ((lower_le Δ).2 fun A l f h => ?_) ?_
  · obtain ⟨A', l, m⟩ := l.exists_between
    obtain ⟨P', p, m⟩ := (P.frequently_inside.and_eventually ((tendsto_add (a := P) (b := Q)).eventually m.eventually_right).curry_nhds).exists
    obtain ⟨Q', q, m⟩ := (Q.frequently_inside.and_eventually m).exists
    obtain ⟨a, ha, la⟩ := exists_le_lower Δ p x y
    obtain ⟨b, hb, lb⟩ := exists_le_lower Δ q x y
    grw [le_lower Δ h l, le_len_of_le_v (lower_le_v Δ d d' ((Δ.vanishes_mul ha hb).mono m.le)), ← la, ← lb]; simp [len_mul]
  have o (P) : ∃ f, Δ.Spans P f := ⟨1, by simp [PreDisc.Spans]⟩
  refine ENNReal.biSup_add_biSup_le' ⟨0, by simp⟩ ⟨0, by simp⟩ fun A p A' q => ENNReal.biSup_add_biSup_le' (o _) (o _) fun a h b k => ?_
  simpa [len_mul] using le_lower (x := x) (y := y) Δ (Δ.spans_mul h k) (p.add q)

theorem lower_ne_top (k : ∀ σ ∈ tsupport P, x ≠ S.move σ y) : lower Δ P x y ≠ ∞ := fun t =>
  let ⟨_, h, n⟩ := exists_ne_zero Δ d d' k; n (𝒪.ext (by simpa [t] using lower_le_v Δ d d' h))

omit d d' in
theorem lower_pole (p : 0 < P σ) : lower Δ P (S.move σ y) y = ∞ := by
  obtain ⟨β, p, l⟩ := ((Profile.frequently_thin_pos σ).and_eventually (Profile.thin_inside p)).exists
  obtain ⟨f, h, l⟩ := exists_le_lower Δ l (S.move σ y) y
  simpa [pair_eq_zero Δ h (Profile.mem_tsupport p)] using l

omit d d' [VComplete F] in
theorem depthAt_pair (i) : (ConfigurationRing.var F i).depthAt (x.pair y).pt = (![x, y] i).depth := by
  rw [Point.depthAt_pt]; exact congrArg NHom.depth (NHom.ext (by simp))

theorem spec : Tame (Δ.green x y) ∧ ∀ P, Δ.G P x y = lower Δ P x y := by
  have := exists_tame (isOpen_ne (S := S) d' x) (lower Δ · x y) (fun _ _ => lower_add Δ d d') (fun _ => lower_ne_top Δ d d')
    (fun σ n P p => by rw [of_not_not n]; exact lower_pole Δ p) fun P r h => (lower_le Δ).2 fun Q l f k =>
      let ⟨A, l, m⟩ := l.exists_between; (le_lower Δ k l).trans (h A m)
  simp only [PreDisc.G, PreDisc.green, PreDisc.greenPt, depthAt_pair, NHom.len_pt]
  rw [ite_eq_right (by simp [d, d'])]
  exact Classical.epsilon_spec this

end Green

namespace Disc

theorem green_of_depth (h : x.depth = 0 ∨ y.depth = 0) : Δ.green x y = 0 := ite_eq_left (by simpa only [depthAt_pair, Fin.exists_fin_two] using! h)
@[simp] theorem G_zero : Δ.G 0 x y = 0 := by simp [PreDisc.G]

theorem G_add : Δ.G (P + Q) x y = Δ.G P x y + Δ.G Q x y := by
  simp only [PreDisc.G, Profile.add_apply, ENNReal.ofReal_add, Profile.nonneg]; exact lintegral_add_left (by fun_prop) _

theorem G_smul : Δ.G (s • P) x y = .ofReal s * Δ.G P x y := by simp [PreDisc.G, lintegral_const_mul']
theorem G_mono (h : P ≤ Q) : Δ.G P x y ≤ Δ.G Q x y := lintegral_mono fun σ => ENNReal.ofReal_le_ofReal (h σ)

theorem _root_.QuaternionForms.Green.G_of_depth (h : x.depth = 0 ∨ y.depth = 0) : Δ.G P x y = 0 := by simp [PreDisc.G, Δ.green_of_depth h]

theorem _root_.QuaternionForms.Green.G_eq : Δ.G P x y = if x.depth = 0 ∨ y.depth = 0 then 0 else lower Δ P x y := by
  split_ifs with h
  exacts [G_of_depth Δ h, (spec Δ (not_or.1 h).1 (not_or.1 h).2).2 P]

theorem _root_.QuaternionForms.Green.tame : Tame (Δ.green x y) := by
  by_cases! h : x.depth = 0 ∨ y.depth = 0
  exacts [Δ.green_of_depth h ▸ tame_of_finite, (spec Δ h.1 h.2).1]

theorem G_map (φ : 𝒪 E →ᵣ 𝒪 E') (h : φ.depth ≠ 0) (k : φ.depth ≠ ∞) : Δ.G P (x.map φ) (y.map φ) = φ.depth * Δ.G P x y := by
  simp only [G_eq, depth_map φ h, mul_eq_zero, h, false_or, mul_ite, mul_zero, Green.lower, pair_map, φ.len_depth (.inl h), ENNReal.mul_iSup]

theorem green_map (φ : 𝒪 E →ᵣ 𝒪 E') (h : φ.depth ≠ 0) (k : φ.depth ≠ ∞) : Δ.green (x.map φ) (y.map φ) = φ.depth • Δ.green x y :=
  (tame Δ).ext ((tame Δ).smul k) fun _ => (Δ.G_map φ h k).trans (by simp [PreDisc.G])

theorem G_pole (h : y.depth ≠ 0) (k : x = S.move σ y) (p : 0 < P σ) : Δ.G P x y = ∞ := by
  rw [k, (spec Δ (by simp [h]) h).2, lower_pole Δ p]

theorem G_lt_top (k : ∀ σ ∈ tsupport P, x ≠ S.move σ y) : Δ.G P x y < ∞ := by
  rw [G_eq]; split_ifs with h
  exacts [by simp, (lower_ne_top Δ (not_or.1 h).1 (not_or.1 h).2 k).lt_top]

theorem green_pole (h : y.depth ≠ 0) (k : x = S.move σ y) : Δ.green x y {σ} = ∞ := (tame Δ).atom_iff.2 fun _ => Δ.G_pole h k

theorem green_lt_top {V : Set D} (h : IsCompact V) (k : ∀ σ ∈ V, x ≠ S.move σ y) : Δ.green x y V < ∞ := by
  by_cases d : y.depth = 0
  · simp [Δ.green_of_depth (.inr d)]
  obtain ⟨P, o, s, -⟩ := Profile.exists_bump h (isOpen_ne (S := S) d x) k
  exact (Profile.measure_le_lintegral _ o).trans_lt (Δ.G_lt_top s)

theorem G_le_v (h : Δ.Vanishes P a) : (Δ.G P x y : EReal) ≤ v (x.pair y a : E) := by
  rw [G_eq]; split_ifs with d
  exacts [by simp, lower_le_v Δ (not_or.1 d).1 (not_or.1 d).2 h]

theorem G_le_len (h : Δ.Vanishes P a) : Δ.G P x y ≤ len (x.pair y a : E) := le_len_of_le_v (Δ.G_le_v h)

theorem len_le_G (h : Δ.Spans Q a) (l : Q ⋐ P) (d : x.depth ≠ 0) (d' : y.depth ≠ 0) : len (x.pair y a : E) ≤ Δ.G P x y :=
  (spec Δ d d').2 P ▸ le_lower Δ h l

theorem within_of_spans (h : Δ.Spans Q a) (l : Q ⋐ P) (d : x.depth ≠ 0) (d' : y.depth ≠ 0) (k : Δ.G P x y ≠ ∞) :
    Within 0 (Δ.G P x y).toReal (x.pair y a : E) := by
  obtain ⟨f, i, m⟩ := exists_le_lower Δ l x y
  refine within_iff_rks.2 ⟨by simp, (rks_le_one ..).antisymm (Valued.LengthLaw.le_rks_of_lt fun r t => ((compare Δ h i d d' r).resolve_right fun z => ?_).ge)⟩
  exact t.not_ge ((ENNReal.ofReal_le_iff_le_toReal k).1 ((spec Δ d d').2 P ▸ (le_len_of_rks z).trans m))

theorem G_adj : Δ.G P.adj y x = Δ.G P x y := by
  have l P (x y : Point e) : lower Δ P x y ≤ lower Δ P.adj y x := (lower_le Δ).2 fun Q l f h => pair_swap x y f ▸ le_lower Δ (Δ.spans_swap h) l.adj
  simp only [G_eq, or_comm, (l P x y).antisymm (by simpa using l P.adj y x)]

theorem G_move_right : Δ.G P x (S.move σ y) = Δ.G (P.shift σ) x y := by
  have l P σ (y : Point e) : lower Δ P x (S.move σ y) ≤ lower Δ (P.shift σ) x y := (lower_le Δ).2 fun Q l f h => by
    have : x.pair (S.move σ y) = (x.pair y).comp ((ConfigurationRing.var F 0).pair (S.move σ (ConfigurationRing.var F 1))) := ConfigurationRing.hom_ext (by simp) (by simp)
    exact this ▸ le_lower Δ (h.move_right σ) (l.shift σ)
  simp [G_eq, (l P σ y).antisymm (by simpa using l (P.shift σ) σ⁻¹ (S.move σ y)), (expPosition_pos σ).not_ge]

theorem G_move_left : Δ.G P (S.move σ x) y = Δ.G (P.sharp σ) x y := by rw [← G_adj, G_move_right, ← Profile.adj_sharp, G_adj]

theorem green_swap (h : x.depth ≠ ∞ ∨ y.depth ≠ ∞) : Δ.green y x = ((Δ.green x y).withDensity fun σ => .ofReal (expo σ)⁻¹).map (·⁻¹) := by
  refine (tame Δ).ext (((tame Δ).withDensity (continuous_expMap₂.fun_inv₀ discExp_ne_zero) (by simp)).map (.inv D)) fun P => Δ.G_adj.symm.trans ?_
  rw [lintegral_map (by fun_prop) (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]; simp [PreDisc.G]

theorem green_move_right (h : x.depth ≠ ∞ ∨ y.depth ≠ ∞) : Δ.green x (S.move σ y) = (Δ.green x y).map (· * σ⁻¹) :=
  (tame Δ).ext ((tame Δ).map (.mulRight σ⁻¹)) fun P => by rw [lintegral_map (by fun_prop) (by fun_prop)]; exact Δ.G_move_right

theorem green_move_left (h : x.depth ≠ ∞ ∨ y.depth ≠ ∞) : Δ.green (S.move σ x) y = ENNReal.ofReal (expo σ) • (Δ.green x y).map (σ * ·) := by
  refine (tame Δ).ext (((tame Δ).map (.mulLeft σ)).smul (by simp)) fun P => Δ.G_move_left.trans ?_
  rw [lintegral_smul_measure, lintegral_map (by fun_prop) (by fun_prop)]; simp [PreDisc.G, lintegral_const_mul']

end Disc
end QuaternionForms
